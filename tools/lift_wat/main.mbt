// CLI, deterministic lexicographical directory expansion, and atomic output.

///|
fn split_parent_base(p : String) -> (String, String) {
  let cs = p.to_array()
  let mut last_slash = -1
  for i, ch in cs {
    if ch == '/' {
      last_slash = i
    }
  }
  if last_slash < 0 {
    (".", p)
  } else if last_slash == 0 {
    ("/", String::from_array(cs[1:]))
  } else {
    (
      String::from_array(cs[:last_slash]),
      String::from_array(cs[last_slash + 1:]),
    )
  }
}

///|
async fn canonical_target_path(p : String) -> String {
  if @fs.exists(p) {
    @fs.realpath(p)
  } else {
    let (parent, base) = split_parent_base(p)
    let real_parent = @fs.realpath(parent)
    if real_parent == "/" {
      "/" + base
    } else {
      real_parent + "/" + base
    }
  }
}

///|
async fn is_same_inode(a : String, b : String) -> Bool {
  let fa = @fs.open(a, mode=ReadOnly)
  defer fa.close()
  if !fa.try_lock(Exclusive) {
    return true
  }
  let fb = @fs.open(b, mode=ReadOnly)
  defer fb.close()
  !fb.try_lock(Exclusive)
}

///|
async fn write_file_atomic(out_p : String, content : String) -> Unit {
  let (parent, base) = split_parent_base(out_p)
  let stamp = @env.now().to_string()
  let tmp_p = if parent == "/" {
    "/.\{base}.lift_wat.tmp.\{stamp}"
  } else {
    "\{parent}/.\{base}.lift_wat.tmp.\{stamp}"
  }
  @fs.write_text(tmp_p, content, create_mode=CreateNew)
  errdefer @fs.remove(tmp_p, allow_missing=true)
  @fs.rename(tmp_p, out_p, replace=true)
}

///|
fn compare_lex(a : String, b : String) -> Int32 {
  let ac = a.to_array()
  let bc = b.to_array()
  let n = ac.length().min(bc.length())
  for i in 0..<n {
    let diff = ac[i].to_int() - bc[i].to_int()
    if diff != 0 {
      return diff
    }
  }
  ac.length() - bc.length()
}

///|
fn strip_trailing_slashes(p : String) -> String {
  let cs = p.to_array()
  let mut end = cs.length()
  while end > 1 && cs[end - 1] == '/' {
    end -= 1
  }
  String::from_array(cs[:end])
}

///|
fn join_path(dir : String, name : String) -> String {
  let clean = strip_trailing_slashes(dir)
  if clean == "/" {
    "/" + name
  } else if clean == "." {
    name
  } else {
    clean + "/" + name
  }
}

///|
fn is_test_mbt_file(name : String) -> Bool {
  name.has_suffix("_test.mbt") ||
  name.has_suffix("_wbtest.mbt") ||
  name.has_suffix("_test.wasm.mbt") ||
  name.has_suffix("_wbtest.wasm.mbt")
}

///|
/// Find enclosing workspace/repository root (directory containing `.git` or
/// `moon.work`) so source labels in generated headers are machine-independent
/// even when `--source-root` is omitted.
async fn infer_workspace_root(real_file : String) -> String? noraise {
  let mut cur = split_parent_base(real_file).0
  for ;; {
    let git_p = join_path(cur, ".git")
    let work_p = join_path(cur, "moon.work")
    if (@fs.exists(git_p) catch { _ => false }) ||
      (@fs.exists(work_p) catch { _ => false }) {
      return Some(cur)
    }
    if cur == "/" || cur == "." {
      return None
    }
    let next = split_parent_base(cur).0
    if next == cur {
      return None
    }
    cur = next
  }
}

///|
async fn normalize_source_label(
  passed : String,
  real_path : String,
  source_root_real : String?,
) -> String noraise {
  let root_opt = match source_root_real {
    Some(r) => Some(r)
    None => infer_workspace_root(real_path)
  }
  match root_opt {
    Some(root) => {
      let prefix = if root == "/" { "/" } else { root + "/" }
      if real_path.has_prefix(prefix) {
        real_path[prefix.length():].to_owned()
      } else {
        passed
      }
    }
    None => passed
  }
}

///|
/// Expand `.mbt` files and directories in deterministic lexicographical order,
/// accepting all non-test `.mbt` files (including `*.wasm.mbt`), skipping
/// `*_test.mbt`, `*_wbtest.mbt`, and `-o`, and rejecting explicit `-o`
/// collisions and empty directories.
async fn expand_input_paths(
  raw_inputs : Array[String],
  out_path : String?,
  source_root_real : String?,
) -> Array[(String, String, String)] raise LiftError {
  let out_info : (String, String, Bool)? = match out_path {
    Some(out_p) => {
      let out_real = canonical_target_path(out_p) catch {
        err => raise LiftError("cannot resolve output path `\{out_p}`: \{err}")
      }
      let out_exists = @fs.exists(out_p) catch {
        err => raise LiftError("cannot check output path `\{out_p}`: \{err}")
      }
      Some((out_p, out_real, out_exists))
    }
    None => None
  }
  async fn collides_with_out(
    p : String,
    real_p : String,
  ) -> Bool raise LiftError {
    match out_info {
      Some((out_p, out_real, out_exists)) =>
        if out_real == real_p {
          true
        } else if out_exists {
          is_same_inode(out_p, p) catch {
            err =>
              raise LiftError(
                "cannot compare output path `\{out_p}` with `\{p}`: \{err}",
              )
          }
        } else {
          false
        }
      None => false
    }
  }
  let expanded : Array[(String, String, String)] = []
  let seen_reals : Map[String, Bool] = Map([])
  for in_p in raw_inputs {
    let kind = @fs.kind(in_p) catch {
      err => raise LiftError("cannot access input path `\{in_p}`: \{err}")
    }
    match kind {
      Directory => {
        let entries = @fs.readdir(in_p) catch {
          err =>
            raise LiftError("cannot read input directory `\{in_p}`: \{err}")
        }
        entries.sort_by(compare_lex)
        let mut added = 0
        for name in entries {
          if !name.has_suffix(".mbt") || is_test_mbt_file(name) {
            continue
          }
          let child_p = join_path(in_p, name)
          let child_real = @fs.realpath(child_p) catch {
            err =>
              raise LiftError("cannot resolve input file `\{child_p}`: \{err}")
          }
          if collides_with_out(child_p, child_real) {
            continue
          }
          added += 1
          if !seen_reals.contains(child_real) {
            seen_reals[child_real] = true
            let label = normalize_source_label(
              child_p, child_real, source_root_real,
            )
            expanded.push((child_p, child_real, label))
          }
        }
        if added == 0 {
          raise LiftError(
            "no non-test `.mbt` files found in directory `\{in_p}`",
          )
        }
      }
      _ => {
        let (_, base) = split_parent_base(in_p)
        if !base.has_suffix(".mbt") {
          raise LiftError(
            "input file `\{in_p}` must be a `.mbt` file or directory",
          )
        }
        if is_test_mbt_file(base) {
          raise LiftError(
            "test file `\{in_p}` is not supported as a lifter input",
          )
        }
        let real_p = @fs.realpath(in_p) catch {
          err => raise LiftError("cannot resolve input file `\{in_p}`: \{err}")
        }
        if collides_with_out(in_p, real_p) {
          let out_p = out_path.unwrap()
          raise LiftError(
            "output path `\{out_p}` collides with input file `\{in_p}`",
          )
        }
        if !seen_reals.contains(real_p) {
          seen_reals[real_p] = true
          let label = normalize_source_label(in_p, real_p, source_root_real)
          expanded.push((in_p, real_p, label))
        }
      }
    }
  }
  expanded
}

///|
struct CliArgs {
  files : Array[String]
  select_all : Bool
  prefix : String
  is_private : Bool
  check_mode : Bool
  source_root : String?
  out_path : String?
}

///|
fn parse_cli(argv : Array[String]) -> CliArgs {
  let files : Array[String] = []
  let mut select_all = false
  let mut prefix = ""
  let mut is_private = false
  let mut check_mode = false
  let mut source_root : String? = None
  let mut out_path : String? = None
  let iter = argv.iter().drop(1)
  for arg in iter {
    if arg == "-h" || arg == "--help" {
      println(
        "usage: moon -C tools/lift_wat run . -- [-o <out.mbt>] [--check] [--private] [--prefix <prefix>] [--all] [--source-root <dir>] <file|dir>...",
      )
      @env.exit(0)
    } else if arg == "--prefix" && iter.next() is Some(p) {
      prefix = p
    } else if arg == "--all" {
      select_all = true
    } else if arg == "--private" {
      is_private = true
    } else if arg == "--check" {
      check_mode = true
    } else if arg == "--source-root" && iter.next() is Some(r) {
      source_root = Some(r)
    } else if (arg == "-o" || arg == "--out") && iter.next() is Some(o) {
      out_path = Some(o)
    } else if arg.has_prefix("-") {
      println("unknown option: \{arg}")
      @env.exit(2)
    } else {
      files.push(arg)
    }
  }
  if files.is_empty() {
    println("error: at least one input .mbt file or directory is required")
    @env.exit(2)
  }
  if check_mode && out_path is None {
    println("error: `--check` requires `-o <out.mbt>`")
    @env.exit(2)
  }
  { files, select_all, prefix, is_private, check_mode, source_root, out_path, }
}

///|
async fn run_lift_wat(
  raw_inputs : Array[String],
  out_path~ : String?,
  check_mode~ : Bool,
  is_private~ : Bool,
  prefix~ : String,
  select_all~ : Bool,
  source_root~ : String?,
) -> String raise LiftError {
  let source_root_real : String? = match source_root {
    Some(r) =>
      Some(
        @fs.realpath(r) catch {
          err => raise LiftError("cannot resolve `--source-root \{r}`: \{err}")
        },
      )
    None => None
  }
  let expanded = expand_input_paths(raw_inputs, out_path, source_root_real)
  let inputs : Array[(String, String)] = []
  for triple in expanded {
    let (path, _, label) = triple
    let text = @fs.read_text(path) catch {
      err => raise LiftError("cannot read `\{path}`: \{err}")
    }
    inputs.push((label, text))
  }
  let lifted = lift_wat_inputs(inputs, prefix, select_all)
  let code = emit_moonbit(lifted, is_private~)
  match out_path {
    Some(p) =>
      if check_mode {
        let existing = if (@fs.exists(p) catch { _ => false }) {
          Some(
            @fs.read_text(p) catch {
              err => raise LiftError("cannot read `\{p}`: \{err}")
            },
          )
        } else {
          None
        }
        if existing != Some(code) {
          raise LiftError(
            "check failed: `\{p}` is out of date; regenerate it with `tools/lift_wat`",
          )
        }
      } else {
        let existing : String? = if (@fs.exists(p) catch { _ => false }) {
          Some(@fs.read_text(p)) catch {
            _ => None
          }
        } else {
          None
        }
        if existing != Some(code) {
          write_file_atomic(p, code) catch {
            err => raise LiftError("cannot write `\{p}`: \{err}")
          }
        }
      }
    None => ()
  }
  code
}

///|
async fn main {
  let args = parse_cli(@env.args())
  let code = run_lift_wat(
    args.files,
    out_path=args.out_path,
    check_mode=args.check_mode,
    is_private=args.is_private,
    prefix=args.prefix,
    select_all=args.select_all,
    source_root=args.source_root,
  ) catch {
    LiftError(msg) => {
      println("lift_wat error: \{msg}")
      @env.exit(1)
      ""
    }
  }
  if args.out_path is None {
    println(code.trim_end(chars="\n"))
  }
}
