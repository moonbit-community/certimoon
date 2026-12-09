// A command line for a development's checks. Every line it prints is JSON,
// so the same commands serve development and timing.
//
//   check NAME ...                  check each lemma against the statements
//   check [--keep-going] --all      before it (a conditional pass)
//   list                            the lemmas, in order
//   verify                          full replay: every proof, closed theorems,
//                                   no theory fast-loaded from its interface

///|
fn event(phase : String, ms : Double) -> Unit {
  let row : Json = { "phase": phase, "ms": @json.ToJson::to_json(ms) }
  println(row.stringify())
}

///|
fn elapsed(start : @bench.Timestamp) -> Double {
  @bench.monotonic_clock_end(start) / 1000.0
}

///|
fn cli(
  args : Array[String],
  builds : Array[() -> Unit raise],
  verify : () -> Int raise,
  usage : String,
) -> Unit raise {
  guard args.length() >= 2 else { raise Failure(usage) }
  let mode = args[1]
  let total = @bench.monotonic_clock_start()
  if mode == "verify" {
    guard args.length() == 2 else { raise Failure(usage) }
    let start = @bench.monotonic_clock_start()
    prove_from_scratch()
    let declarations = verify()
    require_no_trusted("verify")
    event("full_replay", elapsed(start))
    let row : Json = {
      "status": "VERIFIED",
      "declarations": @json.ToJson::to_json(declarations),
      "axioms": @json.ToJson::to_json(@kernel.axioms().length()),
      "trusted": @json.ToJson::to_json(@kernel.trusted_theories().length()),
    }
    println(row.stringify())
    event("total", elapsed(total))
    return
  }
  let keep_going = mode == "check" &&
    args.length() >= 3 &&
    args[2] == "--keep-going"
  let first = if keep_going { 3 } else { 2 }
  let selected = args[first:].to_owned()
  let all = selected == ["--all"]
  let well_formed = match mode {
    "list" => selected.is_empty()
    "check" => !selected.is_empty()
    _ => false
  }
  guard well_formed else { raise Failure(usage) }
  let until = if mode == "check" && selected.length() == 1 && !all {
    Some(selected[0])
  } else {
    None
  }
  let start = @bench.monotonic_clock_start()
  let plan = prepare(builds, until~)
  event("declarations", elapsed(start))
  @testkit.check_axioms()
  if mode == "list" {
    for name in plan.names() {
      let row : Json = {
        "name": name,
        "kind": @json.ToJson::to_json(plan.kind(name)),
        "location": @json.ToJson::to_json(plan.location(name)),
      }
      println(row.stringify())
    }
    event("total", elapsed(total))
    return
  }
  let names = if all { plan.names() } else { selected }
  let mut failed = 0
  for name in names {
    let start = @bench.monotonic_clock_start()
    let result = Some(plan.check(name)) catch {
      e => {
        @testkit.check_axioms()
        if !keep_going {
          raise e
        }
        let row : Json = {
          "status": "CONDITIONAL FAIL",
          "name": name,
          "error": e.to_string(),
        }
        println(row.stringify())
        failed += 1
        None
      }
    }
    guard result is Some(result) else { continue }
    let ms = elapsed(start)
    @testkit.check_axioms()
    let row : Json = {
      "status": "CONDITIONAL PASS",
      "name": result.name(),
      "ms": @json.ToJson::to_json(ms),
      "premises": @json.ToJson::to_json(result.premises()),
      "closed_implication": @json.ToJson::to_json(@kernel.hyp(result.theorem()).is_empty()),
    }
    println(row.stringify())
  }
  event("total", elapsed(total))
  if failed > 0 {
    @env.exit(1)
  }
}

///|
/// Run the command line `args` (as `@env.args()` gives them) for the
/// development that `builds` declares, in dependency order. `verify` replays
/// it in full and returns how many declarations it proved.
pub fn run_cli(
  args : Array[String],
  builds : Array[() -> Unit raise],
  verify : () -> Int raise,
  command~ : String = "check",
) -> Unit {
  let usage = "usage: " +
    command +
    " check [--keep-going] NAME ... | check [--keep-going] --all | list | verify"
  cli(args, builds, verify, usage) catch {
    e => {
      let row : Json = { "status": "FAIL", "error": e.to_string() }
      println(row.stringify())
      @env.exit(1)
    }
  }
}
