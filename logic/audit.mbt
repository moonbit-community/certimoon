// Timing is scoped to a fresh release replay. Normal proof construction
// takes no clock samples and retains no per-fragment data.

///|
priv struct ReplayTimes {
  sections : Map[String, Double]
  fragments : Map[String, Double]
  mut current : (String, @bench.Timestamp)?
}

///|
let replay_times : Ref[ReplayTimes?] = Ref::{ val: None }

///|
fn time_section(title : String) -> Unit {
  guard replay_times.val is Some(times) else { return }
  if times.current is Some((key, start)) {
    times.sections[key] = @bench.monotonic_clock_end(start) / 1000.0
  }
  times.current = if title == "" {
    None
  } else {
    Some((active_store.val.theory() + "/" + title, @bench.monotonic_clock_start()))
  }
}

///|
pub fn fragment_start() -> @bench.Timestamp? {
  if replay_times.val is Some(_) || trace.val {
    Some(@bench.monotonic_clock_start())
  } else {
    None
  }
}

///|
pub fn fragment_end(name : String, start : @bench.Timestamp?) -> Unit {
  guard start is Some(t) else { return }
  let ms = @bench.monotonic_clock_end(t) / 1000.0
  if replay_times.val is Some(times) {
    let key = active_store.val.theory() + "/" + name
    times.fragments[key] = times.fragments.get(key).unwrap_or(0.0) + ms
  }
  if trace.val {
    println("fragment \{name} \{ms} ms")
  }
}

///|
fn audit_closed(name : String, th : @kernel.Thm) -> Unit raise {
  if !@kernel.hyp(th).is_empty() {
    raise Failure("open hypotheses in " + name)
  }
}

///|
fn audit_roots(roots : Map[String, @kernel.Term]) -> Unit raise {
  guard !roots.is_empty() else { raise Failure("no expected release roots") }
  for name, expected in roots {
    guard thms.get(name) is Some(root) else {
      raise Failure("missing release theorem " + name)
    }
    // HOL Light's aconv is the kernel's alphaorder comparison with zero.
    if !@basics.aconv(@kernel.concl(root), expected) {
      raise Failure("unexpected conclusion for " + name)
    }
  }
}

///|
#derive(ToJson)
pub struct ReleaseAudit {
  status : String
  declarations : Int
  packages : Map[String, Int]
  roots : Array[String]
  axioms : Int
  hol_axioms : Int
  trusted : Int
  phases_ms : Map[String, Double]
  sections_ms : Map[String, Double]
  fragments_ms : Map[String, Double]
  ms : Double
}

///|
/// Replay once, including the HOL word library. Expected statements are
/// parsed after loading, when their constants have been defined.
pub fn verify_release(
  pkg : String,
  replay : () -> Unit raise,
  expected : () -> Map[String, @kernel.Term] raise,
) -> ReleaseAudit raise {
  @theory.fast_load.val = false
  // Core HOL initialization can already have asserted its own axioms.
  // Check their identities below, before replaying WasmCert.
  if loaded.val || !@kernel.trusted_theories().is_empty() {
    raise Failure("release verification requires a fresh process")
  }
  let total = @bench.monotonic_clock_start()
  let phases : Map[String, Double] = Map([])
  let phase = (name : String, action : () -> Unit raise) => {
    let start = @bench.monotonic_clock_start()
    action()
    time_section("")
    phases[name] = @bench.monotonic_clock_end(start) / 1000.0
  }
  phase("words", () => @words.load())
  @testkit.check_axioms()
  let foundations = @kernel.axioms().length()
  if foundations != 3 {
    raise Failure("expected the three upstream HOL axioms")
  }
  phase("wasm", @wasm.build)
  let times : ReplayTimes = { sections: Map([]), fragments: Map([]), current: None }
  replay_times.val = Some(times)
  defer { replay_times.val = None }
  phase("logic", () => load())
  phase(pkg, replay)
  let audit = @bench.monotonic_clock_start()
  let wasm = @wasm.names()
  for name in wasm {
    audit_closed(name, @wasm.thm(name))
  }
  let registry = names()
  for name in registry {
    audit_closed(name, thm(name))
  }
  let roots = expected()
  audit_roots(roots)
  let counts : Map[String, Int] = { "wasm": wasm.length() }
  let mut core = registry.length()
  for package_name, view in loaded_extensions {
    let count = view.filter(e => e.th is Some(_)).length()
    counts[package_name] = count
    core -= count
  }
  counts["logic"] = core
  if @theory.fast_load.val || !@kernel.trusted_theories().is_empty() {
    raise Failure("unexpected trusted interfaces during release replay")
  }
  @testkit.check_axioms()
  let added = @kernel.axioms().length() - foundations
  if added != 0 {
    raise Failure("unexpected axioms added during CertiMoon replay")
  }
  phases["audit"] = @bench.monotonic_clock_end(audit) / 1000.0
  {
    status: "VERIFIED",
    declarations: wasm.length() + registry.length(),
    packages: counts,
    roots: roots.keys().collect(),
    axioms: added,
    hol_axioms: foundations,
    trusted: @kernel.trusted_theories().length(),
    phases_ms: phases,
    sections_ms: times.sections,
    fragments_ms: times.fragments,
    ms: @bench.monotonic_clock_end(total) / 1000.0,
  }
}
