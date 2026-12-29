// The outer loop can return immediately on a terminal phase. Length
// and distance extra fields can be zero bits wide. Each such iteration
// leaves the extra-field subphase before another such iteration is possible.

///|
fn sd_step_rank_rules() -> Unit raise {
  def(
    "sd_priority", "sd_priority((ph : Num),(sub : Num)) == (if 10 <= ph { 0 } else if ph == 8 && (sub == 2 || sub == 4) { 2 } else { 1 })",
  )
  def(
    "sd_work",
    "sd_work((n : Num),(cap : Num),(u : Num),(written : Num),(held : Num),(ph : Num),(sub : Num)) == " +
    "3*(8*(n-u)+held+(cap-written))+sd_priority(ph,sub)",
  )
  let _ = lemma(
    "sd_priority_range",
    "∀ ph : Num, ∀ sub : Num, sd_priority(ph,sub) <= 2",
    seq([
      rw([thm("sd_priority")]),
      gen,
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_priority_zero",
    "∀ ph : Num, ∀ sub : Num, ∀ next : Num, ∀ mode : Num, " +
    "ph < 10 && (10 <= next || (ph == 8 && ((sub == 2 && next == 8 && mode == 3) || (sub == 4 && next == 9)))) → sd_priority(next,mode) < sd_priority(ph,sub)",
    seq([
      rw([thm("sd_priority")]),
      gen,
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      @int.asm_arith_tac,
    ]),
  )
  let all = "∀ n : Num, ∀ cap : Num, ∀ u : Num, ∀ written : Num, ∀ held : Num, ∀ ph : Num, ∀ sub : Num, "
  let rest = "∀ v : Num, ∀ b : Num, ∀ width : Num, ∀ next : Num, ∀ mode : Num, "
  let prev = "sd_work(n,cap,u,written,held,ph,sub)"
  let after = "sd_work(n,cap,v,b,width,next,mode)"
  let entry = "u <= n && written <= cap && held < 8"
  let _ = lemma(
    "sd_step_rank_bound",
    all + "\{entry} → \{prev} <= 3*(8*n+7+cap)+2",
    seq([
      gen,
      rw([thm("sd_work")]),
      @tactics.mp_tac(at("sd_priority_range", ["(ph : Num)", "(sub : Num)"])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_step_rank_decreases",
    all +
    rest +
    "u <= v && v <= n && written <= b && b <= cap && 8*u+width <= 8*v+held && " +
    "(8*u+width < 8*v+held || written < b || sd_priority(next,mode) < sd_priority(ph,sub)) → \{after} < \{prev}",
    seq([
      gen,
      rw([thm("sd_work")]),
      @tactics.mp_tac(at("sd_priority_range", ["(next : Num)", "(mode : Num)"])),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}

///|
/// Relate the cursors of both readers to the remaining-bit component.
/// Consuming reservoir bits alone also strictly decreases this quantity.
fn sd_reader_progress() -> Unit raise {
  for field in [true, false] {
    let vars = if field { sd_cursor_vars } else { sd_hvars }
    let cursor = if field { sd_cursor } else { sd_hcursor }
    let head = if field { "sd_fcursor" } else { "sd_hcursor" }
    let next = cursor.replace_all(old=",u,r,w,a,g)", new=",v,t,b,h,d)")
    let post = "∀ v : Word[32], ∀ t : Word[32], ∀ b : Word[32], ∀ h : Word[32], ∀ d : Word[32], "
    let _ = lemma(
      head + "_progress",
      vars +
      post +
      "\{cursor} && \{next} && val(w) < 8 && val(g) <= val(d) → " +
      "val(u) <= val(v) && 8*val(u)+val(b) <= 8*val(v)+val(w) && " +
      "((8*val(u)+val(b) < 8*val(v)+val(w)) == (val(g) < val(d)))",
      seq([rw([thm(head)]), @int.arith_tac]),
    )
  }
}
