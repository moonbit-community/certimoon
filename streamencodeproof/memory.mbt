///|
fn values(items : Array[String]) -> String {
  if items.is_empty() { "NIL" } else {
    "["+items.map(x=>"V_num(ConstInt32((\{x} : \{w32})))").join(",")+"]"
  }
}

///|
fn region(parts : Array[String]) -> String {
  let mem = parts.rev_fold(init="(fp : \{rty})(gs,ms)",(r,p)=>"star(\{p},\{r})")
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}

///|
fn memory_rules() -> Unit raise {
  let word_vars = (vs : Array[String])=>vs.map(x=>"∀ \{x} : Word[32], ").join("")
  let ptr = "val(word_add((p : Word[32]),(j : Word[32])))"
  let cell = (v : String)=>region(["pts(\{ptr},serialise_i32((\{v} : Word[32])))"])
  let fp = "∀ fp : \{rty}, "
  for (name,params,ret,before,after) in [
    ("read",["p","j"],["old"],cell("old"),cell("old")),
    ("write",["p","j","x"],[],cell("old"),cell("x")),
  ] {
    let lc = values(params)
    let goal = word_vars(params+["old"])+fp+
      "sl_triple(st(NIL,\{lc},\{before}),\{code(name)},st(\{values(ret)},\{lc},\{after}))"
    ignore(@logic.sym_prove("se_"+name+"_body",goal,[],[],kind="theorem"))
  }
  let src = "val(word_add((s : Word[32]),(i : Word[32])))"
  let copy = (data : String)=>region(["pts(\{ptr},\{data})","pts(\{src},(xs : \{bs}))"])
  let params = ["p","j","s","i","k"]
  let lc = values(params)
  let goal = word_vars(params)+fp+"∀ old : \{bs}, ∀ xs : \{bs}, "+
    "0 < val(k) && LENGTH(old) == val(k) && LENGTH(xs) == val(k) && "+
    "\{ptr}+val(k) <= 4294967296 && \{src}+val(k) <= 4294967296 → "+
    "sl_triple(st(NIL,\{lc},\{copy("old")}),se_copy_code,st(NIL,\{lc},\{copy("xs")}))"
  ignore(@logic.sym_prove("se_copy_body",goal,[],[],kind="theorem"))
}

///|
fn clear_rule() -> Unit raise {
  let p = "(p : Word[32])"
  let word = (n : Int)=>"(word(\{n}) : Word[32])"
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let head = (xs : String)=>"pts(val(\{p}),\{xs})"
  let ptr = "word_add(\{p},\{word(98592)})"
  let rotated = @equal.beta_rule(at("st_memory_fill_nonempty",[
    ptr,"(x : Word[32])","(k : Word[32])",v,lc,"(old : \{bs})",region([head("(xs : "+bs+")")])]))
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let paired = @equal.conv_rule(@equal.rand_conv(
    @equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),rotated)
  @logic.record("se_clear_work",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(paired)))
  let r = (xs : String,ws : String)=>region([head(xs),"pts(val(\{ptr}),\{ws})"])
  let z = (n : Int)=>"REPLICATE(val(\{word(n)}),(word_zx(\{word(0)}) : Word[8]))"
  let safe = (ptr : String,bytes : String,n : Int)=>{
    let k = "val(\{word(n)})"
    "0 < \{k} && LENGTH(\{bytes}) == \{k} && val(\{ptr})+\{k} <= 4294967296"
  }
  let vars = "∀ p : Word[32], ∀ header : \{bs}, ∀ work : \{bs}, ∀ fp : \{rty}, "
  let goal = vars+safe(p,"header",256)+" && "+safe(ptr,"work",24)+" → "+
    "sl_triple(st(NIL,\{values(["p"])},\{r("header","work")}),se_clear_code,"+
    "st(NIL,\{values(["p"])},\{r(z(256),z(24))}))"
  ignore(@logic.sym_prove("se_clear_body",goal,[],[],rules=@logic.step_rules+["se_clear_work"],kind="theorem"))
}

///|
fn big_endian_rule() -> Unit raise {
  let vs = values(["p","j","x"])
  let after = values(["word_add(p,j)","j","x"])
  let mem = (xs : String)=>region(["pts(val((p : Word[32])),\{xs})"])
  let mut out = "(xs : \{bs})"
  for i,n in [24,16,8,0] {
    let x = if n==0 {"x"} else {"word_jushr(x,word(\{n}))"}
    let offset = if i==0 {"val(j)"} else {"val(j)+\{i}"}
    out = "list_update(\{out},\{offset},word_zx(\{x}))"
  }
  let goal = "∀ p : Word[32], ∀ j : Word[32], ∀ x : Word[32], ∀ xs : \{bs}, ∀ fp : \{rty}, "+
    "val(p)+LENGTH(xs) <= 4294967296 && val(j)+3 < LENGTH(xs) → "+
    "sl_triple(st(NIL,\{vs},\{mem("xs")}),se_write_be_code,st(NIL,\{after},\{mem(out)}))"
  let check = seq([arw([thm("length_list_update")]),@int.asm_arith_tac])
  ignore(@logic.sym_prove("se_write_be_body",goal,[],Array::make(4,check),kind="theorem"))
}
