///|
let head = "(head : \{bs})"

///|
let origin = "LENGTH(\{head})"

///|
let all_blocks = "APPEND(\{head},spec_store_blocks(\{source}))"

///|
let target = "store_add(0,\{head},store_prefix(\{source},\{cap}-\{origin}))"

///|
let fits = "LENGTH(\{all_blocks}) <= \{cap}"

///|
let path_args : Array[String] = [source,buf,head,lead,xs,prefix_bytes]

///|
let path = "enc_path(\{path_args.join(",")})"

///|
let next_path = "enc_path(\{source},\{buf},\{head},\{lnext},\{rest},\{pnext})"

///|
let ready = "\{pos}+\{unit_len} <= \{cap}"

///|
let is_end = "\{plen} == \{chunk}"

///|
fn path_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let lens = [l("LENGTH_APPEND"),thm("store_block_length")]
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let vars = path_args.map(v=>"∀ "+v[1:v.length()-1].to_owned()+", ").join("")
  let invar = "(!(\{start} == 0) → 32768 <= \{start}) && \{source} == APPEND(\{lead},\{xs}) && \{pos} <= \{cap} && "+
    "\{target} == store_add(\{start},\{prefix_bytes},store_prefix(\{xs},\{cap}-\{pos})) && "+
    "\{all_blocks} == APPEND(\{prefix_bytes},spec_store_blocks(\{xs}))"
  def("enc_path","\{path} == (\{invar})")
  let _ = lemma("enc_initial",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ head : \{bs}, \{origin} <= \{cap} → enc_path(input,buf,head,NIL,input,head)",
    seq([strip(),arw([thm("enc_path"),l("LENGTH"),l("APPEND")])]))
  let _ = lemma("enc_progress",
    vars+"\{path} → \{source} == APPEND(\{lead},\{xs}) && \{source_len} == \{start}+\{chunk} && \{pos} <= \{cap} && (!(\{start} == 0) → 32768 <= \{start})",
    seq([rw([thm("enc_path")]),strip(),arw(lens),@int.asm_arith_tac]))
  let k = "\{cap}-\{pos}"
  let peel = seq([@tactics.mp_tac(at("enc_peel",[xs,k])),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t))])
  let _ = lemma("enc_fail",vars+"\{path} && !(\{ready}) → \{target} == (\{start},\{prefix_bytes}) && !(\{fits})",
    seq([rw([thm("enc_path")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@logic.use_eqs(t=>@logic.eq_of(t,"APPEND") || @logic.eq_of(t,"store_add")),peel,have("!(\{unit_len} <= \{k})",@int.asm_arith_tac),
      arw([thm("enc_add_pair"),a("ADD_CLAUSES"),l("APPEND_NIL")]),
      @tactics.try_tac(@class.cond_cases_tac),rw(lens),@int.asm_arith_tac]))
  let _ = lemma("enc_complete",vars+"\{path} && \{ready} && (\{is_end}) → "+
    "\{target} == (\{source_len},\{all_blocks}) && \{fits} && \{all_blocks} == \{pnext} && \{source_len} == \{start}+\{plen}",
    seq([rw([thm("enc_path")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@logic.use_eqs(t=>@logic.eq_of(t,"APPEND") || @logic.eq_of(t,"store_add")),peel,have("\{unit_len} <= \{k}",@int.asm_arith_tac),
      arw([thm("enc_add_pair")]+lens),@int.asm_arith_tac]))
  let _ = lemma("enc_continue",vars+"\{path} && \{ready} && !(\{is_end}) → \{next_path} && LENGTH(\{rest}) < \{chunk}",
    seq([rw([thm("enc_path")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@logic.use_eqs(t=>@logic.eq_of(t,"APPEND") || @logic.eq_of(t,"store_add")),peel,have("\{unit_len} <= \{k}",@int.asm_arith_tac),
      have("\{cap}-(\{pos}+\{unit_len}) == (\{k})-\{unit_len}",@int.asm_arith_tac),
      @tactics.assume_tac(@bool.conjunct1(at("enc_partition",[xs]))),@tactics.mp_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[5]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("32768 <= \{plen}",seq([@tactics.mp_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[3]),@class.cond_cases_tac,@int.asm_arith_tac])),
      arw([thm("enc_add_assoc"),app]+lens),@int.asm_arith_tac]))
}

///|
fn span_rules() -> Unit raise {
  let p = as_word("src")
  let mem = "pts(val(\{here}),\{part})"
  let l = @lists.thm
  let _ = lemma("enc_span",
    "∀ src : Word[32], ∀ input : \{bs}, ∀ lead : \{bs}, ∀ xs : \{bs}, "+
    "\{source_ok} && input == APPEND(lead,xs) → val(\{here})+\{plen} <= 4294967296 && \{source_mem} == star(\{mem},\{saved})",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),t=>@tactics.subst_all_tac(t)),both([l("LENGTH_APPEND"),thm("pts_split")]),
      @class.asm_cases_tac(tm("\{xs} == NIL")),
      @tactics.try_tac(solve(seq([arw([thm("enc_part"),thm("enc_rest"),l("LENGTH"),thm("pts_nil"),thm("star_emp_l"),thm("zempty_address")]+star_rules()),calc(),rw([thm("pts_nil"),thm("star_emp_l"),l("LENGTH"),thm("zempty_address")]+star_rules())]))),
      have("!(\{chunk} == 0)",arw([l("LENGTH_EQ_NIL")])),
      get_fact("enc_dest",[p,start]),
      @tactics.mp_tac(@bool.conjunct1(at("enc_partition",[xs]))),
      @tactics.disch_then(t=>seq([@tactics.assume_tac(@equal.ap_term(tm("(LENGTH : (\{bs}) -> Num)"),t)),
        @tactics.assume_tac(@equal.sym(@equal.ap_term(tm("pts(val(\{p})+\{start})"),t)))])),
      both([thm("pts_split"),l("LENGTH_APPEND")]+star_rules()),
      arw(star_rules()),@int.asm_arith_tac]))
}
