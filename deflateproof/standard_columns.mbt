// The HCLEN prefix is transmitted in cl_order. An omitted entry is
// accepted only when its width is zero. The lemma about cl_slot works
// with any order, including a suffix of the nineteen RFC entries.

///|
let column_order = "(order : List[Num])"

///|
let column_n = "(n : Num)"

///|
let column_vars = "∀ order : List[Num], ∀ cl : List[Num], ∀ ip : \{bs}, ∀ p : Num, ∀ n : Num, "

///|
let column_view = "enc_columns(\{column_order},\{alpha_cl},\{fast_ip},\{fast_cursor},\{column_n})"

///|
let column_list = "list_of_seq((b : Num) => (3,EL(EL(b,cl_order),\{alpha_cl})),\{check_nc})"

///|
fn column_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let p = fast_cursor
  let ip = fast_ip
  let cl = alpha_cl
  let n = column_n
  let s = "(s : Num)"
  let i = "(i : Num)"
  let tail = "(t : List[Num])"
  let order = column_order
  let entry = "EL(EL(\{i},\{order}),\{cl})"
  def("enc_columns","\{column_view} == (∀ i : Num, i < LENGTH(order) → "+
    "(if i < n {fixed_field(ip,p+3*i,3,\{entry})} else {\{entry} == 0}))")
  let _ = lemma("enc_columns_tail","∀ h : Num, "+column_vars+
    "enc_columns(CONS(h,order),cl,ip,p,n) → (if n == 0 {EL(h,cl) == 0} else {fixed_field(ip,p,3,EL(h,cl))}) && "+
    "enc_columns(order,cl,ip,p+3,n-1)",
    seq([rw([thm("enc_columns"),l("LENGTH")]),gen(),@tactics.disch_tac,
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.first_assum(t=>@tactics.mp_tac(@bool.spec(tm("0"),t))),
          rw([l("EL"),l("HD"),a("MULT_CLAUSES"),a("ADD_CLAUSES"),arith("∀ k : Num, 0 < SUC(k) && ((0 < k) == !(k == 0))")]),
          @class.asm_cases_tac(tm("\{n} == 0")),arw([])]),
        seq([gen(),@tactics.first_assum(t=>@tactics.mp_tac(@bool.spec(tm("SUC(\{i})"),t))),
          rw([a("LT_SUC"),l("EL"),l("TL"),arith("∀ x : Num, ∀ y : Num, (SUC(x) < y) == (x < y-1)"),
            arith("∀ p : Num, ∀ i : Num, p+3*SUC(i) == p+3+3*i")])]),
      ]))]))
  let _ = lemma("enc_slot_zero",column_vars+"∀ s : Num, cl_slot(order,ip,p,0,s,EL(s,cl)) == (EL(s,cl) == 0)",
    seq([@lists.list_induct_tac,rw([thm("cl_slot")])]))
  let _ = lemma("enc_slot_present",column_vars+"∀ s : Num, \{column_view} && MEM(s,order) → cl_slot(order,ip,p,n,s,EL(s,cl))",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw([l("MEM")]),
      seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
        get_fact("enc_columns_tail",["(h : Num)",tail,cl,ip,p,n],tac=arw([])),
        @tactics.first_x_assum(t=>@tactics.mp_tac(specialize(t,[cl,ip,"\{p}+3","\{n}-1",s]))),
        @class.asm_cases_tac(tm("(h : Num) == \{s}")),
        @tactics.try_tac(@logic.subst_only("h")),@class.asm_cases_tac(tm("\{n} == 0")),
        both([l("MEM"),a("SUB_0"),thm("enc_slot_zero")]),arw([thm("cl_slot"),thm("enc_slot_zero"),a("SUB_0")]),
        @tactics.try_tac(@meson.asm_meson_tac(ths([])))]),
    ])))
  let _ = lemma("enc_order_has","∀ s : Num, s < 19 → MEM(s,cl_order)",
    seq([@tactics.conv_tac(@calc_num.expand_cases_conv),rw([thm("cl_order"),l("MEM")]),calc(),rw([])]))
  let _ = lemma("enc_columns_read","∀ cl : List[Num], ∀ ip : \{bs}, ∀ p : Num, ∀ n : Num, "+
    "LENGTH(cl) == 19 && enc_columns(cl_order,cl,ip,p,n) → cl_fields(ip,p,n,cl)",
    seq([rw([thm("cl_fields")]),strip(),arw([]),@tactics.match_mp_tac(thm("enc_slot_present")),asimp([thm("enc_order_has")])]))
}

///|
let column_words = "∀ cl : List[Num], ∀ nc : Num, ∀ ws : \{word_list}, "

///|
let column_cells : String = "(∀ i : Num, i < 19 → (if i < \{check_nc} { "+
  "EL(i+1,\{check_ws}) == word(3+256*EL(EL(i,cl_order),\{alpha_cl})) } else {EL(EL(i,cl_order),\{alpha_cl}) == 0}))"

///|
let column_req = "\{record_cl} && \{check_nc} <= 19 && \{column_cells}"

///|
fn column_packet() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ip = fast_ip
  let p = fast_cursor
  let i = "(i : Num)"
  let fs = backlog_fs
  let cl = alpha_cl
  let nc = check_nc
  let fields = column_list
  let f = "EL(\{i},\{fs})"
  let ok = "ALL((v : (Num,Num)) => FST(v) == 3 && SND(v) < 8,\{fs})"
  let ar = seq([arw([]),@int.asm_arith_tac])
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let _ = lemma("enc_threes","∀ fields : \{fast_fields_ty}, \{ok} → packet_legal(fields) && "+
    "(∀ p : Num, field_end(fields,p) == p+3*LENGTH(fields))",
    seq([@lists.list_induct_tac,rw([l("ALL"),l("LENGTH"),thm("packet_legal"),thm("field_end")]),strip(),
      asimp([]),calc(),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_threes_read","∀ fields : \{fast_fields_ty}, ∀ ip : \{bs}, ∀ p : Num, ∀ i : Num, "+
    "\{ok} && write_fields(fields,ip,p) && i < LENGTH(fields) → fixed_field(ip,p+3*i,3,SND(\{f}))",
    seq([@lists.list_induct_tac,gen(),@tactics.struct_cases_tac(@bool.spec(tm(i),@nums.thm("num_CASES"))),
      rw([l("ALL"),l("LENGTH"),l("EL"),l("HD"),l("TL"),thm("write_fields"),a("LT_0"),a("LT_SUC"),
        a("MULT_CLAUSES"),a("ADD_CLAUSES"),arith("∀ p : Num, ∀ j : Num, p+(3+3*j) == p+3+3*j")]),
      strip(),@logic.use_eqs(t=>@basics.is_eq(t) && (@logic.head_name(@equal.lhs(t)) catch { _ => "" })=="FST"),arw([]),@tactics.try_tac(solve(@int.asm_arith_tac)),
      @tactics.try_tac(seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])]))]))
  let size = l("LENGTH_LIST_OF_SEQ")
  let at_ = l("EL_LIST_OF_SEQ")
  let _ = lemma("enc_column_fields",column_words+"\{column_req} → "+
    "LENGTH(\{fields}) == nc && packet_legal(\{fields}) && enc_fields_at(ws,1,\{fields}) && "+
    "(∀ p : Num, field_end(\{fields},p) == p+3*nc) && "+
    "(∀ ip : \{bs}, ∀ p : Num, write_fields(\{fields},ip,p) → cl_fields(ip,p,nc,cl))",
    seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
      have(ok.replace_all(old=fs,new=fields),seq([rw([@equal.gsym(l("ALL_EL")),size]),strip(),
        get_fact("enc_cl_symbol",[i]),get_fact("enc_code_depth",[cl,"EL(\{i},cl_order)","7","(false : Bool)"],tac=ar),
        asimp([at_]+pair),@int.asm_arith_tac])),
      get_fact("enc_threes",[fields],tac=arw([])),both([size]),arw([]),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([rw([thm("enc_fields_at"),size]),strip(),@tactics.undisch_then(tm(column_cells),t=>@tactics.mp_tac(@bool.spec(tm("(b : Num)"),t))),
          have("(b : Num) < 19",@int.asm_arith_tac),asimp([at_,arith("∀ b : Num, 1+b == b+1"),arith("3 <= 15")]+pair)]),
        seq([strip(),@tactics.match_mp_tac(thm("enc_columns_read")),arw([thm("enc_columns"),thm("rfc_table_sizes")]),strip(),
          @tactics.undisch_then(tm(column_cells),t=>@tactics.mp_tac(@bool.spec(tm(i),t))),
          @class.asm_cases_tac(tm("\{i} < \{nc}")),arw([]),@tactics.disch_tac,
          get_fact("enc_threes_read",[fields,ip,p,i],tac=arw([size])),
          @tactics.pop_assum(t=>@tactics.mp_tac(t)),asimp([at_]+pair)]),
      ]))]))
}
