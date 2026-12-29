// All three ABIs use the same four length cells. A zero-length object
// may be shared, so the layout de-duplicates equal headers before use.
///|
let table_data = "(tab : \{bs})"

///|
let table_len = "LENGTH(\{table_data})"

///|
let tptr = "(t : Word[32])"

///|
let table_mem = "pts(val(\{tptr}),\{table_data})"

///|
let nw = "(nw : Num)"

///|
let mode = "(mode : Word[32])"

///|
let has = "(has : Word[32])"

///|
let wp = "(work : Word[32])"

///|
let table_ok = "\{table_len} < 2147483648 && val(\{tptr})+\{table_len} <= 4294967296"

///|
let table_valid = "8192 <= \{table_len} && crc_table_ok(take(8192,\{table_data}))"

///|
let short_work = "\{nw} < 64"

///|
let short_tab = "\{table_len} < 8192"

///|
let common = "\{source_ok} && \{dest_bounds} && \{table_ok} && \{nw} < 2147483648 && val(\{wp})+\{nw} <= 4294967296"

///|
let ptrs : Array[String] = [src,dst,wp,tptr]

///|
let lengths : Array[String] = [source_len,cap,nw,table_len]

///|
let hcells : Array[String] = ptrs.mapi((i,p)=>"(val(word_sub(\{p},word(4))),serialise_i32(word(\{lengths[i]})))")

///|
let headers : Array[String] = ["enc_headers(\{hcells[:3].to_owned().join(",")})","enc_extra(\{hcells.join(",")})"]

///|
let unchanged : Array[String] = [source_mem,table_mem]+headers

///|
fn workspace(ws : Array[String]) -> String {
  "enc_work(\{wp},\{nw},\{ws.map(as_word).join(",")})"
}

///|
let base_cells : Array[String] = [source_mem,output(nil),workspace(dirty),table_mem]

///|
let base_mem : String = stars(base_cells+headers,frame)

///|
priv struct Format {
  name : String
  entry : String
  gzip : Bool
  raw : Bool
  standard : Bool
  hsize : String
  id : String
  head : String
  tail : String
  hist : String
  hlen : String
  short : String
  valid : String
  enabled : String
  result : String
  record_ : String
  post : String
  args : Array[String]
  vars : Array[String]
  locals : Int
}

///|
fn format(name : String,standard~ : Bool = false) -> Format {
  let gzip = name=="gzip"
  let raw = name=="raw"
  let entry = if raw { "deflate_raw" } else { name+"_deflate" }
  let hsize = if raw { "0" } else if gzip { "10" } else { "enc_zsize(\{has})" }
  let id = if raw || gzip { "0" } else { "adler32(\{table_data})" }
  let hist = if gzip {src} else {tptr}
  let hlen = if gzip {"0"} else {"enc_hlen(\{has},\{table_len})"}
  let head = "enc_head(\{hsize},\{id})"
  let tail = if raw {nil} else if gzip {"store_gtail(\{source})"} else {"store_be32(adler32(\{source}))"}
  let short = if gzip { "(\{short_work} || \{short_tab})" } else { short_work }
  // Keep the early exits together with Store. The second contract for
  // this native entry borrows the scratch arrays after both Fast gates.
  let rejected = if gzip { "(\{nw} < 196672 || \{short_tab})" } else { "\{nw} < 196672" }
  let rejected_std = if gzip { "(\{nw} < 360512 || \{short_tab})" } else { "\{nw} < 360512" }
  let valid = common+" && (\{mode} == word(1) → \{rejected}) && (\{mode} == word(2) → \{rejected_std})"+(if gzip {" && (!(\{short_tab}) → crc_table_ok(take(8192,\{table_data})))"} else {""})
  let enabled = "(!(\{short}) && \{mode} == word(0))"
  let args = ["src","dst","mode","t"]+(if gzip {[]} else {["has"]})+["work"]
  let vars = args+["input","buf","tab","nw"]+dirty
  let data = "\{head},\{source},\{tail},\{cap}"
  let result = "enc_status(\{short},\{mode},\{data})"
  let record_ = "store_commit(\{data})"
  let out = "(if \{enabled} { SND(\{record_}) } else { \{nil} })"
  let words = committed("FST(\{record_})","LENGTH(SND(\{record_}))")
  let final_ws = "(if \{enabled} { \{workspace(words)} } else { \{workspace(dirty)} })"
  let post = stars([source_mem,output(out),final_ws,table_mem]+headers,frame)
  {name,entry,gzip,raw,standard,hsize,id,head,tail,hist,hlen,short,valid,enabled,result,record_,post,args,vars,
    locals: if raw {4} else if gzip {6} else {7}}
}

///|
fn Format::spec(self : Format,inner : Bool) -> FunctionSpec {
  function_spec(self.name+(if inner {"_entry"} else {""}),self.vars,self.args,if inner {self.locals} else {0},
    base_mem,self.result,self.post,requires=self.valid)
}

///|
fn contract_rules() -> Unit raise {
  define_headers()
  def("enc_work","\{workspace(dirty)} == (if \{short_work} { emp } else { \{stars(controls(dirty),"emp")} })")
  def("enc_zsize","enc_zsize(\{has}) == (if \{has} == word(0) { 2 } else { 6 })")
  def("enc_hlen","enc_hlen(\{has},n) == (if \{has} == word(0) { (0 : Num) } else { n })")
  def("enc_wire","enc_wire(h,xs,t) == APPEND(h,APPEND(spec_store_blocks(xs),t))")
  def("enc_status","enc_status(b,\{mode},h,xs,t,k) == (if b { (word(4294967292) : Word[32]) } else if \{mode} == word(0) { "+
    "if LENGTH(enc_wire(h,xs,t)) <= k { word(LENGTH(enc_wire(h,xs,t))) } else { \{full} } } else if \{mode} == word(1) || \{mode} == word(2) { word(4294967292) } else { word(4294967295) })")
  let _ = lemma("enc_header_length",
    "∀ n : Num, ∀ id : Num, enc_size(n) → LENGTH(enc_head(n,id)) == n",
    seq([rw([thm("enc_size")]),strip(),subst_vars(),rw([thm("enc_head"),thm("store_ghead"),thm("store_zhead"),thm("store_be32"),@lists.thm("LENGTH")]),calc(),rw([@lists.thm("LENGTH")]),calc(),rw([])]))
  let _ = lemma("enc_hlen_ok","∀ has : Word[32], ∀ n : Num, enc_hlen(has,n) <= n",
    seq([gen(),rw([thm("enc_hlen")]),@class.cond_cases_tac,@int.arith_tac]))
  let _ = lemma("enc_zsize_ok","∀ has : Word[32], enc_size(enc_zsize(has))",
    seq([gen(),rw([thm("enc_zsize"),thm("enc_size")]),@class.cond_cases_tac,rw([])]))
  let _ = lemma("enc_seed","val((word(1) : Word[32])) == 1",val_words_tac())
  let _ = lemma("enc_short_sign",
    "∀ n : Num, ∀ k : Num, enc_size(n) → (word_ilt(if k < n { (\{full} : Word[32]) } else { word(n) },word(0)) == (k < n))",
    seq([strip(),get_fact("enc_size_bound",["(n : Num)"],tac=arw([])),get_fact("zsmall_sign",["(n : Num)"]),
      @class.cond_cases_tac,arw([]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let _ = lemma("enc_hsize",
    "∀ has : Word[32], ∀ tab : \{bs}, LENGTH(enc_head(enc_zsize(has),adler32(\{table_data}))) == enc_zsize(has)",
    seq([gen(),@tactics.match_mp_tac(thm("enc_header_length")),rw([thm("enc_zsize_ok")])]))
  let _ = lemma("enc_gsize","LENGTH(enc_head(10,0)) == 10",
    seq([@tactics.match_mp_tac(thm("enc_header_length")),rw([thm("enc_size")])]))
  let _ = lemma("enc_commit",
    "∀ head : \{bs}, ∀ input : \{bs}, ∀ suffix : \{bs}, ∀ k : Num, LENGTH(head) <= k → "+
    "store_commit(head,input,suffix,k) == (if LENGTH(\{all_blocks})+LENGTH(suffix) <= k { (\{source_len},APPEND(\{all_blocks},suffix)) } "+
    "else { store_add(0,head,store_prefix(input,k-LENGTH(head))) })",
    seq([strip(),have("!(\{origin} > (k : Num))",@int.asm_arith_tac),arw([thm("store_commit"),@lists.thm("LENGTH_APPEND"),@lists.thm("APPEND_ASSOC")])]))
  let _ = lemma("enc_active",
    "∀ head : \{bs}, ∀ input : \{bs}, ∀ suffix : \{bs}, ∀ k : Num, "+
    "enc_status(false,word(0),head,input,suffix,k) == (if LENGTH(\{all_blocks})+LENGTH(suffix) <= k { word(LENGTH(\{all_blocks})+LENGTH(suffix)) } else { \{full} })",
    rw([thm("enc_status"),thm("enc_wire"),@lists.thm("LENGTH_APPEND"),@arith.thm("ADD_ASSOC")]))
}
