// The outside heap accounts for the whole unchanged suffix of work and
// for all memory gaps. The regions impose no address ordering.
///|
let mem_type = "(Limit_t,List[Word[8]])"

///|
let outside = "enc_outside((outside : \{heap}))"

///|
let image_args : Array[String] = [src,dst,tptr,wp,nw,source,buf,table_data]

///|
fn regions(p : String,ws : Array[String]) -> String {
  "enc_regions(\{(image_args+[p]+ws.map(as_word)).join(",")})"
}

///|
fn image(p : String,ws : Array[String],m : String) -> String {
  "region_image(\{regions(p,ws)},(outside : \{heap}),\{m})"
}

///|
fn Format::memory(f : Format,m : String) -> String {
  let w = committed("FST(\{f.record_})","LENGTH(SND(\{f.record_}))")
  "(if \{f.enabled} { \{image("SND(\{f.record_})",w,m)} } else { \{image(nil,dirty,m)} })"
}

///|
fn placement() -> Unit raise {
  let m = "(m : \{mem_type})"
  def("enc_outside","\{outside} == ((h : \{heap}) => h == outside)")
  let header_cells = "enc_header_regions(\{hcells[:3].to_owned().join(",")})"
  let d = hcells[3]
  let joined = hcells[:3].to_owned().map(a=>"\{d} == \{a}").join(" || ")
  let aux = "if \{joined} { (0,\{nil}) } else { \{d} }"
  let entries = ["(val(\{src}),\{source})","(val(\{dst}),APPEND(\{prefix_bytes},drop(\{pos},\{buf})))",
    "(val(\{tptr}),\{table_data})"]+dirty.mapi((i,w)=>{
      let off = if i==0 {""} else {"+\{4*i}"}
      "(val(\{wp})\{off},if \{short_work} { \{nil} } else { serialise_i32(\{as_word(w)}) })"
    })+[aux]
  def("enc_regions",
    "\{regions(prefix_bytes,dirty)} == "+entries.rev_fold(init=header_cells,(r,p)=>"CONS(\{p},\{r})"),
    doc="Source, exact destination prefix and unchanged suffix, dictionary or CRC table, six little-endian control words when work has at least 64 bytes, and distinct read-only length headers. All other bytes belong to the identical outside heap.")
  let decl = ["src","dst","t","work","nw","input","buf","tab","prefix"]+dirty
  let vars = decl.map(v=>"∀ \{typed(v)}, ").join("")+"∀ outside : \{heap}, ∀ m : \{mem_type}, "
  let pending = stars([source_mem,output(prefix_bytes),workspace(dirty),table_mem]+headers,outside)
  let rules = [thm("enc_outside"),@equal.gsym(thm("region_whole")),thm("enc_regions"),
    thm("enc_headers_frame"),thm("region_cons"),thm("enc_extra"),thm("enc_work"),thm("enc_out"),
    thm("pts_nil"),thm("star_emp_l"),thm("enc_star_emp"),@pair.thm("FST"),@pair.thm("SND")]+star_rules()
  let _ = lemma("enc_layout",vars+"\{image(prefix_bytes,dirty,m)} == \{pending}(heap_of(m))",
    seq([gen(),@class.asm_cases_tac(tm(short_work)),@class.asm_cases_tac(tm(joined)),arw(rules)]))
  scratch_layout(vars,joined,pending,rules)
  standard_layout(vars,joined,pending,rules)
  let pure = "(h1 : \{heap}) => (c : Bool) && (fr : \{hprop})(h1)"
  for (name,extra) in [("enc_frame",[]),("enc_frame_fast",["tp","ht"]),("enc_frame_std",["tp","ht","chain","trees"])] {
  let fields = extra+["a","b","d","e","u","v"]
  let fields = fields.map(v=>"\{v} : \{hprop}")
  let view = (tail : String)=>stars(fields.map(v=>"(\{v})"),tail)
  let _ = lemma(name,fields.map(v=>"∀ \{v}, ").join("")+"∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, "+
    "\{view(pure)}(h) == (c && \{view("fr")}(h))",
    seq([gen(),rw([@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")])]))
}
}
