// Predicate characterizing candidate match spans that do not straddle
// the history/source buffer boundary.

///|
fn same_span_rules() -> Unit raise {
  def(
    "enc_same_span",
    "enc_same_span((hist : \{bs}),(from : Num),(limit : Num)) == (LENGTH(hist) <= from || from+limit <= LENGTH(hist))",
  )
}
