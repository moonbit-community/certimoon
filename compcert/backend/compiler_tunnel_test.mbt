// Kernel evaluation of Tunneling on the validated functions.
// See tunneling.mbt for the license.

///|
// Both entry branches disappear from the reachable code. In main,
// the successor of the call also skips the branch at PC 2.
fn compiler_tunnel_fixture() -> (Array[String], Array[@kernel.Thm]) raise {
  @compcert_backend.load()
  let inputs = compiler_ltl_graphs()
  let outputs = compiler_ltl_graphs(tunneled=true)
  let eval = tunneling_test_eval()
  let proofs = []
  for i, f in inputs {
    let proof = eval(@common.tm("tunneling_tunnel_function(\{f})"))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    assert_true(@basics.aconv(@kernel.rand(@kernel.concl(proof)), @common.tm(outputs[i])))
    proofs.push(proof)
  }
  (outputs, proofs)
}
