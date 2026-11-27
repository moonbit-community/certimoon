from pathlib import Path
import tempfile
import unittest

import check_decl_calls


class CheckDeclCallsTest(unittest.TestCase):
    def test_finds_only_wrapped_functions(self):
        text = (
            "@simp.rewrite_tac(ths([a])) @simp.rewrite_tac_x @tactics.prove(g, t)\n"
            "@tactics.prove_hyp(a, b) @drule.match_mp(th) @tactics.mp_tac(th)\n"
            "@meson.asm_meson_tac(x) @meson.gen_meson_tac(1, 2, 3, x)\n"
            "@tactics.match_accept_tac)\n"
        )
        found = [m.group(0) for m in check_decl_calls.direct_calls(text)]
        self.assertEqual(found, [
            "@simp.rewrite_tac", "@tactics.prove", "@drule.match_mp",
            "@meson.asm_meson_tac", "@tactics.match_accept_tac",
        ])

    def test_fix_renames_and_skips_tests(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools").mkdir()
            (root / "pkg").mkdir()
            source = root / "pkg" / "a.mbt"
            test = root / "pkg" / "a_test.mbt"
            source.write_text("let t = @simp.asm_rewrite_tac(xs)\n")
            test.write_text("let t = @simp.asm_rewrite_tac(xs)\n")
            calls = list(check_decl_calls.sources(root, ["pkg"]))
            self.assertEqual(calls, [source])
            text = source.read_text()
            m = next(check_decl_calls.direct_calls(text))
            self.assertEqual(m.group(2), "asm_rewrite_tac")


if __name__ == "__main__":
    unittest.main()
