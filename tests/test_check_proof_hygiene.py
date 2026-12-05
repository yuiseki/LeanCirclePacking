import importlib.util
from pathlib import Path
import unittest

MODULE_PATH = Path(__file__).resolve().parents[1] / "scripts" / "check_proof_hygiene.py"
SPEC = importlib.util.spec_from_file_location("check_proof_hygiene", MODULE_PATH)
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)


class CommentAwareHygieneTests(unittest.TestCase):
    def test_ignores_banned_words_in_line_and_nested_block_comments(self):
        source = "-- sorry admit\n/- outer sorry /- nested native_decide -/ done -/\nby rfl"
        self.assertIsNone(CHECKER.FORBIDDEN.search(CHECKER.mask_comments_and_strings(source)))

    def test_ignores_banned_words_inside_strings(self):
        source = 'def note : String := "sorry and native_decide"\nby rfl'
        self.assertIsNone(CHECKER.FORBIDDEN.search(CHECKER.mask_comments_and_strings(source)))

    def test_detects_banned_proof_tokens(self):
        for source in ("by exact sorry", "by native_decide", "axiom unsafe : True", "Lean.ofReduceBool"):
            with self.subTest(source=source):
                self.assertIsNotNone(CHECKER.FORBIDDEN.search(CHECKER.mask_comments_and_strings(source)))


if __name__ == "__main__":
    unittest.main()
