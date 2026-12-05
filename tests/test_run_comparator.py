import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

MODULE_PATH = Path(__file__).resolve().parents[1] / "scripts" / "run_comparator.py"
SPEC = importlib.util.spec_from_file_location("run_comparator", MODULE_PATH)
RUNNER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(RUNNER)


class ComparatorRunnerTests(unittest.TestCase):
    def test_configuration_has_no_legacy_kernel_switch(self):
        config_path = Path(__file__).resolve().parents[1] / "comparator.json"
        config = json.loads(config_path.read_text(encoding="utf-8"))
        self.assertEqual(
            set(config),
            {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"},
        )
        self.assertEqual(len(config["theorem_names"]), 19)
        self.assertEqual(config["definition_names"], [])
        self.assertEqual(config["permitted_axioms"], ["propext", "Quot.sound", "Classical.choice"])
        for general in ("folkman_graham_oler_inequality", "oler_inequality_in_disk",
                        "unit_disk_packing_count_bound", "unit_disk_packing_radius_lower_bound"):
            self.assertIn(f"LeanCirclePacking.{general}", config["theorem_names"])

    def test_regular_mode_invokes_builtin_lake_comparator(self):
        with patch.object(RUNNER.subprocess, "run") as run:
            run.return_value.returncode = 0
            self.assertEqual(RUNNER.main([]), 0)
        run.assert_called_once_with(["lake", "comparator", "--config=comparator.json"], check=False)

    def test_paranoid_mode_is_forwarded(self):
        with patch.object(RUNNER.subprocess, "run") as run:
            run.return_value.returncode = 0
            self.assertEqual(RUNNER.main(["--paranoid"]), 0)
        run.assert_called_once_with(
            ["lake", "comparator", "--config=comparator.json", "--paranoid"], check=False
        )

    def test_unknown_options_are_rejected(self):
        with patch.object(RUNNER.subprocess, "run") as run:
            self.assertEqual(RUNNER.main(["--inadvisably-no-sandbox"]), 2)
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
