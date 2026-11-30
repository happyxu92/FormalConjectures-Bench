import unittest
from pathlib import Path

from generate_tasks import add_submission_import, open_context, render_template, required_closers


class LeanModuleTests(unittest.TestCase):
    def test_submission_import_is_inserted_after_module_imports(self):
        prefix = ["module", "", "public import FormalConjecturesUtil", "meta import Extras", "", "namespace Demo"]
        self.assertEqual(
            add_submission_import(prefix),
            [*prefix[:4], "import FormalConjecturesBench.Submission", *prefix[4:]],
        )

    def test_legacy_import_order(self):
        prefix = ["import FormalConjectures.Util.ProblemImports", "", "namespace Demo"]
        self.assertEqual(
            add_submission_import(prefix),
            [prefix[0], "import FormalConjecturesBench.Submission", *prefix[1:]],
        )

    def test_target_closes_public_section(self):
        self.assertEqual(required_closers(["@[expose] public section", "namespace Demo"]), ["end Demo", "end"])

    def test_golden_context_retains_only_relevant_scoped_opens(self):
        self.assertEqual(
            open_context(
                ["open Nat", "open Unrelated in", "theorem previous : True := by", "  open Local in",
                 "  trivial", "open Fixture in", "/-- Target statement. -/"],
                modern=True,
            ),
            "open Nat\nopen Fixture",
        )

    def test_legacy_submission_template_does_not_change(self):
        task = Path(__file__).resolve().parent.parent / "tasks/erdosproblems-26-erdos-26"
        expected = (task / "environment/data/FormalConjecturesBench/Submission.lean").read_text(encoding="utf-8")
        self.assertEqual(
            render_template("Submission.lean.tmpl", {
                "canary": expected.splitlines()[0].removeprefix("-- "),
                "submission_module_header": "",
                "support_import": "FormalConjectures.Util.ProblemImports",
                "submission_section": "",
            }),
            expected,
        )


if __name__ == "__main__":
    unittest.main()
