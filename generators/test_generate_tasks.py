import io
import runpy
import shlex
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from tempfile import TemporaryDirectory

from generate_tasks import add_submission_import, generate_task, open_context, render_template, required_closers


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

    def test_submission_import_follows_multiline_import_and_comment(self):
        prefix = ["module", "public import", "  Extras /- note", "-/", "namespace Demo"]
        self.assertEqual(
            add_submission_import(prefix),
            [*prefix[:4], "import FormalConjecturesBench.Submission", *prefix[4:]],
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


def generate_fixture_task(
    root: Path, prefix: str, *, modern: bool = False, theorem_header: str = "theorem fixture : True"
) -> Path:
    source = root / "upstream"
    source.mkdir()
    (source / "lake-manifest.json").write_text('{"packages": []}', encoding="utf-8")
    if modern:
        (source / "FormalConjecturesUtil.lean").touch()
    prefix = prefix.rstrip()
    prefix_lines = len(prefix.splitlines())
    (source / "Fixture.lean").write_text(
        f"{prefix}\n@[category test]\n{theorem_header} := by trivial\n", encoding="utf-8"
    )
    instance = {
        "instance_id": "fixture",
        "source_file": "Fixture.lean",
        "attribute_line": prefix_lines + 1,
        "declaration_line": prefix_lines + 2,
        "theorem_name": "fixture",
    }
    generate_task(
        instance, source, root, root / "tasks", {"formal_conjectures_remote": "https://example.com/upstream"}, None
    )
    return root / "tasks/fixture"


class UnicodeHeaderTests(unittest.TestCase):
    def test_generated_checkers_preserve_non_bmp_header_and_reject_changes(self):
        header = 'theorem fixture (x : ℝ) :\n    𝓝 x = 𝓝 x ∧ ' + r'"a\\b\"c" = "a\\b\"c"'
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(
                Path(directory), "import FormalConjectures.Util.ProblemImports", theorem_header=header
            )
            data = task / "environment/data"
            target = (data / "FormalConjecturesBench/Target.lean").read_text(encoding="utf-8")
            checkers = [task / "tests/test_target.py", data / "checker/test_target.py"]
            self.assertEqual(checkers[0].read_bytes(), checkers[1].read_bytes())
            for path in checkers:
                with self.subTest(checker=path.relative_to(task)):
                    checker = runpy.run_path(str(path))
                    self.assertEqual(checker["EXPECTED_HEADER"], header)
                    check = checker["check_frozen_prefix_and_header"]
                    self.assertTrue(check(target).lstrip().startswith("by"))
                    for text, message in [
                        (target.replace("𝓝", "𝓟", 1), "Target theorem header changed"),
                        (target.replace(" := by", " by", 1), "Target theorem no longer has a proof assignment"),
                    ]:
                        errors = io.StringIO()
                        with redirect_stderr(errors), self.assertRaises(SystemExit) as rejected:
                            check(text)
                        self.assertEqual(rejected.exception.code, 1)
                        self.assertEqual(errors.getvalue().strip(), message)


class DockerfileTests(unittest.TestCase):
    def generate_dockerfile(self, header: str, *, modern: bool = False) -> str:
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), header, modern=modern)
            return (task / "environment/Dockerfile").read_text(encoding="utf-8")

    def test_prebuilds_only_distinct_external_imports_before_pruning(self):
        dockerfile = self.generate_dockerfile("""\
import FormalConjectures.Util.ProblemImports
import FormalConjectures.Wikipedia.Schinzel -- extra problem dependency
import «FormalConjectures».Wikipedia.Schinzel
/- import Ignored
   /- import AlsoIgnored -/ -/
import Mathlib.Topology.Basic
import FormalConjecturesBench.Helper
import Lean

def doc := "first line
import NotAnImport"
""")
        build = next(line for line in dockerfile.splitlines() if line.startswith("    lake build "))
        self.assertEqual(shlex.split(build.removesuffix(" && \\")), [
            "lake", "build", "FormalConjectures.Util.ProblemImports",
            "FormalConjectures.Wikipedia.Schinzel", "Mathlib.Topology.Basic",
        ])
        self.assertLess(dockerfile.index(build), dockerfile.index("RUN find /opt/formal-conjectures/FormalConjectures"))

    def test_legacy_smoke_runs_as_ubuntu_even_without_extra_imports(self):
        dockerfile = self.generate_dockerfile("import FormalConjectures.Util.ProblemImports")
        self.assertIn("    lake build FormalConjectures.Util.ProblemImports &&", dockerfile)
        self.assertIn('WORKDIR /app\nENV HOME=/home/ubuntu\nUSER ubuntu\n', dockerfile)
        self.assertTrue(dockerfile.endswith("RUN lake build +FormalConjecturesBench.Target\n"))
        self.assertLess(dockerfile.index("chown -R ubuntu:ubuntu"), dockerfile.index("USER ubuntu"))

    def test_modern_prebuild_uses_module_targets_and_retains_smoke(self):
        dockerfile = self.generate_dockerfile("""\
module
public import FormalConjecturesUtil
meta import all FormalConjectures.ErdosProblems.«961»
""", modern=True)
        build = next(line for line in dockerfile.splitlines() if line.startswith("    lake build "))
        self.assertEqual(shlex.split(build.removesuffix(" && \\")), [
            "lake", "build", "+FormalConjecturesUtil", "+FormalConjectures.ErdosProblems.«961»",
        ])
        self.assertLess(dockerfile.index(build), dockerfile.index("RUN rm -rf /opt/formal-conjectures/FormalConjectures"))
        self.assertEqual(dockerfile.count("RUN lake build +FormalConjecturesBench.Target"), 1)
        self.assertIn("USER ubuntu\n", dockerfile)
        self.assertTrue(dockerfile.endswith(
            "RUN lake build +FormalConjecturesBench.Target && \\\n"
            "    lake env lean /opt/formal-conjectures-bench-checker/GoldenCheck.lean\n"
        ))


if __name__ == "__main__":
    unittest.main()
