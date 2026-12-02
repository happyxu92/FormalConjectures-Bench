import io
import os
import runpy
import shlex
import shutil
import tomllib
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from generate_tasks import TARGET_MARKER, add_submission_import, generate_task, render_template, required_closers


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
    root: Path, prefix: str, *, modern: bool = False, theorem_header: str = "theorem fixture : True",
    namespace: tuple[str, ...] = (), instance_fields: dict | None = None,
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
        "theorem_name": ".".join((*namespace, "fixture")),
        "namespace": list(namespace),
        **(instance_fields or {}),
    }
    generate_task(
        instance, source, root, root / "tasks", {"formal_conjectures_remote": "https://example.com/upstream"}, None
    )
    return root / "tasks/fixture"


class InstructionExportTests(unittest.TestCase):
    def test_starts_with_proof_objective_then_target_docstring_and_lean_without_canary(self):
        prefix = (
            "import Lean\n/-! Unrelated module documentation. -/\n"
            "/-- Unrelated helper documentation. -/\ndef helper := True\n/--\n"
            "  Show that $x = x$.\n\n  A note with a nested comment /- nested -/.\n-/\n"
            "-- Comment before attributes."
        )
        header = 'theorem fixture (x : ℕ) :\n    x = x ∧ "```" = "```"'
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(
                Path(directory), prefix, theorem_header=header, instance_fields={"benchmark_bucket": "gold_solution"},
            )
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            target = (task / "environment/data/FormalConjecturesBench/Target.lean").read_text(encoding="utf-8")
            declaration = target.partition(TARGET_MARKER + "\n")[2].strip()
            self.assertEqual(declaration, f"{header} := by\n  sorry")
            self.assertTrue(instruction.startswith(
                "Prove the Lean theorem `fixture` in `/app/FormalConjecturesBench/Target.lean`.\n\n"
                "## Problem description\n\nShow that $x = x$.\n\nA note with a nested comment /- nested -/.\n\n"
            ))
            _, _, lean_body = target.partition("\n")
            self.assertIn(f"## Lean 4 target\n\n````lean\n{lean_body}````\n\n## Proof plan", instruction)
            self.assertNotIn("harbor-canary", instruction)
            self.assertNotIn("Show that", target)  # Gold Target.lean still strips source comments.
            for unrelated in ("Unrelated", "Comment before attributes", "by trivial", "Original problem description"):
                self.assertNotIn(unrelated, instruction)
            self.assertIn("def helper := True", target)

    def test_requires_visible_proof_plan_before_code_and_in_final_reply(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), "import Lean")
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            _, heading, rest = instruction.partition("## Proof plan\n\n")
            self.assertTrue(heading)
            plan, heading, _ = rest.partition("\n## Submission rules\n")
            self.assertTrue(heading)
            for requirement in (
                "Before writing the Lean 4 proof, share a visible, detailed proof plan.",
                "intermediate lemmas or results",
                "If you complete the task, include a **Proof plan** section in your final reply.",
                "match the submitted Lean proof",
                "checks you actually ran and their results",
            ):
                self.assertIn(requirement, plan)

    def test_omits_copyright_header_only_from_markdown(self):
        copyright_header = "/-\nCopyright 2025 The Formal Conjectures Authors.\nLicensed under the Apache License.\n-/\n"
        source_body = "/- This context is not a copyright header. -/\nimport Lean\n/-- Prove the fixture. -/"
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), copyright_header + source_body)
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            target = (task / "environment/data/FormalConjecturesBench/Target.lean").read_text(encoding="utf-8")
            self.assertIn("harbor-canary", target)
            self.assertIn(copyright_header, target)
            self.assertNotIn("harbor-canary", instruction)
            self.assertNotIn("Copyright 2025", instruction)
            lean_body = target.split(copyright_header, 1)[1]
            self.assertIn(f"```lean\n{lean_body}```", instruction)

    def test_removes_proof_status_from_problem_description_and_lean_comments(self):
        prefix = (
            "import Lean\nnamespace Bench\n/-- An earlier statement.\n\n"
            "The DeepMind prover agent has found a formal proof for this statement.\n-/\n"
            "def helper := True\n/--\nDoes the fixture hold?\n\n"
            "The DeepMind prover agent has found a formal disproof of this\nstatement.\n-/"
        )
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), prefix, namespace=("Bench",))
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            target = (task / "environment/data/FormalConjecturesBench/Target.lean").read_text(encoding="utf-8")
            self.assertNotIn("DeepMind prover agent", instruction)
            self.assertIn("## Problem description\n\nDoes the fixture hold?\n\n## Lean 4 target", instruction)
            lean_body = target.partition("\n")[2]
            self.assertIn(f"```lean\n{lean_body}```", instruction)
            self.assertIn("An earlier statement", target)
            self.assertTrue(target.endswith("end Bench\n"))
            checker = runpy.run_path(str(task / "tests/test_target.py"))
            self.assertTrue(checker["check_frozen_prefix_and_header"](target).lstrip().startswith("by"))

    def test_uses_manifest_description_when_no_target_docstring_is_available(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(
                Path(directory),
                'import Lean\n/-- Helper documentation. -/\ndef helper := "/-- In a string. -/"\n'
                '-- /-- In a line comment. -/',
                instance_fields={"task_description": "Show that the fixture holds."},
            )
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            self.assertIn("## Problem description\n\nShow that the fixture holds.\n\n## Lean 4 target", instruction)

    def test_refutation_shows_original_question_and_transformed_target(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(
                Path(directory), "import Lean\n/-- Does the fixture hold? -/",
                theorem_header="theorem fixture : answer(sorry) ↔ False",
                instance_fields={
                    "benchmark_bucket": "open_problem",
                    "open_problem_pair_kind": "answer_boolean",
                    "open_problem_polarity": "refute",
                    "source_theorem_name": "fixture",
                    "theorem_name": "formal_conjectures_bench_refutation",
                },
            )
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            target = (task / "environment/data/FormalConjecturesBench/Target.lean").read_text(encoding="utf-8")
            declaration = target.partition(TARGET_MARKER + "\n")[2].strip()
            self.assertIn("## Problem description\n\nDoes the fixture hold?\n\n## Lean 4 target", instruction)
            self.assertIn("¬ (\n      False", declaration)
            lean_body = target.partition("\n")[2]
            self.assertIn(f"```lean\n{lean_body}```", instruction)
            self.assertNotIn("answer(sorry)", instruction)


class OfflineExportTests(unittest.TestCase):
    def test_agent_runs_offline_even_when_environment_allows_internet(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), "import Lean")
            config = tomllib.loads((task / "task.toml").read_text(encoding="utf-8"))
            self.assertIs(config["environment"]["allow_internet"], True)
            self.assertEqual(config["agent"]["network_mode"], "no-network")
            self.assertEqual(config["agent"]["timeout_sec"], 43200)
            instruction = (task / "instruction.md").read_text(encoding="utf-8")
            self.assertTrue(instruction.endswith(
                "## Offline execution\n\n"
                "Solve this task offline using only the local problem files and installed mathematical libraries. "
                "Do not use web search or retrieve any external resources, including papers, reference proofs, "
                "or solution code, through any tool or service.\n"
            ))
            self.assertNotIn("Internet access is enabled", instruction)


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


class KernelCheckTests(unittest.TestCase):
    def test_exports_separate_verifier_and_matching_kernel_checkers(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(
                Path(directory), "import Lean\nnamespace Bench.«audit.fixture»", namespace=("Bench", "«audit.fixture»")
            )
            config = tomllib.loads((task / "task.toml").read_text(encoding="utf-8"))
            self.assertEqual(config["artifacts"], ["/app/FormalConjecturesBench"])
            self.assertEqual(config["verifier"]["environment_mode"], "separate")
            self.assertIs(config["verifier"]["environment"]["allow_internet"], False)
            copy = task / "environment/data/checker"
            for name in ("KernelCheck.lean", "test_target.py"):
                self.assertEqual((task / "tests" / name).read_bytes(), (copy / name).read_bytes())
            self.assertIn("def targetName : Name := `Bench.«audit.fixture».fixture",
                          (copy / "KernelCheck.lean").read_text(encoding="utf-8"))
            dockerfile = (task / "tests/Dockerfile").read_text(encoding="utf-8")
            self.assertIn("COPY . /tests/", dockerfile)
            self.assertIn("cp -a /tests/golden_env /opt/formal-conjectures-bench-spec", dockerfile)
            self.assertNotIn("COPY data/", dockerfile)

    def test_exports_omit_golden_check_in_both_module_modes(self):
        for modern, prefix in [(False, "import Lean"), (True, "module\npublic import FormalConjecturesUtil")]:
            with self.subTest(modern=modern), TemporaryDirectory() as directory:
                task = generate_fixture_task(Path(directory), prefix, modern=modern)
                self.assertEqual(list(task.rglob("GoldenCheck.lean")), [])
                for rel in ("environment/Dockerfile", "tests/Dockerfile", "environment/data/check.sh",
                            "environment/data/checker/test_target.py", "tests/test_target.py"):
                    self.assertNotIn("GoldenCheck.lean", (task / rel).read_text(encoding="utf-8"), rel)

    def test_artifact_rebuild_copies_only_submitted_lean_sources(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            task = generate_fixture_task(root, "import Lean")
            task_dir = task / "environment/data"
            editable = task_dir / "FormalConjecturesBench"
            (editable / "Extra.lean").write_text("theorem extra : True := True.intro\n", encoding="utf-8")
            (task_dir / "lakefile.toml").write_text("not the trusted configuration", encoding="utf-8")
            packages = root / "packages"
            packages.mkdir()
            with patch.dict(os.environ, {"FCB_TESTS_DIR": str(task / "tests"), "FCB_TASK_DIR": str(task_dir),
                                         "FCB_DEPENDENCY_PACKAGES": str(packages)}):
                checker = runpy.run_path(str(task / "tests/test_target.py"))
            checker["check_editable_tree_shape"]()
            project = root / "build"
            checker["make_fresh_golden_project"](project, checker["editable_lean_sources"]())
            self.assertEqual((project / "lakefile.toml").read_bytes(),
                             (task / "tests/golden_env/lakefile.toml").read_bytes())
            self.assertTrue((project / "FormalConjecturesBench/Extra.lean").is_file())
            for bad in (editable / "fake.olean", editable / "link.lean"):
                if bad.suffix == ".lean":
                    bad.symlink_to(editable / "Extra.lean")
                else:
                    bad.touch()
                with self.subTest(artifact=bad.name), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                    checker["check_editable_tree_shape"]()
                bad.unlink()

    def test_checker_rejects_success_without_a_fresh_receipt(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            task = generate_fixture_task(root, "import Lean")
            tests = task / "tests"
            with patch.dict(os.environ, {"FCB_TESTS_DIR": str(tests)}):
                checker = runpy.run_path(str(tests / "test_target.py"))
            check = checker["check_kernel"]
            (root / checker["KERNEL_CHECK_RECEIPT"]).write_bytes(b"ok\n")
            with patch.dict(check.__globals__, {"run": lambda *args, **kwargs: CompletedProcess([], 0, "")}):
                errors = io.StringIO()
                with redirect_stderr(errors), self.assertRaises(SystemExit) as rejected:
                    check(root)
                self.assertEqual(rejected.exception.code, 1)
                self.assertIn("Lean kernel verification did not complete", errors.getvalue())

    @unittest.skipUnless(os.environ.get("FCB_TEST_LEAN_TOOLCHAIN"), "Set FCB_TEST_LEAN_TOOLCHAIN for Lean integration")
    def test_replays_import_closure_and_checks_trusted_type_and_axioms(self):
        toolchain = os.environ["FCB_TEST_LEAN_TOOLCHAIN"]
        qualified = ("Bench", "«audit.fixture»")
        with TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            task = generate_fixture_task(root, "import Lean\nnamespace Bench.«audit.fixture»", namespace=qualified)
            tests = task / "tests"
            with patch.dict(os.environ, {"FCB_TESTS_DIR": str(tests)}):
                checker = runpy.run_path(str(tests / "test_target.py"))

            def build(project, module_mode, target, submission="", helper=None):
                modules = project / "FormalConjecturesBench"
                modules.mkdir(parents=True)
                (project / "lakefile.toml").write_text(
                    'name = "fixture"\n[[lean_lib]]\nname = "FormalConjecturesBench"\n', encoding="utf-8"
                )
                (project / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
                header = "module\n" if module_mode else ""
                section = "@[expose] public section\n" if module_mode else ""
                imports = "import Lean\n"
                if helper is not None:
                    helper_path = modules / "Extra/Helper.lean"
                    helper_path.parent.mkdir()
                    helper_path.write_text(f"{header}import Lean\n{section}{helper}\n", encoding="utf-8")
                    imports += "import FormalConjecturesBench.Extra.Helper\n"
                (modules / "Submission.lean").write_text(
                    f"{header}{imports}{section}{submission}\n", encoding="utf-8"
                )
                (modules / "Target.lean").write_text(
                    f"{header}import FormalConjecturesBench.Submission\n{section}"
                    f"namespace Bench.«audit.fixture»\n{target}\nend Bench.«audit.fixture»\n", encoding="utf-8"
                )
                checker["check_build"](project)
                snapshot = project / "snapshot"
                checker["snapshot_build"](project, snapshot, [p.relative_to(project) for p in modules.rglob("*.lean")])
                return snapshot

            def expect_rejection(snapshot, text):
                errors = io.StringIO()
                with redirect_stderr(errors), self.assertRaises(SystemExit):
                    checker["check_kernel"](snapshot)
                self.assertIn(text, errors.getvalue())

            def check_corrupted_proofs(snapshot):
                # Corrupt only serialized test data after building a valid project. This
                # exercises the verifier, independent of the elaborator and source scan.
                corrupt = root / "CorruptFixture.lean"
                corrupt.write_text(r'''
import Lean
open Lean System

def main (args : List String) : IO Unit := do
  let [dir, moduleName, declName] := args | throw <| IO.userError "Expected fixture arguments"
  let mod := moduleName.toName
  let path := modToFilePath ⟨dir⟩ mod "olean"
  let #[(data, _)] ← readModuleDataParts #[path] | throw <| IO.userError "Expected legacy fixture"
  let name := (declName.splitOn "/").foldl Name.str .anonymous
  let some i := data.constants.findIdx? (·.name == name) |
    throw <| IO.userError "Fixture declaration not found"
  let .thmInfo info := data.constants[i]! | throw <| IO.userError "Expected fixture theorem"
  let constants := data.constants.set! i (.thmInfo { info with value := mkConst ``True.intro })
  let tmp := path.addExtension "tmp"
  saveModuleData tmp mod { data with constants }
  IO.FS.rename tmp path
''', encoding="utf-8")
                for mod, name in [("FormalConjecturesBench.Target", "Bench/audit.fixture/fixture"),
                                  ("FormalConjecturesBench.Extra.Helper", "more")]:
                    with self.subTest(corrupt_module=mod):
                        bad = root / ("corrupt-" + mod)
                        shutil.copytree(snapshot, bad)
                        result = checker["run"](["lean", "--run", str(corrupt), str(bad), mod, name], cwd=spec)
                        self.assertEqual(result.returncode, 0, result.stdout)
                        expect_rejection(bad, f"Kernel replay failed for {mod}")

            statement = "theorem fixture.{u} (α : Type u) : expected = True := "
            baseline = "def expected : Prop := True\n" + statement + "by sorry"
            good = "def expected : Prop := True\n" + statement + "helper"
            for modern in (False, True):
                spec = root / f"spec-{modern}"
                build(spec, modern, baseline)
                cases = [
                    (good, "theorem helper : True = True := more", "private theorem fact : True = True := rfl\n"
                     "theorem more : True = True := fact", None),
                    (good, "theorem helper : True = True := propext Iff.rfl", None, None),
                    (good, "private axiom bad : True = True\ntheorem helper : True = True := bad", None, "bad"),
                    (good, "theorem helper : True = True := by sorry", None, "sorryAx"),
                    (good.replace("expected : Prop := True", "expected : Prop := False"),
                     "axiom helper : False = True", None, "Trusted prefix declaration changed"),
                    ("theorem fixture : True := True.intro", "", None, "Missing trusted prefix declaration"),
                    ("def expected : Prop := True\ntheorem fixture : True := True.intro", "", None,
                     "Target type does not match the trusted spec"),
                    ("theorem other : True := True.intro", "", None, "Target module did not declare theorem"),
                ]
                for i, (target, submission, helper, rejection) in enumerate(cases):
                    with self.subTest(case=i, modern=modern):
                        snapshot = build(root / f"candidate-{modern}-{i}", modern, target, submission, helper)
                        with patch.dict(checker["check_kernel"].__globals__, {"SPEC_PROJECT": spec}):
                            if rejection is None:
                                checker["check_kernel"](snapshot)
                            else:
                                expect_rejection(snapshot, rejection)
                            if i == 0:
                                if not modern:
                                    check_corrupted_proofs(snapshot)
                                helper_olean = snapshot / "FormalConjecturesBench/Extra/Helper.olean"
                                if modern:
                                    helper_olean.with_suffix(".olean.private").unlink()
                                    expect_rejection(snapshot, "Helper.olean.private")
                                else:
                                    helper_olean.unlink()
                                    expect_rejection(snapshot, "Helper.olean")


class DockerfileTests(unittest.TestCase):
    def test_normalizes_cached_build_artifacts_before_unprivileged_builds(self):
        with TemporaryDirectory() as directory:
            task = generate_fixture_task(Path(directory), "module\npublic import FormalConjecturesUtil", modern=True)
            for path, next_step in [
                ("environment/Dockerfile", "USER ubuntu"),
                ("tests/Dockerfile", "-exec chown fcb-build:fcb-build"),
            ]:
                with self.subTest(path=path):
                    dockerfile = (task / path).read_text(encoding="utf-8")
                    before, marker, after = dockerfile.partition(
                        "RUN find /opt/formal-conjectures /opt/formal-conjectures-bench-spec"
                    )
                    self.assertTrue(marker)
                    self.assertIn("&& lake build +FormalConjecturesBench.Target", before)
                    self.assertNotIn(next_step, before)
                    normalize, chmod, remainder = after.partition("-exec chmod a+rX,go-w {} +\n")
                    self.assertTrue(chmod)
                    self.assertIn("-path '*/.lake/build/*'", normalize)
                    self.assertIn(next_step, remainder)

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
        self.assertTrue(dockerfile.endswith("RUN lake build +FormalConjecturesBench.Target\n"))


if __name__ == "__main__":
    unittest.main()
