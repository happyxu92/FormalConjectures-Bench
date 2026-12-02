# Task Generation

`generate_tasks.py` renders Harbor task directories from reviewed manifest
entries. Generated tasks should not be hand-edited; change the manifest,
templates, or oracle inputs and regenerate instead.

By default the generator only emits entries with
`"inclusion_status": "included"`. Use `--include-candidates` for local pilot
work before licence/oracle review. For v1.0.0, remaining candidate entries are
marked as deferred and are outside the release unless explicitly generated for
repair work.

Generated Dockerfiles prebuild the upstream support module and any other
external imports in `Target.lean` before pruning upstream sources. The image
build then runs `lake build +FormalConjecturesBench.Target` as `ubuntu`
after copying the task and setting permissions, so unavailable dependencies
fail the Docker build.

## Recent Harbor export changes

Newest first. Previously exported task bundles must be regenerated to pick up
these changes.

- **`16ecffec6` — remove `GoldenCheck.lean` from exports.** The generator no
  longer emits `GoldenCheck.lean` in either the agent checker or `tests/`, and
  the agent image no longer runs it at build time. The image still runs
  `lake build +FormalConjecturesBench.Target` as `ubuntu`. Both the official
  verifier and local `./check.sh` still use `KernelCheck.lean` with the
  precompiled trusted theorem type. All 3,055 existing `tasks-v4/` tasks were
  regenerated; older task bundles were left unchanged because their checkers
  can still depend on `GoldenCheck.lean`.
- **Visible proof plan.** Generated `instruction.md` files ask the agent to
  share a proof plan before writing Lean code and, on completion, include the
  plan in its final reply alongside the actual verification results. This
  does not change the verifier.
- **Readable Lean cache artifacts.** Both images normalize `.lake/build`
  permissions after the last root build. This lets the agent and verifier
  build users read artifacts unpacked with mode `0600` without granting them
  write access to the cached dependencies.
- **Problem description and Lean 4 target.** `instruction.md` starts with the
  proof objective, followed by the theorem's source docstring and the generated
  `Target.lean` without the leading canary and copyright header.
  The exported Lean file itself is unchanged. For refutation tasks the Lean
  target is the negation of the original problem. If no theorem docstring is
  available, the manifest description is used when present.
- **Offline solving and 12-hour timeout.** New `task.toml` files
  set `[agent]` `network_mode = "no-network"` and `timeout_sec = 43200`.
  Generated `instruction.md` files now end with `## Offline execution`, which
  restricts solving to local problem files and installed libraries. The setup
  network policy is unchanged.
- **`1ada8407f` — isolated grading.** Export a separate verifier image,
  transfer only the submitted Lean sources, and rebuild from trusted project
  settings.
- **`1ada8407f` — declaration-by-declaration kernel checking.** The generated
  `KernelCheck.lean` uses `Lean.Environment.replay`, the same replay API used
  by `leanchecker`, to recheck declarations in dependency order across the
  target's candidate import closure, including private declarations. It then
  compares the target with its precompiled type and audits its dependencies
  against the axiom allowlist.
- **`2c4f5eb42` — exact transitive axiom audit.** Replace text-based checks with
  exact Lean name comparisons and require the audit to complete before
  accepting a submission. Kernel replay now performs this audit.
- **`a669f85b0` — import validation and Unicode headers.** Prebuild distinct
  upstream imports before pruning sources and build the target as `ubuntu`
  during image creation. Preserve non-BMP characters in the theorem header
  embedded in both checkers.
- **`af9f24815` — local Lean source search.** List
  `/opt/formal-conjectures/.lake/packages` as an explicit `rg` search root so
  dependencies under the hidden `.lake` directory are discoverable.
- **`5cec13f2b` — pinned Lean 4.33.1 exports.** Add manifest generation and
  single-task export from the same pinned upstream commit in a temporary Git
  worktree. Adapt the generated imports, image builds, and candidate selection
  to current upstream without changing released tasks.

## Lean 4.33.1 from a local checkout

The default Formal Conjectures commit is `d0fda0934a9d758a213534fe0c14936c4386f777`.
Override it with `FORMAL_CONJECTURES_COMMIT=<sha>`. The selected commit must be
available locally and use `leanprover/lean4:v4.33.1`. The first command writes
only candidate metadata. The second renders one Harbor task; `ONLY` is required.

```bash
FC=/path/to/formal-conjectures
make manifest-lean433 FORMAL_CONJECTURES_DIR="$FC"
make generate-lean433 FORMAL_CONJECTURES_DIR="$FC" ONLY=erdosproblems-1-lb
```

Both commands use a temporary Git worktree without changing your local branch
or files. Task generation uses the commit recorded in the manifest. Docker
builds fetch that same commit from the repository's `origin`, so it must be
available there as well.

Outputs go to `.cache/harbor-4.33.1/` by default. Find other IDs in
`v2_candidates.json` there. Neither command updates the released manifests or
`tasks/`, `tasks-v2/`, or `tasks-v3/`.

The new candidates use the current upstream statements and do not reuse old
oracles. Open propositions are emitted as prove/refute pairs. Value questions
and files importing other problem modules are excluded. See `v2_exclusions.csv`
for details.

## Checking generated files

Use `--check` to render the selected task set into a temporary directory and
compare it with the checked-in `tasks/` tree. This is intended for CI and local
stale-output checks:

```bash
make check-generated
make check-pilot-generated ONLY=<instance_id>
```

### Verification

Generated tasks require a Harbor version with [separate verifier support](https://docs.harborframework.com/tasks/verifier#separate-verifier-environment).
Harbor transfers `/app/FormalConjecturesBench` to the dedicated image built from
`tests/Dockerfile`. The checker accepts only regular `.lean` files there and
rebuilds from the trusted project configuration. Neither agent caches nor agent
build settings are reused. Verification has no network access.

Both the official verifier and local `./check.sh` run `KernelCheck.lean`
through `lean --run`, not the standalone `leanchecker` command:

- Read the compiled declarations (including private data) of every candidate
  module in `Target`'s import closure. Use `Lean.Environment.replay` to check
  declarations one by one in dependency order, using only pinned external
  imports. The replay does not execute candidate initializers or consume their
  axiom summaries.
- Compare the full theorem type with the type compiled from the frozen sources at
  image build time. Its placeholder proof is not added to the replay environment.
- Audit the replayed theorem's transitive dependencies against the axiom allowlist.

The official verifier builds candidate sources under an unprivileged account;
only the trusted checker writes the reward. Regenerate task bundles and rebuild
both images to pick up updates; old exports do not change automatically.

Run the kernel replay integration tests using the toolchain pinned by your task:

```bash
FCB_TEST_LEAN_TOOLCHAIN=leanprover/lean4:v4.33.1 python3 -m unittest discover -s generators
```
