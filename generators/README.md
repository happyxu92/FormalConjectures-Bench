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

Both the official verifier and local `./check.sh` use `KernelCheck.lean`:

- Read the compiled declarations (including private data) of every candidate module
  in `Target`'s import closure. Replay them in dependency order through Lean's
  kernel, using only pinned external imports. The replay does not execute
  candidate initializers or consume their axiom summaries.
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
