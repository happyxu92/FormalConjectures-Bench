#!/usr/bin/env python3
"""Run a command with a temporary checkout path appended to its arguments."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path, help="Local upstream Git repository")
    pin = parser.add_mutually_exclusive_group(required=True)
    pin.add_argument("--commit", help="Upstream commit SHA")
    pin.add_argument("--manifest", type=Path, help="Read the upstream commit SHA from this manifest")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("Pass a command after --")

    commit = args.commit
    if args.manifest is not None:
        try:
            commit = json.loads(args.manifest.read_text(encoding="utf-8"))["source"]["formal_conjectures_commit"]
        except (OSError, ValueError, TypeError, KeyError) as exc:
            parser.error(f"Cannot read upstream commit from {args.manifest}: {exc}")
    if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-fA-F]{7,64}", commit):
        parser.error("Specify a commit SHA, not a branch or tag")

    git = ["git", "-C", str(args.repo)]
    resolved = subprocess.run(
        [*git, "rev-parse", "--verify", f"{commit}^{{commit}}"], text=True, capture_output=True,
    )
    if resolved.returncode:
        parser.error(f"Cannot resolve commit {commit} in {args.repo}. Check the repository path or fetch the commit first.")

    with tempfile.TemporaryDirectory(prefix="fcb-upstream-") as temp:
        checkout = str(Path(temp) / "checkout")
        subprocess.run([*git, "worktree", "add", "--quiet", "--detach", checkout, resolved.stdout.strip()], check=True)
        try:
            return subprocess.run([*command, checkout]).returncode
        finally:
            subprocess.run([*git, "worktree", "remove", "--force", checkout], check=True)


if __name__ == "__main__":
    raise SystemExit(main())
