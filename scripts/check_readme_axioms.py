#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md's verbatim VERIFY_AXIOMS block matches audit_artifacts/verify_axioms_output.txt."""

import os
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
README_PATH = os.path.join(REPO_ROOT, "README.md")
AXIOMS_PATH = os.path.join(REPO_ROOT, "audit_artifacts", "verify_axioms_output.txt")

START_MARKER = "<!-- VERIFY_AXIOMS_START -->"
END_MARKER = "<!-- VERIFY_AXIOMS_END -->"


def main() -> int:
    with open(README_PATH, "r", encoding="utf-8") as fh:
        readme = fh.read()
    with open(AXIOMS_PATH, "r", encoding="utf-8") as fh:
        expected = fh.read().replace("\r\n", "\n").strip()

    if START_MARKER not in readme or END_MARKER not in readme:
        print("ERROR: Missing VERIFY_AXIOMS markers in README.md", file=sys.stderr)
        return 1

    block = readme.split(START_MARKER, 1)[1].split(END_MARKER, 1)[0].strip()
    if block.startswith("```"):
        lines = block.splitlines()
        if len(lines) >= 2 and lines[-1].strip() == "```":
            block = "\n".join(lines[1:-1]).strip()

    if block != expected:
        print("ERROR: README.md VERIFY_AXIOMS block drifted from audit_artifacts/verify_axioms_output.txt", file=sys.stderr)
        return 1

    for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if bad in expected:
            print(f"ERROR: Forbidden axiom {bad} found in verify_axioms_output.txt", file=sys.stderr)
            return 1

    print(f"[PASS] README axiom block matches audit_artifacts/verify_axioms_output.txt ({len(expected.splitlines())} lines).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
