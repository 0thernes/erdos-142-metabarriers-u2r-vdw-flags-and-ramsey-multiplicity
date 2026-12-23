# Replication & Clean-Room Verification Guide

Every formal proof, axiom audit, independent kernel re-check, zero-float Python oracle check,
live negative tamper test, and AMS-LaTeX monograph PDF build in this repository is 100%
reproducible from a clean checkout.

## Prerequisites
- **Lean 4:** `elan` with pinned `leanprover/lean4:v4.36.0` (auto-selected via `lean-toolchain`; zero external Lean packages / zero Mathlib download required).
- **Python:** Python 3.10+ (standard library only: `ast`, `fractions`, `math`, `os`, `re`, `subprocess`, `tempfile`).
- **LaTeX (optional, for PDF rebuild):** Tectonic (`tectonic -X compile paper/main.tex`).

## Step-by-Step Verification

```bash
# 1. Build all zero-Mathlib Lean 4 libraries (autoImplicit = false, warningAsError = true)
lake build MetaFrontier Challenge Solution VerifyAxioms

# 2. Verify exact kernel axioms and diff against committed transcript
lake env lean VerifyAxioms.lean > /tmp/axioms.txt
diff -u audit_artifacts/verify_axioms_output.txt /tmp/axioms.txt
python3 scripts/check_readme_axioms.py

# 3. Independent kernel re-verification from fresh environment
lake env leanchecker --fresh MetaFrontier
lake env leanchecker --fresh Solution

# 4. Run AST-audited zero-float, zero-ast.Div Python oracle + live Lean kernel tamper test
python3 scripts/verify_meta_frontier.py --tamper-test

# 5. Verify SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

## Rebuilding the Monograph PDF

```bash
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates
```
