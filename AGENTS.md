# AGENTS.md — EntangleCert v1.0.0

## Architecture & Core Invariants
- **Strict Zero-Float Verification Kernel:** `src/entanglecert/` separates untrusted float64 SDP discovery (`discovery.py`, Clarabel/SciPy) from exact rational/Gaussian-rational (`Fraction`, `QMatrix`) verification (`rat_ldlt.py`, pillar modules, `verify.py`). Never introduce floating-point tolerances inside verification gates; strictly reject Clarabel `AlmostSolved` / `ALMOST_OPTIMAL` / `NEARLY_FEASIBLE`.
- **Pure-Init Lean 4.37.0 Tower:** `lean/` must stay 0 Mathlib, 0 `Classical.choice`, 0 `sorryAx`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 `bv_decide`, 0 `grind`, with axioms `<= {propext, Quot.sound}`.
- **Sequential Lean Execution:** Run `lake build`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`, `lean/neg/neg_*.lean`, and `pytest` sequentially (`concurrency: 1`) from `lean/` so `VerifyAxioms` never reads stale `.olean` artifacts.
- **CPU-Only / 0 B GPU:** Keep `CUDA_VISIBLE_DEVICES=-1` and `PYTHONUTF8=1`; zero GPU allocations.
- **Read-Only External Audits:** Suite D (`local_anchor_audit.py`) reads any local anchor file strictly read-only and falls back cleanly to synthetic parity on Linux CI.

## Quick Verification
```bash
cd lean
lake build EntangleCert VerifyAxioms EmitGoldenVectors Challenge
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
cd ..
uv run --no-sync python proofs/symbolic/verify_entangle_z3.py
uv run --no-sync python bench/run_all_suites.py
uv run --no-sync pytest -v
uv run --no-sync ruff format --check . && uv run --no-sync ruff check . && uv run --no-sync ty check .
```

## Attribution
Independent research by Jordan D. Endres (ORCID `0009-0007-1081-324X`, MIT / CC0-1.0); not affiliated with Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
