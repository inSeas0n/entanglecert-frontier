# EntangleCert

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="EntangleCert v1.0.0 verification summary" src="assets/hero-light.svg" width="900">
  </picture>
</p>

<p align="center">
  <img alt="Lean 4.37.0 Pure-Init" src="https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8">
  <img alt="Palomar 5/5 Kernels" src="https://img.shields.io/badge/Palomar-5%2F5%20Kernels-00A859">
  <img alt="Z3 37/37" src="https://img.shields.io/badge/Z3-37%2F37%20SMT-7C3AED">
  <a href="https://doi.org/10.5281/zenodo.25338157"><img alt="DOI 10.5281/zenodo.25338157" src="https://zenodo.org/badge/DOI/10.5281/zenodo.25338157.svg"></a>
  <img alt="License MIT + CC0 + CC-BY" src="https://img.shields.io/badge/License-MIT%20%2B%20CC0%20%2B%20CC--BY-475569">
  <a href="llms.txt"><img alt="Agents llms.txt" src="https://img.shields.io/badge/Agents-llms.txt-D97706"></a>
</p>

<!-- fleet:constellation:start -->
> **Constellation Track:** Formal Verification (`formal / math-crypto-numeric`) · Independent research by [Jordan D. Endres](https://jordanendres.com) (ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)) · Machine-readable router: [`llms.txt`](llms.txt) · Agent invariants: [`AGENTS.md`](AGENTS.md).
<!-- fleet:constellation:end -->

## Overview

**EntangleCert v1.0.0** is a proof-carrying quantum entanglement verifier combining a **Pure-`Init` Lean 4.37.0** theorem tower (zero Mathlib, zero `Classical.choice`), an independent **Z3** symbolic suite, and a **zero-float exact-`Q` / `Q[i]`** Python runtime (`LDL^T`, partial transpose, and Clarabel/SciPy untrusted discovery with bounded-denominator rationalization).

Every floating-point SDP candidate is treated as untrusted advice and must pass exact arbitrary-precision `Fraction` certification before admission. Clarabel `AlmostSolved` / `ALMOST_OPTIMAL` / `NEARLY_FEASIBLE` statuses, non-Hermitian inputs, and `-1e-10` float64 boundary mirages are rejected fail-closed.

## Five Verified Pillars

| Pillar | Scope & Core Theorem | Lean Module | Python Certifier |
| :--- | :--- | :--- | :--- |
| **EN1 (PPT² Toroidal)** | Squared mixing criterion `(AD)_{ij}^2 >= 4 κ^2 A_{ii} A_{jj} D_{ii} D_{jj}` for DOC composition; `d = 4` rank-1 vs universal separation | [`ToroidalPPT2.lean`](lean/EntangleCert/ToroidalPPT2.lean) | [`toroidal_ppt2.py`](src/entanglecert/toroidal_ppt2.py) |
| **EN2 (NPT Bound Ent.)** | Werner trace/PSD/NPT iff `p(ω) > 0`, Theorem 2 witnesses (`d = 3, 4, 8, 16, 128`), `d = 2` impossibility, 2-qubit PPT Bell cap `F <= 1/2` | [`NPTBoundEnt.lean`](lean/EntangleCert/NPTBoundEnt.lean) | [`npt_bound_ent.py`](src/entanglecert/npt_bound_ent.py) |
| **EN3 (Cost & Monogamy)** | PPT entanglement-cost SDP trace monotonicity and zero-trace plateau collapse; 3-qubit block-SOS cap `F <= 3/4` and Remark 1 `F = 5/8` witness | [`ExtendCost.lean`](lean/EntangleCert/ExtendCost.lean) | [`extend_cost.py`](src/entanglecert/extend_cost.py) |
| **EN4 (Sync NPA)** | Pure-`Q` level-1 NPA CHSH Tsirelson SOS (`B^2 <= 8`), PR-box refutation, tracial symmetry, and Theorem 1 threshold-mixing equivalence | [`SyncNPA.lean`](lean/EntangleCert/SyncNPA.lean) | [`sync_npa.py`](src/entanglecert/sync_npa.py) |
| **EN5 (GKSL & Non-Markov)** | Normalized witness bounds (`D_T` and positive-POVM RHP), realified Hermitian `LDL^T`, single-qubit Kossakowski SOS, and `verifyEntanglePipeline` | [`NonMarkovGKSL.lean`](lean/EntangleCert/NonMarkovGKSL.lean) | [`nonmarkov_gksl.py`](src/entanglecert/nonmarkov_gksl.py) |

## Measured Verification Receipts (`0 B` GPU)

| Check / Suite | Measured Result | Artifact / Entrypoint |
| :--- | :--- | :--- |
| **Lean 4.37.0 Pure-`Init` Tower** | **87 / 87** audited theorems (`187` positive), `0` `Classical.choice`, `0` `sorryAx`, `0` warnings | [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Day-0 Palomar 5-Kernel Pack** | **5 / 5** kernels passed (`25` pinned theorems: `lean-kernel-challenge`, `leanchecker`, `nanoda`, `con-leche`, `con-ron`) | [`Challenge.lean`](lean/Challenge.lean) |
| **Negative Kernel Controls** | **10 / 10** falsified claims rejected by kernel elaboration (`2/pillar`, `rc = 1`) | [`neg_01.lean`](lean/neg/neg_01.lean) |
| **Independent Z3 SMT Suite** | **37 / 37** `QF_LRA`/`QF_NIA`/`QF_NRA` checks passed in `0.20 s` (`0` `unknown`) | [`verify_entangle_z3.py`](proofs/symbolic/verify_entangle_z3.py) |
| **3-Way Golden Vector Parity** | **44 / 44** (`100%`) bit-exact Lean ↔ exact-`Q` Python ↔ live operational oracle (`SHA-256` verified) | [`golden_vectors.json`](artifacts/golden_vectors.json) |
| **Clarabel → Exact-`Q` Timing** | Discovery `0.4135 ms` vs exact-`Q` verify `0.2335 ms`, delta `0.1800 ms` (`95%` CI `[0.0712, 0.3837] ms`, `n_boot = 5,000`) | [`phase1_report.json`](artifacts/phase1_report.json) |
| **Non-Heating GKSL Sweep** | `96 / 200` (`48%`) noisy boundary fits rejected unphysical; **96 / 96 (`100%`)** repaired and exact-`Q` certified | [`run_all_suites.py`](bench/run_all_suites.py) |
| **Suite D Float64 Boundary Audit** | **2 / 2** `-1e-10` PSD/PPT boundary cliffs caught (`mirage.py` `eig_tol = 1e-9` false passes vs `0` exact-`Q` false passes) | [`local_anchor_audit.py`](src/entanglecert/local_anchor_audit.py) |
| **Adversarial Red-Team Gate** | **12 / 12** attacks (`BUG1a`–`BUG5b`, float `-1e-10`/`NaN`/`ALMOST_OPTIMAL`, tampered SHA-256) blocked (`0 FN / 0 FP`) | [`test_adversarial.py`](tests/test_adversarial.py) |

## Quickstart & Drop-In Shim

```bash
uv sync --extra dev
(cd lean && lake build EntangleCert VerifyAxioms EmitGoldenVectors Challenge)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
uv run --no-sync python proofs/symbolic/verify_entangle_z3.py
uv run --no-sync python bench/run_all_suites.py
uv run --no-sync pytest -v
```

Use the drop-in `shim.py` guard to wrap NumPy/QuTiP arrays or Clarabel solutions with fail-closed exact-`Q` `LDL^T` certification:

```python
from fractions import Fraction
import numpy as np
from entanglecert.shim import certify_choi_or_density

receipt = certify_choi_or_density(
    np.eye(4) / 4, d_a=2, d_b=2, expected_trace=Fraction(1), require_ppt=True
)
assert receipt.valid and receipt.outputs["trace"] == "1"
```

## License, Citation & Disclosures

Code is licensed under **MIT** ([`LICENSE`](LICENSE)); Lean formalizations, golden vectors, and certificates under **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)); and the standalone technical report and figures ([`main.tex`](paper/main.tex)) under **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0)). Archived on Zenodo under v1.0.0 DOI [`10.5281/zenodo.25338157`](https://doi.org/10.5281/zenodo.25338157) (concept DOI [`10.5281/zenodo.25338155`](https://doi.org/10.5281/zenodo.25338155)); machine-readable metadata in [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), and [`codemeta.json`](codemeta.json).

AI assistance was provided by **Gemini 4 Neon xHigh** alongside human review and machine verification across Lean 4.37.0, 5 independent Palomar kernels, Z3, and exact-`Q` Python suites.

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
