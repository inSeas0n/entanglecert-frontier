import EntangleCert.RatQ
import EntangleCert.ToroidalPPT2
import EntangleCert.NPTBoundEnt
import EntangleCert.ExtendCost
import EntangleCert.SyncNPA
import EntangleCert.NonMarkovGKSL
import EntangleCert.GoldenVectors

/-!
# EntangleCert v1.0.0 — Proof-Carrying Quantum Entanglement Kernel (Pure-Init Lean 4.37.0)

Root library module aggregating all 7 verified submodules:
- `EntangleCert.RatQ` — Exact reduced rationals, realified Hermitian quadratic equivalence, exact `LDL^T` PSD/PD soundness
- `EntangleCert.ToroidalPPT2` — EN1a/EN1b Toroidal PPT² mixing criterion & DOC Choi/PPT block positivity
- `EntangleCert.NPTBoundEnt` — EN2a/EN2b Werner NPT bound entanglement in every `d ≥ 3` & 2-qubit PPT Bell ceiling `F ≤ 1/2`
- `EntangleCert.ExtendCost` — EN3a/EN3b PPT entanglement-cost plateau collapse & 3-qubit block-SOS monogamy `F ≤ 3/4`
- `EntangleCert.SyncNPA` — EN4a/EN4b Pure-`Q` CHSH Tsirelson SOS `B² ≤ 8` & Theorem 1 threshold-mixing equivalence
- `EntangleCert.NonMarkovGKSL` — EN5a/EN5b Non-Markovianity witness lower bounds, qubit GKSL Kossakowski SOS, & compositional 5-pillar pipeline
- `EntangleCert.GoldenVectors` — 44 canonical golden vectors, inhabitation witnesses, and FIPS 180-4 SHA-256 emitter

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/
