import EntangleCert

/-!
# EntangleCert v1.0.0 — Day-0 Palomar Multi-Kernel Challenge (`Challenge.lean`)

Locks the exact Pure-`Init` Lean `4.37.0` theorem statements, transparent `rfl`
definition unfoldings, and axiom footprint (`⊆ {propext, Quot.sound}`, zero
`Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`Lean.trustCompiler`) across all 5 pillars (`EN1`–`EN5`) and compositional
pipeline inhabitation (`44` golden vectors).
-/

open EntangleCert
open EntangleCert.RatQ

/-! ### Transparent Definition Locks (`rfl`) -/

example (ad_ij p_i p_j kappa : RatQ) :
    ToroidalPPT2.toroidalResidual ad_ij p_i p_j kappa =
    sub ad_ij (mul (mul two kappa) (mul p_i p_j)) := rfl

example (d : Nat) (alpha beta : RatQ) :
    NPTBoundEnt.wernerSwapParam d alpha beta =
    neg (add (mul alpha (ofNat d)) (mul beta (ofNat (d * d)))) := rfl

example (p0 p3 c : RatQ) :
    NPTBoundEnt.twoQubitBellFidelity p0 p3 c =
    mul half (add (add p0 p3) (mul two c)) := rfl

example (e00 e01 e10 e11 : RatQ) :
    SyncNPA.chshVal e00 e01 e10 e11 =
    sub (add (add e00 e01) e10) e11 := rfl

example (c : NonMarkovGKSL.NonMarkovGKSLCert) :
    NonMarkovGKSL.verifyNonMarkovGKSL c =
    (leB zero c.g1 && leB zero c.gp && leB zero c.gphi && leB c.lamMin c.lamMax) := rfl

example (p : NonMarkovGKSL.EntanglePipelineCert) :
    NonMarkovGKSL.verifyEntanglePipeline p =
    (ToroidalPPT2.verifyToroidalPPT2 p.ad_ij p.a_ii p.a_jj p.d_ii p.d_jj p.p_i p.p_j p.b_ij p.kappa &&
     NPTBoundEnt.verifyNPTBoundEnt p.wernerDim p.wernerAlpha p.wernerBeta p.q2p0 p.q2p1 p.q2p2 p.q2p3 p.q2c &&
     ExtendCost.verifyExtendCost p.en3 &&
     SyncNPA.verifySyncNPA p.en4 &&
     NonMarkovGKSL.verifyNonMarkovGKSL p.en5) := rfl

/-! ### 1. Exact `RatQ` Realified Hermitian & `LDL^T` Kernel -/

example {n : Nat} (Kre Kim : Fin n → Fin n → RatQ) (x y : Fin n → RatQ) :
    eqv
      (sumFin fun i => sumFin fun j => hermTermRe (Kre i j) (Kim i j) (x i) (y i) (x j) (y j))
      (sumFin fun i => sumFin fun j => realifiedBlockTerm (Kre i j) (Kim i j) (x i) (y i) (x j) (y j)) :=
  RatQ.realify_quadform_eq Kre Kim x y

/--
info: 'EntangleCert.RatQ.realify_quadform_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.RatQ.realify_quadform_eq

example {n : Nat} (M L : Fin n → Fin n → RatQ) (d : Fin n → RatQ)
    (hfact : IsLDLT M L d) (hd : ∀ k, le zero (d k)) (v : Fin n → RatQ) :
    le zero (quadFin M v) :=
  RatQ.ldlt_psd M L d hfact hd v

/--
info: 'EntangleCert.RatQ.ldlt_psd' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.RatQ.ldlt_psd

example {n : Nat} (M L : Fin n → Fin n → RatQ) (d : Fin n → RatQ)
    (hfact : IsLDLT M L d) (hd : ∀ k, lt zero (d k))
    (v : Fin n → RatQ) (hne : ∃ k, ¬ eqv (ltMulVec L v k) zero) :
    lt zero (quadFin M v) :=
  RatQ.ldlt_strict_pd M L d hfact hd v hne

/--
info: 'EntangleCert.RatQ.ldlt_strict_pd' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.RatQ.ldlt_strict_pd

/-! ### 2. Pillar EN1: Toroidal PPT² DOC Mixing & Remark 1 Separation -/

example {ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa : RatQ}
    (had : le zero ad_ij) (hpi0 : le zero p_i) (hpj0 : le zero p_j) (hk0 : le zero kappa)
    (hpi : eqv (sq p_i) (mul a_ii d_ii)) (hpj : eqv (sq p_j) (mul a_jj d_jj))
    (hsq : le (ToroidalPPT2.toroidalSqRhs a_ii a_jj d_ii d_jj kappa) (sq ad_ij)) :
    le zero (ToroidalPPT2.toroidalResidual ad_ij p_i p_j kappa) :=
  ToroidalPPT2.toroidal_mixing_residual_nonneg had hpi0 hpj0 hk0 hpi hpj hsq

/--
info: 'EntangleCert.ToroidalPPT2.toroidal_mixing_residual_nonneg' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ToroidalPPT2.toroidal_mixing_residual_nonneg

example :
    eqv (ToroidalPPT2.remark1AD ⟨0, by decide⟩ ⟨1, by decide⟩) (mkQ 12 25) ∧
    lt (sq (mkQ 12 25)) (ToroidalPPT2.toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) ∧
    le (ToroidalPPT2.toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) one) (sq (mkQ 12 25)) :=
  ToroidalPPT2.toroidal_d4_universal_vs_rank1_sep

/--
info: 'EntangleCert.ToroidalPPT2.toroidal_d4_universal_vs_rank1_sep' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ToroidalPPT2.toroidal_d4_universal_vs_rank1_sep

example (a_ii a_jj b_ij : RatQ) :
    (∀ x y : RatQ, le zero (ToroidalPPT2.docChoiQuad2x2 a_ii a_jj b_ij x y)) ↔
    (le zero a_ii ∧ le zero a_jj ∧ le (sq b_ij) (mul a_ii a_jj)) :=
  ToroidalPPT2.doc_choi_block_psd_iff a_ii a_jj b_ij

/--
info: 'EntangleCert.ToroidalPPT2.doc_choi_block_psd_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ToroidalPPT2.doc_choi_block_psd_iff

example {ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa : RatQ}
    (h : ToroidalPPT2.verifyToroidalPPT2 ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa = true) :
    le zero (ToroidalPPT2.toroidalResidual ad_ij p_i p_j kappa) ∧
    (∀ x y : RatQ, le zero (ToroidalPPT2.docChoiQuad2x2 a_ii a_jj b_ij x y)) :=
  ToroidalPPT2.verifyToroidalPPT2_sound h

/--
info: 'EntangleCert.ToroidalPPT2.verifyToroidalPPT2_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ToroidalPPT2.verifyToroidalPPT2_sound

/-! ### 3. Pillar EN2: NPT Bound Entanglement (`d ≥ 3`) & 2-Qubit PPT Bell Ceiling -/

example {d : Nat} (hd : 0 < d) (alpha beta : RatQ) :
    lt (NPTBoundEnt.wernerPtPhiEig d alpha beta) zero ↔
    lt zero (NPTBoundEnt.wernerSwapParam d alpha beta) :=
  NPTBoundEnt.werner_npt_iff_swap_pos hd alpha beta

/--
info: 'EntangleCert.NPTBoundEnt.werner_npt_iff_swap_pos' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NPTBoundEnt.werner_npt_iff_swap_pos

example :
    NPTBoundEnt.verifyWernerNPT 3 (mkQ 1579 12582) (mkQ (-543) 12582) = true ∧
    eqv (NPTBoundEnt.wernerSwapParam 3 (mkQ 1579 12582) (mkQ (-543) 12582)) (mkQ 25 2097) :=
  NPTBoundEnt.werner_d3_witness_npt

/--
info: 'EntangleCert.NPTBoundEnt.werner_d3_witness_npt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NPTBoundEnt.werner_d3_witness_npt

example :
    NPTBoundEnt.verifyWernerNPT 8 (mkQ 47 2960) (mkQ (-6) 2960) = true ∧
    eqv (NPTBoundEnt.wernerSwapParam 8 (mkQ 47 2960) (mkQ (-6) 2960)) (mkQ 1 370) :=
  NPTBoundEnt.werner_d8_witness_npt

/--
info: 'EntangleCert.NPTBoundEnt.werner_d8_witness_npt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NPTBoundEnt.werner_d8_witness_npt

example (d : Nat) (hd : 128 ≤ d) :
    let h3 : 3 ≤ d := Nat.le_trans (by decide) hd
    let denom := ((d : Int) - 1) * ((d : Int) * (d : Int)) - (d : Int)
    let hden := NPTBoundEnt.werner_param_denom_pos h3
    let alpha : RatQ := ⟨(d : Int) - 1, denom, hden⟩
    let beta : RatQ := ⟨-1, denom, hden⟩
    eqv (NPTBoundEnt.wernerTrace d alpha beta) one ∧
    le zero (add alpha beta) ∧
    le zero (sub alpha beta) ∧
    lt (NPTBoundEnt.wernerPtPhiEig d alpha beta) zero ∧
    lt zero (NPTBoundEnt.wernerSwapParam d alpha beta) :=
  NPTBoundEnt.werner_ge128_witness_npt d hd

/--
info: 'EntangleCert.NPTBoundEnt.werner_ge128_witness_npt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NPTBoundEnt.werner_ge128_witness_npt

example {p0 p1 p2 p3 c : RatQ}
    (hp1 : le zero p1) (hp2 : le zero p2)
    (hsum : eqv (add (add p0 p1) (add p2 p3)) one)
    (hppt : le (sq c) (mul p1 p2)) :
    le (NPTBoundEnt.twoQubitBellFidelity p0 p3 c) half :=
  NPTBoundEnt.two_qubit_ppt_bell_fidelity_le_half hp1 hp2 hsum hppt

/--
info: 'EntangleCert.NPTBoundEnt.two_qubit_ppt_bell_fidelity_le_half' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NPTBoundEnt.two_qubit_ppt_bell_fidelity_le_half

/-! ### 4. Pillar EN3: PPT Cost Plateau Collapse & 2-Extendibility Monogamy -/

example {n : Nat} (M_k M_next Δ : Fin n → Fin n → RatQ)
    (hstep : ∀ i j, eqv (M_k i j) (add (M_next i j) (Δ i j)))
    (hpsd : ExtendCost.IsPSD Δ) :
    le (traceFin M_next) (traceFin M_k) ∧
    eqv (sub (traceFin M_k) (traceFin M_next)) (traceFin Δ) :=
  ExtendCost.ppt_cost_trace_monotone M_k M_next Δ hstep hpsd

/--
info: 'EntangleCert.ExtendCost.ppt_cost_trace_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ExtendCost.ppt_cost_trace_monotone

example {n : Nat} (M_k M_next Δ : Fin n → Fin n → RatQ)
    (hstep : ∀ i j, eqv (M_k i j) (add (M_next i j) (Δ i j)))
    (hsym : ExtendCost.IsSymm Δ) (hpsd : ExtendCost.IsPSD Δ)
    (htr_eq : eqv (traceFin M_k) (traceFin M_next)) :
    ∀ i j : Fin n, eqv (M_k i j) (M_next i j) :=
  ExtendCost.ppt_cost_chain_plateau_collapse M_k M_next Δ hstep hsym hpsd htr_eq

/--
info: 'EntangleCert.ExtendCost.ppt_cost_chain_plateau_collapse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ExtendCost.ppt_cost_chain_plateau_collapse

example {m : Nat} (d : Fin m → RatQ) (u : Fin m → Fin 8 → RatQ)
    (hd : ∀ r, le zero (d r))
    (htr : eqv (sumFin fun r => mul (d r) (ExtendCost.normSq8 (u r))) one)
    (hsym : eqv (sumFin fun r => mul (d r) (ExtendCost.phiABQuad (u r)))
                (sumFin fun r => mul (d r) (ExtendCost.phiAEQuad (u r)))) :
    le (sumFin fun r => mul (d r) (ExtendCost.phiABQuad (u r))) (mkQ 3 4) :=
  ExtendCost.monogamy_2ext_bell_fidelity_le_three_quarters d u hd htr hsym

/--
info: 'EntangleCert.ExtendCost.monogamy_2ext_bell_fidelity_le_three_quarters' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.ExtendCost.monogamy_2ext_bell_fidelity_le_three_quarters

/-! ### 5. Pillar EN4: Synchronous NPA Tsirelson SOS & Threshold Mixing -/

example (a b e00 e01 e10 e11 : RatQ)
    (hpsd : ∀ v : Fin 4 → RatQ, le zero (quadFin (SyncNPA.chshGram a b e00 e01 e10 e11) v)) :
    le (sq (SyncNPA.chshVal e00 e01 e10 e11)) (ofInt 8) :=
  SyncNPA.chsh_tsirelson_sq_le_eight a b e00 e01 e10 e11 hpsd

/--
info: 'EntangleCert.SyncNPA.chsh_tsirelson_sq_le_eight' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.SyncNPA.chsh_tsirelson_sq_le_eight

example (a b : RatQ) :
    ¬ (∀ v : Fin 4 → RatQ, le zero (quadFin (SyncNPA.chshGram a b one one one (neg one)) v)) :=
  SyncNPA.pr_box_not_psd a b

/--
info: 'EntangleCert.SyncNPA.pr_box_not_psd' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.SyncNPA.pr_box_not_psd

example {omega theta : RatQ} (hw0 : le zero omega) (hw1 : le omega one) :
    le zero (SyncNPA.thresholdMix omega theta) ∧
    le (SyncNPA.thresholdMix omega theta) one ∧
    (lt theta omega ↔ lt half (SyncNPA.thresholdMix omega theta)) :=
  SyncNPA.threshold_mix_equivalence hw0 hw1

/--
info: 'EntangleCert.SyncNPA.threshold_mix_equivalence' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.SyncNPA.threshold_mix_equivalence

/-! ### 6. Pillar EN5: Non-Markovianity Witnesses, GKSL Kossakowski SOS & Compositional Pipeline -/

example {n : Nat} (cm cn w : Fin n → RatQ) (lamMin lamMax : RatQ)
    (htr : eqv (sumFin fun i => sub (cm i) (cn i)) zero)
    (hlo : ∀ i, le lamMin (w i)) (hhi : ∀ i, le (w i) lamMax)
    (hmarkov : le zero (sumFin fun i => mul (cm i) (w i))) :
    le (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))
       (mul (NonMarkovGKSL.wSpan lamMin lamMax) (sumFin fun i => abs (sub (cm i) (cn i)))) :=
  NonMarkovGKSL.trace_preserving_witness_lb cm cn w lamMin lamMax htr hlo hhi hmarkov

/--
info: 'EntangleCert.NonMarkovGKSL.trace_preserving_witness_lb' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NonMarkovGKSL.trace_preserving_witness_lb

example {n : Nat} (c w : Fin n → RatQ)
    (hw0 : ∀ i, le zero (w i)) (hw1 : ∀ i, le (w i) one) :
    le (mul (ofInt (-2)) (sumFin fun i => mul (c i) (w i)))
       (sub (sumFin fun i => abs (c i)) (sumFin c)) :=
  NonMarkovGKSL.positive_povm_rhp_lb c w hw0 hw1

/--
info: 'EntangleCert.NonMarkovGKSL.positive_povm_rhp_lb' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NonMarkovGKSL.positive_povm_rhp_lb

example {g1 gp gphi : RatQ}
    (hg1 : le zero g1) (hgp : le zero gp) (hgphi : le zero gphi)
    (x1 y1 x2 y2 x3 y3 : RatQ) :
    le zero (NonMarkovGKSL.qubitKossakowskiQuad g1 gp gphi x1 y1 x2 y2 x3 y3) :=
  NonMarkovGKSL.qubit_kossakowski_psd_of_rates_nonneg hg1 hgp hgphi x1 y1 x2 y2 x3 y3

/--
info: 'EntangleCert.NonMarkovGKSL.qubit_kossakowski_psd_of_rates_nonneg' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NonMarkovGKSL.qubit_kossakowski_psd_of_rates_nonneg

example (p : NonMarkovGKSL.EntanglePipelineCert)
    (hok : NonMarkovGKSL.verifyEntanglePipeline p = true) :
    (le zero (ToroidalPPT2.toroidalResidual p.ad_ij p.p_i p.p_j p.kappa) ∧
     (∀ x y : RatQ, le zero (ToroidalPPT2.docChoiQuad2x2 p.a_ii p.a_jj p.b_ij x y))) ∧
    ((3 ≤ p.wernerDim ∧ lt zero (NPTBoundEnt.wernerSwapParam p.wernerDim p.wernerAlpha p.wernerBeta)) ∧
     le (NPTBoundEnt.twoQubitBellFidelity p.q2p0 p.q2p3 p.q2c) half) ∧
    (le p.en3.trNext p.en3.trCur ∧ le p.en3.bellFidelity (mkQ 3 4)) ∧
    (le (sq (SyncNPA.chshVal p.en4.e00 p.en4.e01 p.en4.e10 p.en4.e11)) (ofInt 8) ∧
     (lt p.en4.theta p.en4.omega ↔ lt half (SyncNPA.thresholdMix p.en4.omega p.en4.theta))) ∧
    ((∀ x1 y1 x2 y2 x3 y3, le zero (NonMarkovGKSL.qubitKossakowskiQuad p.en5.g1 p.en5.gp p.en5.gphi x1 y1 x2 y2 x3 y3)) ∧
     le zero (NonMarkovGKSL.wSpan p.en5.lamMin p.en5.lamMax)) :=
  NonMarkovGKSL.verifyEntanglePipeline_sound p hok

/--
info: 'EntangleCert.NonMarkovGKSL.verifyEntanglePipeline_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.NonMarkovGKSL.verifyEntanglePipeline_sound

example : NonMarkovGKSL.verifyEntanglePipeline GoldenVectors.canonicalPipelineCert = true :=
  GoldenVectors.golden_pipeline_inhabited

/--
info: 'EntangleCert.GoldenVectors.golden_pipeline_inhabited' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.GoldenVectors.golden_pipeline_inhabited

example :
    GoldenVectors.goldenVectors.all (fun v => v.leanVerdict == v.expectedValid) = true :=
  GoldenVectors.golden_vectors_all_match_expected

/--
info: 'EntangleCert.GoldenVectors.golden_vectors_all_match_expected' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.GoldenVectors.golden_vectors_all_match_expected

example :
    (GoldenVectors.goldenVectors.filter (fun v => v.kind == .bugWitness)).length = 10 ∧
    (GoldenVectors.goldenVectors.filter (fun v => v.kind == .bugWitness)).all (fun v => !v.leanVerdict) = true :=
  GoldenVectors.golden_all_bug_witnesses_rejected

/--
info: 'EntangleCert.GoldenVectors.golden_all_bug_witnesses_rejected' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EntangleCert.GoldenVectors.golden_all_bug_witnesses_rejected
