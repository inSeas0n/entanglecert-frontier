import EntangleCert

/-!
# EntangleCert v1.0.0 — Exhaustive Axiom Audit (`VerifyAxioms.lean`)

Prints kernel axioms for every public headline theorem across all 7 modules (75+ theorems).
Every theorem MUST depend on at most `{propext, Quot.sound}` — zero `Classical.choice`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
-/

-- RatQ foundation & exact LDL^T / realified Hermitian core (12)
#print axioms EntangleCert.RatQ.reduce_equiv
#print axioms EntangleCert.RatQ.sq_nonneg
#print axioms EntangleCert.RatQ.sq_pos_of_ne_zero
#print axioms EntangleCert.RatQ.sq_eq_zero_iff
#print axioms EntangleCert.RatQ.le_of_sq_le_sq
#print axioms EntangleCert.RatQ.two_mul_le_add_sq
#print axioms EntangleCert.RatQ.sumFin_nonneg
#print axioms EntangleCert.RatQ.sumFin_eq_zero_of_nonneg
#print axioms EntangleCert.RatQ.realify_term_eq
#print axioms EntangleCert.RatQ.realify_quadform_eq
#print axioms EntangleCert.RatQ.ldlt_quadform_eq
#print axioms EntangleCert.RatQ.ldlt_psd
#print axioms EntangleCert.RatQ.ldlt_strict_pd

-- Pillar EN1: Toroidal PPT^2 & DOC Choi/PPT (14)
#print axioms EntangleCert.ToroidalPPT2.toroidal_sq_term_eqv
#print axioms EntangleCert.ToroidalPPT2.toroidal_mixing_residual_nonneg
#print axioms EntangleCert.ToroidalPPT2.toroidal_mixing_sq_iff
#print axioms EntangleCert.ToroidalPPT2.toroidal_mixing_monotone_kappa
#print axioms EntangleCert.ToroidalPPT2.toroidal_remark1_ad01_eq
#print axioms EntangleCert.ToroidalPPT2.toroidal_d4_universal_fails
#print axioms EntangleCert.ToroidalPPT2.toroidal_d4_rank1_passes
#print axioms EntangleCert.ToroidalPPT2.toroidal_d4_universal_vs_rank1_sep
#print axioms EntangleCert.ToroidalPPT2.doc_choi_block_sos_identity
#print axioms EntangleCert.ToroidalPPT2.doc_choi_block_psd_iff
#print axioms EntangleCert.ToroidalPPT2.doc_remark1_choi_ppt_valid
#print axioms EntangleCert.ToroidalPPT2.verifyToroidalPPT2_sound
#print axioms EntangleCert.ToroidalPPT2.bug1a_universal_m2_refuted
#print axioms EntangleCert.ToroidalPPT2.bug1b_overcoherent_choi_refuted

-- Pillar EN2: NPT Bound Entanglement & 2-Qubit PPT Bell Fidelity (13)
#print axioms EntangleCert.NPTBoundEnt.werner_trace_unit_iff
#print axioms EntangleCert.NPTBoundEnt.werner_psd_implies_alpha_nonneg
#print axioms EntangleCert.NPTBoundEnt.werner_swap_param_eq_neg_d_mul_pt
#print axioms EntangleCert.NPTBoundEnt.werner_npt_iff_swap_pos
#print axioms EntangleCert.NPTBoundEnt.werner_d3_witness_npt
#print axioms EntangleCert.NPTBoundEnt.werner_d8_witness_npt
#print axioms EntangleCert.NPTBoundEnt.werner_param_denom_pos
#print axioms EntangleCert.NPTBoundEnt.werner_ge128_witness_npt
#print axioms EntangleCert.NPTBoundEnt.werner_d2_threshold_zero
#print axioms EntangleCert.NPTBoundEnt.two_qubit_ppt_bell_fidelity_le_half
#print axioms EntangleCert.NPTBoundEnt.verifyNPTBoundEnt_sound
#print axioms EntangleCert.NPTBoundEnt.bug2a_separable_werner_refuted
#print axioms EntangleCert.NPTBoundEnt.bug2b_isotropic_breaches_half

-- Pillar EN3: PPT Entanglement-Cost Termination & 2-Extendibility Monogamy (14)
#print axioms EntangleCert.ExtendCost.quadFin_eVec
#print axioms EntangleCert.ExtendCost.psd_diag_nonneg
#print axioms EntangleCert.ExtendCost.quadFin_lincomb_eVec
#print axioms EntangleCert.ExtendCost.psd_zero_trace_implies_zero_matrix
#print axioms EntangleCert.ExtendCost.ppt_cost_trace_monotone
#print axioms EntangleCert.ExtendCost.ppt_cost_chain_plateau_collapse
#print axioms EntangleCert.ExtendCost.bug3a_nonzero_trace_refutes_plateau
#print axioms EntangleCert.ExtendCost.block3_sos_rat
#print axioms EntangleCert.ExtendCost.monogamy_3qubit_sos_identity
#print axioms EntangleCert.ExtendCost.monogamy_3qubit_operator_bound
#print axioms EntangleCert.ExtendCost.monogamy_2ext_bell_fidelity_le_three_quarters
#print axioms EntangleCert.ExtendCost.monogamy_three_quarters_tight
#print axioms EntangleCert.ExtendCost.remark1_isotropic_2ext_entangled_witness
#print axioms EntangleCert.ExtendCost.bug3b_bell_state_violates_2ext_monogamy
#print axioms EntangleCert.ExtendCost.verifyExtendCost_sound

-- Pillar EN4: Synchronous NPA Nonlocality & Threshold-Mixing Reduction (15)
#print axioms EntangleCert.SyncNPA.chshGram_symmetric
#print axioms EntangleCert.SyncNPA.quadFin_chshU0
#print axioms EntangleCert.SyncNPA.quadFin_chshU1
#print axioms EntangleCert.SyncNPA.chsh_npa_sos_identity
#print axioms EntangleCert.SyncNPA.chsh_tsirelson_sq_le_eight
#print axioms EntangleCert.SyncNPA.pr_box_not_psd
#print axioms EntangleCert.SyncNPA.bug4a_pr_box_sos_value_neg
#print axioms EntangleCert.SyncNPA.chsh_rational_quantum_ldlt_psd
#print axioms EntangleCert.SyncNPA.threshold_mix_high_range
#print axioms EntangleCert.SyncNPA.threshold_mix_high_iff
#print axioms EntangleCert.SyncNPA.threshold_mix_low_range
#print axioms EntangleCert.SyncNPA.threshold_mix_low_iff
#print axioms EntangleCert.SyncNPA.threshold_mix_equivalence
#print axioms EntangleCert.SyncNPA.bug4b_wrong_branch_exceeds_one
#print axioms EntangleCert.SyncNPA.verifySyncNPA_sound

-- Pillar EN5: Non-Markovianity Witness Bounds, GKSL Kossakowski & Compositional Pipeline (12)
#print axioms EntangleCert.NonMarkovGKSL.witness_shifted_in_span
#print axioms EntangleCert.NonMarkovGKSL.mode_holder_bound
#print axioms EntangleCert.NonMarkovGKSL.trace_preserving_witness_lb
#print axioms EntangleCert.NonMarkovGKSL.positive_povm_rhp_lb
#print axioms EntangleCert.NonMarkovGKSL.bug5a_unnormalized_witness_inflates
#print axioms EntangleCert.NonMarkovGKSL.realified_hermitian_ldlt_psd
#print axioms EntangleCert.NonMarkovGKSL.qubit_kossakowski_sos_identity
#print axioms EntangleCert.NonMarkovGKSL.qubit_kossakowski_psd_of_rates_nonneg
#print axioms EntangleCert.NonMarkovGKSL.qubit_kossakowski_nonheating_boundary
#print axioms EntangleCert.NonMarkovGKSL.bug5b_negative_gp_refuted
#print axioms EntangleCert.NonMarkovGKSL.verifyNonMarkovGKSL_sound
#print axioms EntangleCert.NonMarkovGKSL.verifyEntanglePipeline_sound

-- Golden Vectors & Inhabitation Witnesses (5)
#print axioms EntangleCert.GoldenVectors.golden_vectors_count_eq
#print axioms EntangleCert.GoldenVectors.golden_vectors_count_ge_40
#print axioms EntangleCert.GoldenVectors.golden_vectors_all_match_expected
#print axioms EntangleCert.GoldenVectors.golden_pipeline_inhabited
#print axioms EntangleCert.GoldenVectors.golden_all_bug_witnesses_rejected
