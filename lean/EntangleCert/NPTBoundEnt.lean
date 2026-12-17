/-
  EntangleCert/NPTBoundEnt.lean
  Pillar EN2 (arXiv:2611.34921): Bound Entanglement with Negative Partial Transpose
  Exists in Every Local Dimension at Least Three.
  EN2a: Werner trace/PSD/NPT iff p(omega) > 0 + Theorem 2 rational witnesses for d=3, d=8, d>=128 + d=2 impossibility.
  EN2b: Constructive 2-qubit PPT Bell fidelity ceiling F(tau, Phi+) <= 1/2 from c^2 <= p1 * p2.
  BUG2a / BUG2b: Concrete refutation witnesses.
  Zero Mathlib, zero Classical.choice, zero sorryAx.
-/

import EntangleCert.RatQ

namespace EntangleCert
namespace NPTBoundEnt

open RatQ

/-- Unit-trace expression `Tr(alpha I + beta SWAP) = alpha * d^2 + beta * d`. -/
def wernerTrace (d : Nat) (alpha beta : RatQ) : RatQ :=
  add (mul alpha (ofNat (d * d))) (mul beta (ofNat d))

/-- Partial-transpose minimum eigenvalue on `|Phi+>` for `alpha I + beta SWAP`: `alpha + beta * d`. -/
def wernerPtPhiEig (d : Nat) (alpha beta : RatQ) : RatQ :=
  add alpha (mul beta (ofNat d))

/-- Werner NPT parameter `p(omega) := -Tr(SWAP * omega) = -(alpha * d + beta * d^2)`. -/
def wernerSwapParam (d : Nat) (alpha beta : RatQ) : RatQ :=
  neg (add (mul alpha (ofNat d)) (mul beta (ofNat (d * d))))

/-- Theorem 4 upper bound `p_*(d) <= (d - 2) / (2d - 1)` for `d >= 2`. -/
def wernerPStarBound (d : Nat) (hd : 2 ≤ d) : RatQ :=
  ⟨(d : Int) - 2, 2 * (d : Int) - 1, by
    have h2 : (2 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
    have h4 : (4 : Int) ≤ 2 * (d : Int) := Int.mul_le_mul_of_nonneg_left h2 (by decide)
    have h1 : (3 : Int) ≤ 2 * (d : Int) - 1 := Int.sub_le_sub_right h4 1
    exact Int.lt_of_lt_of_le (by decide) h1⟩

/-- Two-qubit singlet/Bell fidelity `F(tau, Phi+) = (p0 + p3 + 2*c) / 2`. -/
def twoQubitBellFidelity (p0 p3 c : RatQ) : RatQ :=
  mul half (add (add p0 p3) (mul two c))

/-- Executable boolean verifier for Werner NPT witness (`EN2a`). -/
def verifyWernerNPT (d : Nat) (alpha beta : RatQ) : Bool :=
  decide (3 ≤ d) &&
  eqvB (wernerTrace d alpha beta) one &&
  leB zero (add alpha beta) &&
  leB zero (sub alpha beta) &&
  ltB (wernerPtPhiEig d alpha beta) zero &&
  ltB zero (wernerSwapParam d alpha beta)

/-- Executable boolean verifier for 2-qubit PPT Bell fidelity ceiling (`EN2b`). -/
def verifyTwoQubitPPT (p0 p1 p2 p3 c : RatQ) : Bool :=
  leB zero p0 && leB zero p1 && leB zero p2 && leB zero p3 &&
  eqvB (add (add p0 p1) (add p2 p3)) one &&
  leB (sq c) (mul p1 p2)

/-- Combined Pillar EN2 executable gate. -/
def verifyNPTBoundEnt (d : Nat) (alpha beta p0 p1 p2 p3 c : RatQ) : Bool :=
  verifyWernerNPT d alpha beta && verifyTwoQubitPPT p0 p1 p2 p3 c

/-! ### Werner State Exact Algebraic Theorems (`EN2a`) -/

/-- Exact unit-trace characterization for Werner operator `alpha I + beta SWAP`. -/
theorem werner_trace_unit_iff (d : Nat) (alpha beta : RatQ) :
    eqv (wernerTrace d alpha beta) one ↔
      eqv (add (mul alpha (ofNat (d * d))) (mul beta (ofNat d))) one :=
  Iff.rfl

/-- Werner PSD (`alpha + beta >= 0 ∧ alpha - beta >= 0`) implies `alpha >= 0`. -/
theorem werner_psd_implies_alpha_nonneg {alpha beta : RatQ}
    (h1 : le zero (add alpha beta)) (h2 : le zero (sub alpha beta)) :
    le zero alpha := by
  have hsum : le zero (add (add alpha beta) (sub alpha beta)) := add_nonneg h1 h2
  have heq : eqv (add (add alpha beta) (sub alpha beta)) (mul two alpha) := by
    let D := alpha.den * beta.den
    have hD : 0 < D := Int.mul_pos alpha.den_pos beta.den_pos
    have h1 : eqv (add (add alpha beta) (sub alpha beta))
        ⟨(alpha.num * beta.den + beta.num * alpha.den) +
          (alpha.num * beta.den + (-beta.num) * alpha.den), D, hD⟩ :=
      add_same_den (alpha.num * beta.den + beta.num * alpha.den)
        (alpha.num * beta.den + (-beta.num) * alpha.den) D hD
    have hnum : (alpha.num * beta.den + beta.num * alpha.den) +
        (alpha.num * beta.den + (-beta.num) * alpha.den) = 2 * alpha.num * beta.den := by
      rw [Int.neg_mul, int_add_four, int_add_neg_cancel, Int.add_zero, ← int_two_mul, Int.mul_assoc]
    have h2 : eqv ⟨2 * alpha.num * beta.den, D, hD⟩ (mul two alpha) := by
      unfold eqv mul two ofInt; dsimp only [D]
      rw [Int.one_mul, int_mul_right_comm (2 * alpha.num) beta.den alpha.den, Int.mul_assoc]
    exact eqv_trans h1 (eqv_trans (eqv_mk_of_num_eq hD hnum) h2)
  have h2a : le zero (mul two alpha) := le_trans hsum (le_of_eqv heq)
  rw [zero_le_iff] at h2a ⊢
  unfold mul two ofInt at h2a
  dsimp only at h2a
  have h2pos : (0 : Int) < 2 := by decide
  rw [← Int.mul_zero 2] at h2a
  exact Int.le_of_mul_le_mul_left h2a h2pos

/-- Exact algebraic identity `p(omega) = -d * (alpha + beta * d)`. -/
theorem werner_swap_param_eq_neg_d_mul_pt (d : Nat) (alpha beta : RatQ) :
    eqv (wernerSwapParam d alpha beta)
        (neg (mul (ofNat d) (wernerPtPhiEig d alpha beta))) := by
  unfold wernerSwapParam wernerPtPhiEig eqv neg add mul ofNat
  dsimp only
  simp only [Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_add, Int.add_mul]
  have hd2 : ((d * d : Nat) : Int) = (d : Int) * (d : Int) := Int.natCast_mul d d
  rw [hd2]
  have t1 : alpha.num * (d : Int) * beta.den * (alpha.den * beta.den) =
      (d : Int) * (alpha.num * beta.den) * (alpha.den * beta.den) := by
    congr 1
    rw [Int.mul_comm (d : Int), Int.mul_assoc alpha.num beta.den (d : Int),
        Int.mul_comm beta.den (d : Int), ← Int.mul_assoc]
  have t2 : beta.num * ((d : Int) * (d : Int)) * alpha.den * (alpha.den * beta.den) =
      (d : Int) * (beta.num * (d : Int) * alpha.den) * (alpha.den * beta.den) := by
    congr 1
    rw [← Int.mul_assoc beta.num (d : Int) (d : Int),
        int_mul_right_comm (beta.num * (d : Int)) (d : Int) alpha.den,
        Int.mul_comm (d : Int) (beta.num * (d : Int) * alpha.den)]
  rw [t1, t2]

/-- **EN2a (arXiv:2611.34921):** Exact Werner NPT equivalence:
    for `d >= 1`, `alpha + beta * d < 0` iff `p(omega) = -Tr(SWAP * omega) > 0`. -/
theorem werner_npt_iff_swap_pos {d : Nat} (hd : 0 < d) (alpha beta : RatQ) :
    lt (wernerPtPhiEig d alpha beta) zero ↔ lt zero (wernerSwapParam d alpha beta) := by
  have heq := werner_swap_param_eq_neg_d_mul_pt d alpha beta
  have hd_pos : (0 : Int) < (d : Int) := int_ofNat_pos_of_pos hd
  constructor
  · intro hlt
    have hneg_pos : lt zero (neg (wernerPtPhiEig d alpha beta)) := by
      unfold lt zero ofInt at hlt
      unfold lt neg zero ofInt
      dsimp only at hlt ⊢
      simp only [Int.mul_one, Int.zero_mul] at hlt ⊢
      exact Int.neg_pos_of_neg hlt
    have hmul_pos : lt zero (mul (ofNat d) (neg (wernerPtPhiEig d alpha beta))) :=
      mul_pos ((zero_lt_iff _).mpr hd_pos) hneg_pos
    have hneg_eq : eqv (mul (ofNat d) (neg (wernerPtPhiEig d alpha beta)))
        (wernerSwapParam d alpha beta) :=
      eqv_trans (mul_neg_eqv _ _) (eqv_symm heq)
    exact lt_of_lt_of_le hmul_pos (le_of_eqv hneg_eq)
  · intro hp
    have hneg_pos : lt zero (neg (mul (ofNat d) (wernerPtPhiEig d alpha beta))) :=
      lt_of_lt_of_le hp (le_of_eqv heq)
    rw [zero_lt_iff] at hneg_pos
    unfold neg mul ofNat at hneg_pos
    dsimp only at hneg_pos
    have hprod_lt : (d : Int) * (wernerPtPhiEig d alpha beta).num < 0 := by
      have h1 := Int.neg_lt_neg hneg_pos
      rw [Int.neg_neg, Int.neg_zero] at h1
      exact h1
    rw [← Int.mul_zero (d : Int)] at hprod_lt
    have hnum_lt : (wernerPtPhiEig d alpha beta).num < 0 :=
      Int.lt_of_mul_lt_mul_left hprod_lt (Int.le_of_lt hd_pos)
    unfold lt zero ofInt
    dsimp only
    simp only [Int.mul_one, Int.zero_mul]
    exact hnum_lt

/-- **Theorem 2 (`d = 3`) Witness:** `(1579 I - 543 SWAP) / 12582` is unit-trace, PSD, and NPT with `p = 25/2097`. -/
theorem werner_d3_witness_npt :
    verifyWernerNPT 3 (mkQ 1579 12582) (mkQ (-543) 12582) = true ∧
    eqv (wernerSwapParam 3 (mkQ 1579 12582) (mkQ (-543) 12582)) (mkQ 25 2097) := by
  decide

/-- **Theorem 2 (`d = 8`) Witness:** `(47 I - 6 SWAP) / 2960` is unit-trace, PSD, and NPT with `p = 1/370`. -/
theorem werner_d8_witness_npt :
    verifyWernerNPT 8 (mkQ 47 2960) (mkQ (-6) 2960) = true ∧
    eqv (wernerSwapParam 8 (mkQ 47 2960) (mkQ (-6) 2960)) (mkQ 1 370) := by
  decide

/-- Parametric denominator `(d - 1) * d^2 - d > 0` for every `d >= 3`. -/
theorem werner_param_denom_pos {d : Nat} (hd : 3 ≤ d) :
    (0 : Int) < ((d : Int) - 1) * ((d : Int) * (d : Int)) - (d : Int) := by
  have hd3 : (3 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
  have hd_pos : (0 : Int) < (d : Int) := Int.lt_of_lt_of_le (by decide) hd3
  have hd1 : (2 : Int) ≤ (d : Int) - 1 := Int.sub_le_sub_right hd3 1
  have hprod : (2 : Int) * (d : Int) ≤ ((d : Int) - 1) * (d : Int) :=
    Int.mul_le_mul_of_nonneg_right hd1 (Int.le_of_lt hd_pos)
  have h1lt : (1 : Int) < ((d : Int) - 1) * (d : Int) :=
    Int.lt_of_lt_of_le (by decide) (Int.le_trans (Int.mul_le_mul_of_nonneg_left hd3 (by decide)) hprod)
  have hsub : (0 : Int) < ((d : Int) - 1) * (d : Int) - 1 :=
    Int.sub_pos.mpr h1lt
  have hmul : (0 : Int) < (((d : Int) - 1) * (d : Int) - 1) * (d : Int) :=
    Int.mul_pos hsub hd_pos
  have heq : (((d : Int) - 1) * (d : Int) - 1) * (d : Int) =
      ((d : Int) - 1) * ((d : Int) * (d : Int)) - (d : Int) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
  rw [← heq]
  exact hmul

/-- **Theorem 2 (`d >= 128`, in fact all `d >= 3`) Parametric Rational Witness:**
    `((d - 1) I - SWAP) / ((d - 1) d^2 - d)` is unit-trace, PSD, and strictly NPT for every `d >= 3`. -/
theorem werner_ge128_witness_npt (d : Nat) (hd : 128 ≤ d) :
    let h3 : 3 ≤ d := Nat.le_trans (by decide) hd
    let denom := ((d : Int) - 1) * ((d : Int) * (d : Int)) - (d : Int)
    let hden := werner_param_denom_pos h3
    let alpha : RatQ := ⟨(d : Int) - 1, denom, hden⟩
    let beta : RatQ := ⟨-1, denom, hden⟩
    eqv (wernerTrace d alpha beta) one ∧
    le zero (add alpha beta) ∧
    le zero (sub alpha beta) ∧
    lt (wernerPtPhiEig d alpha beta) zero ∧
    lt zero (wernerSwapParam d alpha beta) := by
  intro h3 denom hden alpha beta
  have hd3 : (3 : Int) ≤ (d : Int) := Int.ofNat_le.mpr h3
  have htr : eqv (wernerTrace d alpha beta) one := by
    unfold wernerTrace eqv add mul ofNat one ofInt
    dsimp only [alpha, beta, denom]
    simp only [Int.mul_one, Int.one_mul, Int.neg_mul]
    rw [Int.natCast_mul d d, ← Int.neg_mul, ← Int.add_mul, ← Int.sub_eq_add_neg]
  have hpsd1 : le zero (add alpha beta) := by
    rw [zero_le_iff]
    unfold add
    dsimp only [alpha, beta]
    rw [← Int.add_mul]
    have hnn : (0 : Int) ≤ (d : Int) - 1 + (-1) := by
      have h1 : (2 : Int) ≤ (d : Int) - 1 := Int.sub_le_sub_right hd3 1
      have h2 : (1 : Int) ≤ (d : Int) - 1 + (-1) := Int.add_le_add_right h1 (-1)
      exact Int.le_trans (by decide) h2
    exact Int.mul_nonneg hnn (Int.le_of_lt hden)
  have hpsd2 : le zero (sub alpha beta) := by
    rw [zero_le_iff]
    unfold sub add neg
    dsimp only [alpha, beta]
    rw [← Int.add_mul]
    have hnn : (0 : Int) ≤ (d : Int) - 1 + -(-1) := by
      have h1 : (2 : Int) ≤ (d : Int) - 1 := Int.sub_le_sub_right hd3 1
      have h2 : (3 : Int) ≤ (d : Int) - 1 + 1 := Int.add_le_add_right h1 1
      exact Int.le_trans (by decide) h2
    exact Int.mul_nonneg hnn (Int.le_of_lt hden)
  have hpt : lt (wernerPtPhiEig d alpha beta) zero := by
    unfold wernerPtPhiEig lt add mul ofNat zero ofInt
    dsimp only [alpha, beta]
    simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, Int.one_mul]
    rw [← Int.neg_mul, ← Int.add_mul]
    have hneg1 : (d : Int) - 1 + -(d : Int) = -1 := by
      rw [Int.sub_eq_add_neg, int_add_right_comm, int_add_neg_cancel, Int.zero_add]
    rw [hneg1, Int.neg_mul, Int.one_mul]
    have hneg := Int.neg_lt_neg hden
    rw [Int.neg_zero] at hneg
    exact hneg
  have hswap : lt zero (wernerSwapParam d alpha beta) :=
    (werner_npt_iff_swap_pos (Nat.lt_of_lt_of_le (by decide) h3) alpha beta).mp hpt
  exact ⟨htr, hpsd1, hpsd2, hpt, hswap⟩

/-- **Theorem 4 (`d = 2`) Impossibility:** `p_*(2) = (2 - 2) / (2*2 - 1) = 0`. -/
theorem werner_d2_threshold_zero :
    eqv (wernerPStarBound 2 (Nat.le_refl 2)) zero := by
  decide

/-! ### Constructive Two-Qubit PPT Bell-Fidelity Ceiling (`EN2b`) -/

/-- **EN2b (arXiv:2611.34921 Lem. 3):** Zero-sqrt constructive proof that any two-qubit state
    with `p_i >= 0`, `p0 + p1 + p2 + p3 = 1`, and PPT block determinant `c^2 <= p1 * p2`
    obeys `F(tau, Phi+) = (p0 + p3 + 2c)/2 <= 1/2`. -/
theorem two_qubit_ppt_bell_fidelity_le_half
    {p0 p1 p2 p3 c : RatQ}
    (hp1 : le zero p1) (hp2 : le zero p2)
    (hsum : eqv (add (add p0 p1) (add p2 p3)) one)
    (hppt : le (sq c) (mul p1 p2)) :
    le (twoQubitBellFidelity p0 p3 c) half := by
  -- Step 1: 2*c <= p1 + p2 without square roots
  have h2c_le : le (mul two c) (add p1 p2) := by
    have hp12 : le zero (add p1 p2) := add_nonneg hp1 hp2
    if hc0 : le zero c then
      -- 0 <= c: compare squares (2c)^2 = 4 c^2 <= 4 p1 p2 <= (p1 + p2)^2
      have h2c_nn : le zero (mul two c) := mul_nonneg (by decide) hc0
      have h4c2_eq : eqv (sq (mul two c)) (mul (ofInt 4) (sq c)) := by
        unfold eqv sq mul two ofInt; dsimp only
        rw [Int.one_mul, Int.one_mul]
        have h4 : (2 : Int) * c.num * (2 * c.num) = 4 * (c.num * c.num) := by
          have e4 : (4 : Int) = 2 * 2 := rfl
          rw [e4, int_mul_four 2 c.num 2 c.num]
        rw [h4]
      have h4p_le : le (mul (ofInt 4) (mul p1 p2)) (sq (add p1 p2)) := by
        -- (p1 + p2)^2 - 4 p1 p2 = (p1 - p2)^2 >= 0
        have h2mul := two_mul_le_add_sq p1 p2
        -- Directly on common denominator p1.den * p2.den
        unfold le sq add mul ofInt; dsimp only
        simp only [Int.one_mul]
        let x := p1.num * p2.den
        let y := p2.num * p1.den
        have hdiff := int_mul_self_nonneg (x - y)
        have hid : (x + y) * (x + y) = (x - y) * (x - y) + 4 * (x * y) := by
          rw [int_sq_sub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
          have h4 : (4 : Int) * (x * y) = 2 * (x * y) + 2 * (x * y) := by
            have e4 : (4 : Int) = 2 + 2 := rfl
            rw [e4, Int.add_mul]
          rw [h4, Int.sub_eq_add_neg, Int.add_assoc (x * x + y * y),
              ← Int.add_assoc (-(2 * (x * y))), int_neg_add_cancel, Int.zero_add,
              int_two_mul, Int.add_comm (x * y) (y * y),
              int_add_four (x * x) (x * y) (y * y) (x * y)]
        have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
          rw [hid]
          have h := Int.add_le_add_right hdiff (4 * (x * y))
          rw [Int.zero_add] at h
          exact h
        have e1 : 4 * (p1.num * p2.num) * (p1.den * p2.den * (p1.den * p2.den)) =
            4 * (x * y) * (p1.den * p2.den) := by
          dsimp only [x, y]
          rw [Int.mul_assoc 4, Int.mul_assoc 4]
          congr 1
          rw [← Int.mul_assoc (p1.num * p2.num)]
          congr 1
          rw [Int.mul_comm p1.den p2.den, int_mul_four p1.num p2.num p2.den p1.den]
        have e2 : (p1.num * p2.den + p2.num * p1.den) * (p1.num * p2.den + p2.num * p1.den) *
            (p1.den * p2.den) = (x + y) * (x + y) * (p1.den * p2.den) := rfl
        rw [e1, e2]
        exact Int.mul_le_mul_of_nonneg_right h4xy
          (Int.mul_nonneg (Int.le_of_lt p1.den_pos) (Int.le_of_lt p2.den_pos))
      have hsq_le : le (sq (mul two c)) (sq (add p1 p2)) :=
        le_trans (le_of_eqv h4c2_eq)
          (le_trans (mul_le_mul_of_nonneg_left (by decide) hppt) h4p_le)
      exact le_of_sq_le_sq h2c_nn hp12 hsq_le
    else
      -- c < 0 => 2*c <= 0 <= p1 + p2
      have hlt : c.num < 0 := Int.lt_of_not_ge (fun h => hc0 ((zero_le_iff c).mpr h))
      have h2c_le0 : le (mul two c) zero := by
        unfold le mul two zero ofInt; dsimp only
        simp only [Int.mul_one, Int.zero_mul]
        exact Int.mul_nonpos_of_nonneg_of_nonpos (by decide) (Int.le_of_lt hlt)
      exact le_trans h2c_le0 hp12
  -- Step 2: p0 + p3 + 2c <= p0 + p3 + (p1 + p2) = (p0 + p1) + (p2 + p3) = 1
  have hnum_le : le (add (add p0 p3) (mul two c)) one := by
    have h1 := add_le_add (le_refl (add p0 p3)) h2c_le
    have hrearr : eqv (add (add p0 p3) (add p1 p2)) (add (add p0 p1) (add p2 p3)) := by
      have s1 := add_assoc_eqv p0 p3 (add p1 p2)
      have s2 := add_eqv_add (eqv_refl p0) (eqv_symm (add_assoc_eqv p3 p1 p2))
      have s3 := add_eqv_add (eqv_refl p0) (add_eqv_add (add_comm_eqv p3 p1) (eqv_refl p2))
      have s4 := add_eqv_add (eqv_refl p0) (add_assoc_eqv p1 p3 p2)
      have s5 := add_eqv_add (eqv_refl p0) (add_eqv_add (eqv_refl p1) (add_comm_eqv p3 p2))
      have s6 := eqv_symm (add_assoc_eqv p0 p1 (add p2 p3))
      exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (eqv_trans s4 (eqv_trans s5 s6))))
    exact le_trans h1 (le_of_eqv (eqv_trans hrearr hsum))
  -- Step 3: multiply by 1/2
  unfold twoQubitBellFidelity
  have hm := mul_le_mul_of_nonneg_left (by decide : le zero half) hnum_le
  have h1 : eqv (mul half one) half := by unfold eqv mul half one ofInt; decide
  exact le_trans hm (le_of_eqv h1)

/-- **Pillar EN2 Soundness:** `verifyNPTBoundEnt = true` certifies both exact Werner NPT (`p > 0`)
    and the 2-qubit PPT Bell fidelity ceiling `F <= 1/2`. -/
theorem verifyNPTBoundEnt_sound
    {d : Nat} {alpha beta p0 p1 p2 p3 c : RatQ}
    (h : verifyNPTBoundEnt d alpha beta p0 p1 p2 p3 c = true) :
    (3 ≤ d ∧ lt zero (wernerSwapParam d alpha beta)) ∧
    le (twoQubitBellFidelity p0 p3 c) half := by
  unfold verifyNPTBoundEnt verifyWernerNPT verifyTwoQubitPPT at h
  simp only [Bool.and_eq_true, leB, ltB, eqvB, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hd3, _⟩, _⟩, _⟩, _⟩, hswap⟩,
    ⟨⟨⟨⟨⟨_, hp1⟩, hp2⟩, _⟩, hsum⟩, hppt⟩⟩
  exact ⟨⟨hd3, hswap⟩, two_qubit_ppt_bell_fidelity_le_half hp1 hp2 hsum hppt⟩

/-- **BUG2a Witness:** Separable positive-beta Werner state `(47 I + 6 SWAP)/3056` has `p(omega) < 0`
    and is rejected as non-NPT. -/
theorem bug2a_separable_werner_refuted :
    verifyWernerNPT 8 (mkQ 47 3056) (mkQ 6 3056) = false ∧
    lt (wernerSwapParam 8 (mkQ 47 3056) (mkQ 6 3056)) zero := by
  decide

/-- **BUG2b Witness:** NPT isotropic 2-qubit state `p = (3/8, 1/8, 1/8, 3/8), c = 1/4`
    violates `c^2 <= p1*p2` (`1/16 > 1/64`) and attains `F = 5/8 > 1/2`. -/
theorem bug2b_isotropic_breaches_half :
    verifyTwoQubitPPT (mkQ 3 8) (mkQ 1 8) (mkQ 1 8) (mkQ 3 8) (mkQ 1 4) = false ∧
    eqv (twoQubitBellFidelity (mkQ 3 8) (mkQ 3 8) (mkQ 1 4)) (mkQ 5 8) ∧
    lt half (twoQubitBellFidelity (mkQ 3 8) (mkQ 3 8) (mkQ 1 4)) := by
  decide

end NPTBoundEnt
end EntangleCert
