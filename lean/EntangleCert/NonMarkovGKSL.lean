import EntangleCert.RatQ
import EntangleCert.ToroidalPPT2
import EntangleCert.NPTBoundEnt
import EntangleCert.ExtendCost
import EntangleCert.SyncNPA

/-!
# EntangleCert Pillar EN5: Non-Markovianity Witness Lower Bounds & GKSL Kossakowski Physicality
# plus Compositional 5-Pillar Pipeline Verification

Formalizes:
- **EN5a** (arXiv:2609.36080 Thms. 1–2): Cleared-denominator witness normalization
  `w_shifted = 2w - (λ_min + λ_max) ∈ [-span, span]`, exact mode Hölder bound,
  trace-preserving cancellation (`∑(cm_i - cn_i) = 0`), geometric trace-distance lower bound
  `-2 ∑ cn_i w_i ≤ span ∑ |cm_i - cn_i|`, and positive-POVM RHP lower bound
  `-2 ∑ c_i w_i ≤ ∑ |c_i| - ∑ c_i`.
- **EN5b** (arXiv:2612.00808 + arXiv:2609.09033): Realified Hermitian `LDL^T` PSD soundness and
  exact single-qubit GKSL Kossakowski SOS physicality identity
  `((γ₁+γ₊)/2)(x₁²+y₁²+x₂²+y₂²) + (γ₁-γ₊)(y₁x₂ - x₁y₂) + γ_φ(x₃²+y₃²) =
   (γ₁/2)((x₁-y₂)² + (y₁+x₂)²) + (γ₊/2)((x₁+y₂)² + (y₁-x₂)²) + γ_φ(x₃²+y₃²) ≥ 0`,
  plus non-heating boundary (`γ₊ = 0`) attainment.
- **BUG5a / BUG5b**: Unnormalized witness `w = 2 > 1` inflating the trace-distance lower bound
  by 2×, and non-physical Kossakowski matrix `(γ₁ = 1/5, γ₊ = -1/100, γ_φ = 2/5)` refuted by
  explicit negative direction `(x₁=1, y₂=1)` yielding `-1/50 < 0`.
- **Compositional Gate:** `verifyEntanglePipeline` & `verifyEntanglePipeline_sound` linking all
  5 pillars (`EN1`–`EN5`) in one fail-closed certificate theorem.

Pure `Init` (Lean 4.37.0), zero Mathlib, zero `Classical.choice`, zero `sorry`.
-/

namespace EntangleCert
namespace NonMarkovGKSL

open RatQ

/-! ### Non-Markovianity Witness Normalization & Trace-Distance Lower Bounds (`EN5a`) -/

/-- Cleared-denominator shifted witness entry `2w - (λ_min + λ_max)`. -/
def wShifted (w lamMin lamMax : RatQ) : RatQ :=
  sub (mul two w) (add lamMin lamMax)

/-- Witness spectral span `λ_max - λ_min`. -/
def wSpan (lamMin lamMax : RatQ) : RatQ :=
  sub lamMax lamMin

/-- **EN5a Normalization:** `λ_min ≤ w ≤ λ_max` implies `-span ≤ 2w - (λ_min + λ_max) ≤ span`. -/
theorem witness_shifted_in_span {w lamMin lamMax : RatQ}
    (hlo : le lamMin w) (hhi : le w lamMax) :
    le (neg (wSpan lamMin lamMax)) (wShifted w lamMin lamMax) ∧
    le (wShifted w lamMin lamMax) (wSpan lamMin lamMax) := by
  have h2w : eqv (mul two w) (add w w) := by
    unfold eqv mul add two ofInt; dsimp only
    simp only [Int.one_mul]
    rw [← Int.add_mul, int_two_mul, Int.mul_assoc]
  refine ⟨?_, ?_⟩
  · -- -(lamMax - lamMin) ≤ 2w - (lamMin + lamMax) ↔ lamMin + lamMin ≤ w + w
    have hsum : le (add lamMin lamMin) (add w w) := add_le_add hlo hlo
    have hadd : le (add (add lamMin lamMin) (neg (add lamMin lamMax)))
                   (add (add w w) (neg (add lamMin lamMax))) :=
      add_le_add hsum (le_refl _)
    have hl : eqv (neg (wSpan lamMin lamMax))
                  (add (add lamMin lamMin) (neg (add lamMin lamMax))) := by
      -- -(lamMax - lamMin) = lamMin + (-lamMax) = (lamMin + lamMin) + (-lamMin + -lamMax)
      have hna : eqv (neg (add lamMin lamMax)) (add (neg lamMin) (neg lamMax)) := by
        unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      have hcancel : eqv (add (add lamMin lamMin) (add (neg lamMin) (neg lamMax)))
                         (add lamMin (neg lamMax)) := by
        have r1 := add_assoc_eqv lamMin lamMin (add (neg lamMin) (neg lamMax))
        have r2 := add_eqv_add (eqv_refl lamMin) (eqv_symm (add_assoc_eqv lamMin (neg lamMin) (neg lamMax)))
        have hz : eqv (add lamMin (neg lamMin)) zero := by
          unfold eqv add neg zero ofInt; dsimp only
          simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
        have r3 := add_eqv_add (eqv_refl lamMin)
          (eqv_trans (add_eqv_add hz (eqv_refl (neg lamMax))) (zero_add_eqv (neg lamMax)))
        exact eqv_trans r1 (eqv_trans r2 r3)
      have hspan : eqv (neg (wSpan lamMin lamMax)) (add lamMin (neg lamMax)) := by
        unfold eqv wSpan sub add neg; dsimp only
        rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.neg_neg, Int.add_comm, Int.mul_comm lamMax.den lamMin.den]
      exact eqv_trans hspan (eqv_symm (eqv_trans (add_eqv_add (eqv_refl (add lamMin lamMin)) hna) hcancel))
    have hr : eqv (add (add w w) (neg (add lamMin lamMax))) (wShifted w lamMin lamMax) :=
      add_eqv_add (eqv_symm h2w) (eqv_refl _)
    exact le_trans (le_of_eqv hl) (le_trans hadd (le_of_eqv hr))
  · -- 2w - (lamMin + lamMax) ≤ lamMax - lamMin ↔ w + w ≤ lamMax + lamMax
    have hsum : le (add w w) (add lamMax lamMax) := add_le_add hhi hhi
    have hadd : le (add (add w w) (neg (add lamMin lamMax)))
                   (add (add lamMax lamMax) (neg (add lamMin lamMax))) :=
      add_le_add hsum (le_refl _)
    have hl : eqv (wShifted w lamMin lamMax) (add (add w w) (neg (add lamMin lamMax))) :=
      add_eqv_add h2w (eqv_refl _)
    have hr : eqv (add (add lamMax lamMax) (neg (add lamMin lamMax))) (wSpan lamMin lamMax) := by
      have hna : eqv (neg (add lamMin lamMax)) (add (neg lamMax) (neg lamMin)) := by
        have h1 : eqv (neg (add lamMin lamMax)) (add (neg lamMin) (neg lamMax)) := by
          unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
        exact eqv_trans h1 (add_comm_eqv (neg lamMin) (neg lamMax))
      have r0 := add_eqv_add (eqv_refl (add lamMax lamMax)) hna
      have r1 := add_assoc_eqv lamMax lamMax (add (neg lamMax) (neg lamMin))
      have r2 := add_eqv_add (eqv_refl lamMax) (eqv_symm (add_assoc_eqv lamMax (neg lamMax) (neg lamMin)))
      have hz : eqv (add lamMax (neg lamMax)) zero := by
        unfold eqv add neg zero ofInt; dsimp only
        simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
      have r3 := add_eqv_add (eqv_refl lamMax)
        (eqv_trans (add_eqv_add hz (eqv_refl (neg lamMin))) (zero_add_eqv (neg lamMin)))
      exact eqv_trans r0 (eqv_trans r1 (eqv_trans r2 r3))
    exact le_trans (le_of_eqv hl) (le_trans hadd (le_of_eqv hr))

/-- **EN5a Mode Hölder Inequality:** `-s ≤ x ≤ s` implies `d * x ≤ s * |d|` for all `d ∈ Q`. -/
theorem mode_holder_bound {d x s : RatQ} (hlo : le (neg s) x) (hhi : le x s) :
    le (mul d x) (mul s (abs d)) := by
  if hd : 0 ≤ d.num then
    have hd_nn : le zero d := (zero_le_iff d).mpr hd
    have habs : eqv (abs d) d := by
      unfold abs
      simp only [hd, ↓reduceIte]
      exact eqv_refl d
    have h1 := mul_le_mul_of_nonneg_left hd_nn hhi
    exact le_trans h1 (le_of_eqv (eqv_trans (mul_comm_eqv d s) (mul_eqv_mul (eqv_refl s) (eqv_symm habs))))
  else
    have hlt : d.num < 0 := Int.lt_of_not_ge hd
    have hneg_d_nn : le zero (neg d) := by
      rw [zero_le_iff]; unfold neg; dsimp only
      exact Int.le_of_lt (by
        have h := Int.neg_lt_neg hlt; rw [Int.neg_zero] at h; exact h)
    have hneg_x_le : le (neg x) s := by
      unfold le neg at hlo ⊢; dsimp only at hlo ⊢
      rw [Int.neg_mul] at hlo ⊢
      have h := Int.neg_le_neg hlo
      rw [Int.neg_neg] at h
      exact h
    have habs : eqv (abs d) (neg d) := by
      unfold abs; simp only [hd, ↓reduceIte]; exact eqv_refl (neg d)
    have h1 := mul_le_mul_of_nonneg_left hneg_d_nn hneg_x_le
    have hdx : eqv (mul d x) (mul (neg d) (neg x)) := by
      unfold eqv mul neg; dsimp only; rw [Int.neg_mul_neg]
    exact le_trans (le_of_eqv hdx)
      (le_trans h1 (le_of_eqv (eqv_trans (mul_comm_eqv (neg d) s) (mul_eqv_mul (eqv_refl s) (eqv_symm habs)))))

/-- **EN5a Theorem 1 (arXiv:2609.36080, Geometric Non-Markovianity Witness Lower Bound):**
    For any trace-preserving discrepancy (`∑ (cm_i - cn_i) = 0`), bounded witness
    `λ_min ≤ w_i ≤ λ_max`, and Markovian non-negativity `∑ cm_i w_i ≥ 0`,
    `-2 ∑ cn_i w_i ≤ (λ_max - λ_min) ∑ |cm_i - cn_i|`. -/
theorem trace_preserving_witness_lb {n : Nat}
    (cm cn w : Fin n → RatQ) (lamMin lamMax : RatQ)
    (htr : eqv (sumFin fun i => sub (cm i) (cn i)) zero)
    (hlo : ∀ i, le lamMin (w i)) (hhi : ∀ i, le (w i) lamMax)
    (hmarkov : le zero (sumFin fun i => mul (cm i) (w i))) :
    le (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))
       (mul (wSpan lamMin lamMax) (sumFin fun i => abs (sub (cm i) (cn i)))) := by
  -- Step 1: ∑ (cm_i - cn_i) * wShifted_i ≤ span * ∑ |cm_i - cn_i|
  have hholder : le (sumFin fun i => mul (sub (cm i) (cn i)) (wShifted (w i) lamMin lamMax))
                    (mul (wSpan lamMin lamMax) (sumFin fun i => abs (sub (cm i) (cn i)))) := by
    have h1 : le (sumFin fun i => mul (sub (cm i) (cn i)) (wShifted (w i) lamMin lamMax))
                 (sumFin fun i => mul (wSpan lamMin lamMax) (abs (sub (cm i) (cn i)))) :=
      sumFin_le_sumFin _ _ fun i =>
        let hw := witness_shifted_in_span (hlo i) (hhi i)
        mode_holder_bound hw.1 hw.2
    exact le_trans h1 (le_of_eqv (eqv_symm (sumFin_mul_left (wSpan lamMin lamMax) _)))
  -- Step 2: Trace cancellation: ∑ (cm_i - cn_i) * (2 w_i - (lamMin + lamMax)) = 2 ∑ cm_i w_i - 2 ∑ cn_i w_i
  have hcancel : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (wShifted (w i) lamMin lamMax))
                     (add (mul two (sumFin fun i => mul (cm i) (w i)))
                          (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))) := by
    have hsplit : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (wShifted (w i) lamMin lamMax))
        (add (sumFin fun i => mul (sub (cm i) (cn i)) (mul two (w i)))
             (sumFin fun i => mul (sub (cm i) (cn i)) (neg (add lamMin lamMax)))) := by
      have hterm : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (wShifted (w i) lamMin lamMax))
          (sumFin fun i => add (mul (sub (cm i) (cn i)) (mul two (w i)))
                               (mul (sub (cm i) (cn i)) (neg (add lamMin lamMax)))) :=
        sumFin_congr _ _ fun i => mul_add_eqv (sub (cm i) (cn i)) (mul two (w i)) (neg (add lamMin lamMax))
      exact eqv_trans hterm (sumFin_add _ _)
    have hshift0 : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (neg (add lamMin lamMax))) zero := by
      have r1 := eqv_symm (sumFin_mul_right (fun i => sub (cm i) (cn i)) (neg (add lamMin lamMax)))
      exact eqv_trans r1 (eqv_trans (mul_eqv_mul htr (eqv_refl _)) (zero_mul_eqv _))
    have hmain : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (mul two (w i)))
                     (add (mul two (sumFin fun i => mul (cm i) (w i)))
                          (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))) := by
      have hterm : eqv (sumFin fun i => mul (sub (cm i) (cn i)) (mul two (w i)))
          (sumFin fun i => add (mul two (mul (cm i) (w i))) (mul (ofInt (-2)) (mul (cn i) (w i)))) := by
        refine sumFin_congr _ _ fun i => ?_
        unfold sub
        have s1 := mul_comm_eqv (add (cm i) (neg (cn i))) (mul two (w i))
        have s2 := mul_add_eqv (mul two (w i)) (cm i) (neg (cn i))
        have p1 : eqv (mul (mul two (w i)) (cm i)) (mul two (mul (cm i) (w i))) :=
          eqv_trans (mul_assoc_eqv two (w i) (cm i))
            (mul_eqv_mul (eqv_refl two) (mul_comm_eqv (w i) (cm i)))
        have p2 : eqv (mul (mul two (w i)) (neg (cn i))) (mul (ofInt (-2)) (mul (cn i) (w i))) := by
          unfold eqv mul neg two ofInt; dsimp only
          simp only [Int.one_mul, Int.mul_neg, Int.neg_mul]
          congr 1
          rw [Int.mul_assoc 2 (w i).num (cn i).num, Int.mul_comm (w i).num (cn i).num,
              Int.mul_comm (cn i).den (w i).den]
        exact eqv_trans s1 (eqv_trans s2 (add_eqv_add p1 p2))
      have hsum := eqv_trans hterm (sumFin_add _ _)
      exact eqv_trans hsum (add_eqv_add (eqv_symm (sumFin_mul_left two _))
                                        (eqv_symm (sumFin_mul_left (ofInt (-2)) _)))
    exact eqv_trans hsplit (eqv_trans (add_eqv_add hmain hshift0) (add_zero_eqv _))
  -- Step 3: Since 2 ∑ cm_i w_i ≥ 0, -2 ∑ cn_i w_i ≤ 2 ∑ cm_i w_i - 2 ∑ cn_i w_i
  have h2m_nn : le zero (mul two (sumFin fun i => mul (cm i) (w i))) :=
    mul_nonneg (by decide : le zero two) hmarkov
  have hstep : le (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))
                  (add (mul two (sumFin fun i => mul (cm i) (w i)))
                       (mul (ofInt (-2)) (sumFin fun i => mul (cn i) (w i)))) :=
    le_trans (le_of_eqv (eqv_symm (zero_add_eqv _))) (add_le_add h2m_nn (le_refl _))
  exact le_trans hstep (le_trans (le_of_eqv (eqv_symm hcancel)) hholder)

/-- **EN5a Theorem 2 (Positive-POVM RHP Lower Bound, arXiv:2609.36080):**
    For any POVM weights `0 ≤ w_i ≤ 1`, `-2 ∑ c_i w_i ≤ ∑ |c_i| - ∑ c_i`. -/
theorem positive_povm_rhp_lb {n : Nat} (c w : Fin n → RatQ)
    (hw0 : ∀ i, le zero (w i)) (hw1 : ∀ i, le (w i) one) :
    le (mul (ofInt (-2)) (sumFin fun i => mul (c i) (w i)))
       (sub (sumFin fun i => abs (c i)) (sumFin c)) := by
  have hpt : ∀ i : Fin n, le (mul (ofInt (-2)) (mul (c i) (w i))) (sub (abs (c i)) (c i)) := by
    intro i
    if hc : 0 ≤ (c i).num then
      have hc_nn : le zero (c i) := (zero_le_iff (c i)).mpr hc
      have habs : eqv (abs (c i)) (c i) := by
        unfold abs; simp only [hc, ↓reduceIte]; exact eqv_refl _
      have hrhs0 : eqv (sub (abs (c i)) (c i)) zero := by
        have h1 := sub_eqv_sub habs (eqv_refl (c i))
        have h2 : eqv (sub (c i) (c i)) zero := by
          unfold eqv sub add neg zero ofInt; dsimp only
          simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
        exact eqv_trans h1 h2
      have hcw_nn : le zero (mul (c i) (w i)) := mul_nonneg hc_nn (hw0 i)
      have hle0 : le (mul (ofInt (-2)) (mul (c i) (w i))) zero := by
        rw [zero_le_iff] at hcw_nn
        unfold le mul zero ofInt; dsimp only
        simp only [Int.mul_one, Int.zero_mul]
        have h := Int.mul_le_mul_of_nonneg_right (by decide : (-2 : Int) ≤ 0) hcw_nn
        rw [Int.zero_mul] at h; exact h
      exact le_trans hle0 (le_of_eqv (eqv_symm hrhs0))
    else
      have hlt : (c i).num < 0 := Int.lt_of_not_ge hc
      have hneg_c_nn : le zero (neg (c i)) := by
        rw [zero_le_iff]; unfold neg; dsimp only
        have h := Int.neg_lt_neg hlt; rw [Int.neg_zero] at h; exact Int.le_of_lt h
      have habs : eqv (abs (c i)) (neg (c i)) := by
        unfold abs; simp only [hc, ↓reduceIte]; exact eqv_refl _
      have hrhs2 : eqv (sub (abs (c i)) (c i)) (mul two (neg (c i))) := by
        have s1 := sub_eqv_sub habs (eqv_refl (c i))
        have s2 : eqv (sub (neg (c i)) (c i)) (mul two (neg (c i))) := by
          unfold eqv sub add neg mul two ofInt; dsimp only
          simp only [Int.one_mul]
          rw [← Int.add_mul, ← int_two_mul, Int.mul_assoc]
        exact eqv_trans s1 s2
      have hlhs : eqv (mul (ofInt (-2)) (mul (c i) (w i))) (mul two (mul (neg (c i)) (w i))) := by
        unfold eqv mul neg two ofInt; dsimp only
        simp only [Int.one_mul, Int.neg_mul, Int.mul_neg]
      have hle := mul_le_mul_of_nonneg_left (by decide : le zero two)
        (le_trans (mul_le_mul_of_nonneg_left hneg_c_nn (hw1 i)) (le_of_eqv (mul_one_eqv _)))
      exact le_trans (le_of_eqv hlhs) (le_trans hle (le_of_eqv (eqv_symm hrhs2)))
  have hsum := sumFin_le_sumFin _ _ hpt
  have hl := eqv_symm (sumFin_mul_left (ofInt (-2)) (fun i => mul (c i) (w i)))
  have hr : eqv (sumFin fun i => sub (abs (c i)) (c i))
                (sub (sumFin fun i => abs (c i)) (sumFin c)) := by
    have h1 := sumFin_add (fun i => abs (c i)) (fun i => neg (c i))
    have hneg : ∀ {m : Nat} (f : Fin m → RatQ), eqv (sumFin fun k => neg (f k)) (neg (sumFin f)) := by
      intro m
      induction m with
      | zero => intro _; exact eqv_refl zero
      | succ k ih =>
        intro f
        dsimp only [sumFin]
        have hna : eqv (neg (add (f 0) (sumFin fun j => f j.succ)))
                       (add (neg (f 0)) (neg (sumFin fun j => f j.succ))) := by
          unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
        exact eqv_trans (add_eqv_add (eqv_refl _) (ih fun j => f j.succ)) (eqv_symm hna)
    exact eqv_trans h1 (add_eqv_add (eqv_refl _) (hneg c))
  exact le_trans (le_of_eqv (eqv_symm hl)) (le_trans hsum (le_of_eqv hr))

/-- **BUG5a:** An unnormalized witness `w = (2, 0)` (violating `w_i ≤ 1`) on `cn = (-1/2, 1/2)`,
    `cm = (0, 0)` yields `-2 ∑ cn_i w_i = 2 > 1 = ∑ |cm_i - cn_i|`, falsely inflating the
    non-Markovianity trace-distance lower bound by 2×. -/
theorem bug5a_unnormalized_witness_inflates :
    let lhs := mul (ofInt (-2)) (add (mul (mkQ (-1) 2) two) (mul half zero))
    let rhs := add (abs (sub zero (mkQ (-1) 2))) (abs (sub zero half))
    eqv lhs two ∧ eqv rhs one ∧ lt rhs lhs := by
  decide

/-! ### Realified Hermitian `LDL^T` & Qubit GKSL Kossakowski SOS Physicality (`EN5b`) -/

/-- **EN5b Realified Hermitian `LDL^T` PSD Soundness (arXiv:2609.09033 Lem. 1):**
    An exact `2n × 2n` realified `LDL^T` factorization with nonnegative pivots certifies
    `z† K z ≥ 0` for every complex rational vector `z = x + i y`. -/
theorem realified_hermitian_ldlt_psd {n : Nat}
    (Kre Kim : Fin n → Fin n → RatQ)
    (M L : Fin (n + n) → Fin (n + n) → RatQ) (d : Fin (n + n) → RatQ)
    (hreal : ∀ x y : Fin n → RatQ,
      eqv (quadFin M (fun idx =>
            if h : idx.val < n then x ⟨idx.val, h⟩
            else y ⟨idx.val - n, by
              have hle : n ≤ idx.val := Nat.le_of_not_lt h
              exact Nat.sub_lt_left_of_lt_add hle idx.isLt⟩))
          (sumFin fun i => sumFin fun j =>
            realifiedBlockTerm (Kre i j) (Kim i j) (x i) (y i) (x j) (y j)))
    (hfact : IsLDLT M L d) (hd : ∀ k, le zero (d k))
    (x y : Fin n → RatQ) :
    le zero (sumFin fun i => sumFin fun j =>
      hermTermRe (Kre i j) (Kim i j) (x i) (y i) (x j) (y j)) := by
  let v : Fin (n + n) → RatQ := fun idx =>
    if h : idx.val < n then x ⟨idx.val, h⟩
    else y ⟨idx.val - n, by
      have hle : n ≤ idx.val := Nat.le_of_not_lt h
      exact Nat.sub_lt_left_of_lt_add hle idx.isLt⟩
  have hq := ldlt_psd M L d hfact hd v
  have hr := hreal x y
  have heq := realify_quadform_eq Kre Kim x y
  exact le_trans hq (le_trans (le_of_eqv hr) (le_of_eqv (eqv_symm heq)))

/-- Exact Hermitian quadratic form of the 3×3 single-qubit Pauli-basis GKSL Kossakowski matrix
    `K(γ₁, γ₊, γ_φ) = [[(γ₁+γ₊)/2, i(γ₁-γ₊)/2, 0], [-i(γ₁-γ₊)/2, (γ₁+γ₊)/2, 0], [0, 0, γ_φ]]`
    evaluated on `z = (x₁ + i y₁, x₂ + i y₂, x₃ + i y₃)`. -/
def qubitKossakowskiQuad (g1 gp gphi x1 y1 x2 y2 x3 y3 : RatQ) : RatQ :=
  add (add (mul (mul half (add g1 gp))
                (add (add (sq x1) (sq y1)) (add (sq x2) (sq y2))))
           (mul (sub g1 gp) (sub (mul y1 x2) (mul x1 y2))))
      (mul gphi (add (sq x3) (sq y3)))

/-- Explicit SOS decomposition of the single-qubit Kossakowski quadratic form:
    `(γ₁/2)((x₁-y₂)² + (y₁+x₂)²) + (γ₊/2)((x₁+y₂)² + (y₁-x₂)²) + γ_φ(x₃² + y₃²)`. -/
def qubitKossakowskiSOS (g1 gp gphi x1 y1 x2 y2 x3 y3 : RatQ) : RatQ :=
  add (add (mul (mul half g1) (add (sq (sub x1 y2)) (sq (add y1 x2))))
           (mul (mul half gp) (add (sq (add x1 y2)) (sq (sub y1 x2)))))
      (mul gphi (add (sq x3) (sq y3)))

private theorem int_kossakowski_2block (g1 gp x1 y1 x2 y2 : Int) :
    (g1 + gp) * (x1 * x1 + y1 * y1 + (x2 * x2 + y2 * y2)) + 2 * (g1 - gp) * (y1 * x2 - x1 * y2) =
    g1 * ((x1 - y2) * (x1 - y2) + (y1 + x2) * (y1 + x2)) +
    gp * ((x1 + y2) * (x1 + y2) + (y1 - x2) * (y1 - x2)) := by
  have hplus : ∀ u v : Int, (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := fun u v => by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u, int_two_mul,
        Int.add_assoc (u * u), Int.add_assoc (u * u) (v * v),
        Int.add_comm (u * v) (u * v + v * v), Int.add_assoc (u * v) (v * v),
        Int.add_comm (v * v) (u * v), ← Int.add_assoc (u * v),
        Int.add_comm (u * v + u * v) (v * v)]
  let S := x1 * x1 + y1 * y1 + (x2 * x2 + y2 * y2)
  let C := 2 * (y1 * x2 - x1 * y2)
  have hA : (x1 - y2) * (x1 - y2) + (y1 + x2) * (y1 + x2) = S + C := by
    rw [int_sq_sub x1 y2, hplus y1 x2]
    dsimp only [S, C]
    rw [Int.mul_sub]
    simp only [Int.sub_eq_add_neg, Int.add_assoc]
    -- (x1^2 + (y2^2 + (-(2*(x1*y2)) + (y1^2 + (x2^2 + 2*(y1*x2))))))
    -- = (x1^2 + (y1^2 + (x2^2 + (y2^2 + (2*(y1*x2) + -(2*(x1*y2)))))))
    have p1 : ∀ a b c d e f : Int,
        a + (b + (c + (d + (e + f)))) = a + (d + (e + (b + (f + c)))) := by
      intro a b c d e f
      rw [Int.add_comm c (d + (e + f)), Int.add_comm b (d + (e + f) + c)]
      simp only [Int.add_assoc]
      rw [Int.add_comm c b, Int.add_comm f (b + c)]
      rw [Int.add_assoc b c f]
      -- Simplify: d + (e + (f + (c + b))) = d + (e + (b + (f + c)))
      congr 1; congr 1; congr 1
      rw [Int.add_comm c f]
    exact p1 (x1 * x1) (y2 * y2) (-(2 * (x1 * y2))) (y1 * y1) (x2 * x2) (2 * (y1 * x2))
  have hB : (x1 + y2) * (x1 + y2) + (y1 - x2) * (y1 - x2) = S - C := by
    rw [hplus x1 y2, int_sq_sub y1 x2]
    dsimp only [S, C]
    rw [Int.mul_sub]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
    have p2 : ∀ a b c d e f : Int,
        a + (b + (c + (d + (e + f)))) = a + (d + (e + (b + (f + c)))) := by
      intro a b c d e f
      rw [Int.add_comm c (d + (e + f)), Int.add_comm b (d + (e + f) + c)]
      simp only [Int.add_assoc]
      rw [Int.add_comm c b]
      congr 1; congr 1; congr 1
      rw [Int.add_comm f (b + c), Int.add_assoc b c f, Int.add_comm c f]
    exact p2 (x1 * x1) (y2 * y2) (2 * (x1 * y2)) (y1 * y1) (x2 * x2) (-(2 * (y1 * x2)))
  rw [hA, hB]
  -- Now: (g1 + gp)*S + 2*(g1 - gp)*(y1*x2 - x1*y2) = g1*(S + C) + gp*(S - C)
  have hC : 2 * (g1 - gp) * (y1 * x2 - x1 * y2) = (g1 - gp) * C := by
    dsimp only [C]
    rw [Int.mul_assoc 2 (g1 - gp), Int.mul_left_comm 2 (g1 - gp)]
  rw [hC, Int.add_mul g1 gp S, Int.sub_mul g1 gp C, Int.mul_add g1 S C, Int.mul_sub gp S C]
  simp only [Int.sub_eq_add_neg, Int.add_assoc]
  rw [Int.add_comm (gp * S) (g1 * C + -(gp * C)), Int.add_assoc (g1 * C) (-(gp * C)) (gp * S),
      Int.add_comm (-(gp * C)) (gp * S)]

/-- **EN5b Exact Qubit Kossakowski SOS Identity (arXiv:2612.00808):**
    `qubitKossakowskiQuad g1 gp gphi ... = qubitKossakowskiSOS g1 gp gphi ...` for all rationals. -/
theorem qubit_kossakowski_sos_identity (g1 gp gphi x1 y1 x2 y2 x3 y3 : RatQ) :
    eqv (qubitKossakowskiQuad g1 gp gphi x1 y1 x2 y2 x3 y3)
        (qubitKossakowskiSOS g1 gp gphi x1 y1 x2 y2 x3 y3) := by
  unfold qubitKossakowskiQuad qubitKossakowskiSOS
  refine add_eqv_add ?_ (eqv_refl _)
  -- Common denominator for (g1, gp) and common denominator for (x1, y1, x2, y2)
  let Dg : Int := g1.den * gp.den
  have hDg : 0 < Dg := Int.mul_pos g1.den_pos gp.den_pos
  let G1 : Int := g1.num * gp.den
  let Gp : Int := gp.num * g1.den
  have hg1 : eqv g1 ⟨G1, Dg, hDg⟩ := by
    unfold eqv; dsimp only [G1, Dg]
    rw [Int.mul_assoc g1.num gp.den g1.den, Int.mul_comm gp.den g1.den]
  have hgp : eqv gp ⟨Gp, Dg, hDg⟩ := by
    unfold eqv; dsimp only [Gp, Dg]
    rw [Int.mul_assoc gp.num g1.den gp.den]
  let Dv : Int := x1.den * y1.den * x2.den * y2.den
  have hDv : 0 < Dv := Int.mul_pos (Int.mul_pos (Int.mul_pos x1.den_pos y1.den_pos) x2.den_pos) y2.den_pos
  have hDv2 : 0 < Dv * Dv := Int.mul_pos hDv hDv
  let X1 : Int := x1.num * (y1.den * x2.den * y2.den)
  let Y1 : Int := y1.num * (x1.den * x2.den * y2.den)
  let X2 : Int := x2.num * (x1.den * y1.den * y2.den)
  let Y2 : Int := y2.num * (x1.den * y1.den * x2.den)
  have hx1 : eqv x1 ⟨X1, Dv, hDv⟩ := by
    unfold eqv; dsimp only [X1, Dv]
    rw [Int.mul_assoc x1.num (y1.den * x2.den * y2.den) x1.den,
        Int.mul_comm (y1.den * x2.den * y2.den) x1.den]
    congr 1
    rw [← Int.mul_assoc x1.den (y1.den * x2.den) y2.den, ← Int.mul_assoc x1.den y1.den x2.den]
  have hy1 : eqv y1 ⟨Y1, Dv, hDv⟩ := by
    unfold eqv; dsimp only [Y1, Dv]
    rw [Int.mul_assoc y1.num (x1.den * x2.den * y2.den) y1.den,
        Int.mul_comm (x1.den * x2.den * y2.den) y1.den]
    congr 1
    rw [← Int.mul_assoc y1.den (x1.den * x2.den) y2.den,
        ← Int.mul_assoc y1.den x1.den x2.den, Int.mul_comm y1.den x1.den]
  have hx2 : eqv x2 ⟨X2, Dv, hDv⟩ := by
    unfold eqv; dsimp only [X2, Dv]
    rw [Int.mul_assoc x2.num (x1.den * y1.den * y2.den) x2.den]
    congr 1
    rw [Int.mul_assoc (x1.den * y1.den) y2.den x2.den, Int.mul_comm y2.den x2.den,
        ← Int.mul_assoc (x1.den * y1.den) x2.den y2.den]
  have hy2 : eqv y2 ⟨Y2, Dv, hDv⟩ := by
    unfold eqv; dsimp only [Y2, Dv]
    rw [Int.mul_assoc y2.num (x1.den * y1.den * x2.den) y2.den]
  have h2Dg : 0 < 2 * Dg := Int.mul_pos (by decide) hDg
  have hDtot : 0 < (2 * Dg) * (Dv * Dv) := Int.mul_pos h2Dg hDv2
  have mul_raw : ∀ (a b : Int), eqv (mul ⟨a, 2 * Dg, h2Dg⟩ ⟨b, Dv * Dv, hDv2⟩)
      ⟨a * b, (2 * Dg) * (Dv * Dv), hDtot⟩ := fun _ _ => eqv_refl _
  have half_raw : ∀ a : Int, eqv (mul half ⟨a, Dg, hDg⟩) ⟨a, 2 * Dg, h2Dg⟩ := fun a => by
    unfold eqv mul half; dsimp only; simp only [Int.one_mul]
  have dbl_raw : ∀ a : Int, eqv ⟨a, Dg, hDg⟩ ⟨2 * a, 2 * Dg, h2Dg⟩ := fun a => by
    unfold eqv; dsimp only
    rw [Int.mul_left_comm a 2 Dg, Int.mul_assoc 2 a Dg]
  -- Reduce LHS to ⟨(G1+Gp)*S + 2*(G1-Gp)*(Y1*X2 - X1*Y2), Dtot⟩
  have hl1 : eqv (mul half (add g1 gp)) ⟨G1 + Gp, 2 * Dg, h2Dg⟩ :=
    eqv_trans (mul_eqv_mul (eqv_refl half) (eqv_trans (add_eqv_add hg1 hgp) (add_same_den G1 Gp Dg hDg)))
              (half_raw (G1 + Gp))
  have hS : eqv (add (add (sq x1) (sq y1)) (add (sq x2) (sq y2)))
      ⟨X1 * X1 + Y1 * Y1 + (X2 * X2 + Y2 * Y2), Dv * Dv, hDv2⟩ := by
    have p1 := eqv_trans (add_eqv_add (mul_eqv_mul hx1 hx1) (mul_eqv_mul hy1 hy1))
                         (add_same_den (X1 * X1) (Y1 * Y1) (Dv * Dv) hDv2)
    have p2 := eqv_trans (add_eqv_add (mul_eqv_mul hx2 hx2) (mul_eqv_mul hy2 hy2))
                         (add_same_den (X2 * X2) (Y2 * Y2) (Dv * Dv) hDv2)
    exact eqv_trans (add_eqv_add p1 p2) (add_same_den _ _ (Dv * Dv) hDv2)
  have hl2 : eqv (sub g1 gp) ⟨2 * (G1 - Gp), 2 * Dg, h2Dg⟩ :=
    eqv_trans (eqv_trans (sub_eqv_sub hg1 hgp) (sub_same_den G1 Gp Dg hDg)) (dbl_raw (G1 - Gp))
  have hC : eqv (sub (mul y1 x2) (mul x1 y2)) ⟨Y1 * X2 - X1 * Y2, Dv * Dv, hDv2⟩ :=
    eqv_trans (sub_eqv_sub (mul_eqv_mul hy1 hx2) (mul_eqv_mul hx1 hy2))
              (sub_same_den (Y1 * X2) (X1 * Y2) (Dv * Dv) hDv2)
  have hlhs : eqv (add (mul (mul half (add g1 gp)) (add (add (sq x1) (sq y1)) (add (sq x2) (sq y2))))
                       (mul (sub g1 gp) (sub (mul y1 x2) (mul x1 y2))))
      ⟨(G1 + Gp) * (X1 * X1 + Y1 * Y1 + (X2 * X2 + Y2 * Y2)) + 2 * (G1 - Gp) * (Y1 * X2 - X1 * Y2),
       (2 * Dg) * (Dv * Dv), hDtot⟩ :=
    eqv_trans (add_eqv_add (eqv_trans (mul_eqv_mul hl1 hS) (mul_raw _ _))
                           (eqv_trans (mul_eqv_mul hl2 hC) (mul_raw _ _)))
              (add_same_den _ _ _ hDtot)
  -- Reduce RHS to ⟨G1*((X1-Y2)^2 + (Y1+X2)^2) + Gp*((X1+Y2)^2 + (Y1-X2)^2), Dtot⟩
  have hr_g1 : eqv (mul half g1) ⟨G1, 2 * Dg, h2Dg⟩ :=
    eqv_trans (mul_eqv_mul (eqv_refl half) hg1) (half_raw G1)
  have hr_gp : eqv (mul half gp) ⟨Gp, 2 * Dg, h2Dg⟩ :=
    eqv_trans (mul_eqv_mul (eqv_refl half) hgp) (half_raw Gp)
  have hsq1 : eqv (add (sq (sub x1 y2)) (sq (add y1 x2)))
      ⟨(X1 - Y2) * (X1 - Y2) + (Y1 + X2) * (Y1 + X2), Dv * Dv, hDv2⟩ := by
    have a1 := eqv_trans (sub_eqv_sub hx1 hy2) (sub_same_den X1 Y2 Dv hDv)
    have a2 := eqv_trans (add_eqv_add hy1 hx2) (add_same_den Y1 X2 Dv hDv)
    exact eqv_trans (add_eqv_add (mul_eqv_mul a1 a1) (mul_eqv_mul a2 a2)) (add_same_den _ _ (Dv * Dv) hDv2)
  have hsq2 : eqv (add (sq (add x1 y2)) (sq (sub y1 x2)))
      ⟨(X1 + Y2) * (X1 + Y2) + (Y1 - X2) * (Y1 - X2), Dv * Dv, hDv2⟩ := by
    have a1 := eqv_trans (add_eqv_add hx1 hy2) (add_same_den X1 Y2 Dv hDv)
    have a2 := eqv_trans (sub_eqv_sub hy1 hx2) (sub_same_den Y1 X2 Dv hDv)
    exact eqv_trans (add_eqv_add (mul_eqv_mul a1 a1) (mul_eqv_mul a2 a2)) (add_same_den _ _ (Dv * Dv) hDv2)
  have hrhs : eqv (add (mul (mul half g1) (add (sq (sub x1 y2)) (sq (add y1 x2))))
                       (mul (mul half gp) (add (sq (add x1 y2)) (sq (sub y1 x2)))))
      ⟨G1 * ((X1 - Y2) * (X1 - Y2) + (Y1 + X2) * (Y1 + X2)) +
       Gp * ((X1 + Y2) * (X1 + Y2) + (Y1 - X2) * (Y1 - X2)),
       (2 * Dg) * (Dv * Dv), hDtot⟩ :=
    eqv_trans (add_eqv_add (eqv_trans (mul_eqv_mul hr_g1 hsq1) (mul_raw _ _))
                           (eqv_trans (mul_eqv_mul hr_gp hsq2) (mul_raw _ _)))
              (add_same_den _ _ _ hDtot)
  exact eqv_trans hlhs (eqv_trans (eqv_mk_of_num_eq hDtot (int_kossakowski_2block G1 Gp X1 Y1 X2 Y2)) (eqv_symm hrhs))

/-- **EN5b Physicality Soundness (arXiv:2612.00808):** Nonnegative decay/heating/dephasing rates
    `γ₁ ≥ 0, γ₊ ≥ 0, γ_φ ≥ 0` certify complete positivity (Kossakowski PSD) for all `z ∈ Q[i]³`. -/
theorem qubit_kossakowski_psd_of_rates_nonneg {g1 gp gphi : RatQ}
    (hg1 : le zero g1) (hgp : le zero gp) (hgphi : le zero gphi)
    (x1 y1 x2 y2 x3 y3 : RatQ) :
    le zero (qubitKossakowskiQuad g1 gp gphi x1 y1 x2 y2 x3 y3) := by
  have hsos : le zero (qubitKossakowskiSOS g1 gp gphi x1 y1 x2 y2 x3 y3) := by
    unfold qubitKossakowskiSOS
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by decide : le zero half) hg1)
                              (add_nonneg (sq_nonneg _) (sq_nonneg _)))
                  (mul_nonneg (mul_nonneg (by decide : le zero half) hgp)
                              (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      (mul_nonneg hgphi (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact le_trans hsos (le_of_eqv (eqv_symm (qubit_kossakowski_sos_identity g1 gp gphi x1 y1 x2 y2 x3 y3)))

/-- **EN5b Non-Heating Boundary (`γ₊ = 0`):** Zero heating rate is physical (PSD) everywhere and
    attains exact zero along the non-heating null direction `(x₁=1, y₂=1)`. -/
theorem qubit_kossakowski_nonheating_boundary {g1 gphi : RatQ}
    (hg1 : le zero g1) (hgphi : le zero gphi) :
    (∀ x1 y1 x2 y2 x3 y3, le zero (qubitKossakowskiQuad g1 zero gphi x1 y1 x2 y2 x3 y3)) ∧
    eqv (qubitKossakowskiQuad g1 zero gphi one zero zero one zero zero) zero := by
  refine ⟨fun x1 y1 x2 y2 x3 y3 => qubit_kossakowski_psd_of_rates_nonneg hg1 (le_refl zero) hgphi x1 y1 x2 y2 x3 y3, ?_⟩
  have hid := qubit_kossakowski_sos_identity g1 zero gphi one zero zero one zero zero
  have hsos0 : eqv (qubitKossakowskiSOS g1 zero gphi one zero zero one zero zero) zero := by
    unfold qubitKossakowskiSOS
    have h1 : eqv (add (sq (sub one one)) (sq (add zero zero))) zero := by decide
    have h2 : eqv (mul half zero) zero := by decide
    have h3 : eqv (add (sq zero) (sq zero)) zero := by decide
    have t1 := eqv_trans (mul_eqv_mul (eqv_refl (mul half g1)) h1) (mul_zero_eqv (mul half g1))
    have t2 := eqv_trans (mul_eqv_mul h2 (eqv_refl (add (sq (add one one)) (sq (sub zero zero)))))
                         (zero_mul_eqv (add (sq (add one one)) (sq (sub zero zero))))
    have t3 := eqv_trans (mul_eqv_mul (eqv_refl gphi) h3) (mul_zero_eqv gphi)
    exact eqv_trans (add_eqv_add (add_eqv_add t1 t2) t3)
      (eqv_trans (add_eqv_add (zero_add_eqv zero) (eqv_refl zero)) (zero_add_eqv zero))
  exact eqv_trans hid hsos0

/-- **BUG5b (Non-Physical GKSL Kossakowski Refutation):** Regression-fitted negative heating rate
    `(γ₁ = 1/5, γ₊ = -1/100, γ_φ = 2/5)` produces exact negative quadratic value `-1/50 < 0` on
    direction `(x₁ = 1, y₁ = 0, x₂ = 0, y₂ = 1, x₃ = 0, y₃ = 0)`. -/
theorem bug5b_negative_gp_refuted :
    eqv (qubitKossakowskiQuad (mkQ 1 5) (mkQ (-1) 100) (mkQ 2 5) one zero zero one zero zero)
        (mkQ (-1) 50) ∧
    lt (qubitKossakowskiQuad (mkQ 1 5) (mkQ (-1) 100) (mkQ 2 5) one zero zero one zero zero) zero := by
  decide

/-! ### Executable Gate & Compositional 5-Pillar Pipeline Certificate -/

/-- Exact certificate for an EN5 GKSL Kossakowski physicality + witness span check. -/
structure NonMarkovGKSLCert where
  g1 : RatQ
  gp : RatQ
  gphi : RatQ
  lamMin : RatQ
  lamMax : RatQ

/-- Fail-closed Boolean gate for EN5. -/
def verifyNonMarkovGKSL (c : NonMarkovGKSLCert) : Bool :=
  leB zero c.g1 && leB zero c.gp && leB zero c.gphi && leB c.lamMin c.lamMax

/-- Soundness of `verifyNonMarkovGKSL`. -/
theorem verifyNonMarkovGKSL_sound (c : NonMarkovGKSLCert) (hok : verifyNonMarkovGKSL c = true) :
    (∀ x1 y1 x2 y2 x3 y3, le zero (qubitKossakowskiQuad c.g1 c.gp c.gphi x1 y1 x2 y2 x3 y3)) ∧
    le zero (wSpan c.lamMin c.lamMax) := by
  unfold verifyNonMarkovGKSL at hok
  have h1 := Bool.and_eq_true _ _ |>.mp hok
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hg1 := (leB_iff _ _).mp h3.1
  have hgp := (leB_iff _ _).mp h3.2
  have hgphi := (leB_iff _ _).mp h2.2
  have hlam := (leB_iff _ _).mp h1.2
  exact ⟨fun x1 y1 x2 y2 x3 y3 => qubit_kossakowski_psd_of_rates_nonneg hg1 hgp hgphi x1 y1 x2 y2 x3 y3,
         (sub_nonneg_iff c.lamMax c.lamMin).mpr hlam⟩

/-- Compositional 5-pillar `EntangleCert` pipeline bundle linking EN1–EN5. -/
structure EntanglePipelineCert where
  -- EN1 (Toroidal PPT^2 + DOC Choi/PPT block)
  ad_ij : RatQ
  a_ii : RatQ
  a_jj : RatQ
  d_ii : RatQ
  d_jj : RatQ
  p_i : RatQ
  p_j : RatQ
  b_ij : RatQ
  kappa : RatQ
  -- EN2 (Werner NPT d >= 3 + 2-qubit PPT Bell ceiling)
  wernerDim : Nat
  wernerAlpha : RatQ
  wernerBeta : RatQ
  q2p0 : RatQ
  q2p1 : RatQ
  q2p2 : RatQ
  q2p3 : RatQ
  q2c : RatQ
  -- EN3, EN4, EN5
  en3 : ExtendCost.ExtendCostCert
  en4 : SyncNPA.SyncNPACert
  en5 : NonMarkovGKSLCert

/-- Fail-closed compositional 5-pillar pipeline gate. -/
def verifyEntanglePipeline (p : EntanglePipelineCert) : Bool :=
  ToroidalPPT2.verifyToroidalPPT2 p.ad_ij p.a_ii p.a_jj p.d_ii p.d_jj p.p_i p.p_j p.b_ij p.kappa &&
  NPTBoundEnt.verifyNPTBoundEnt p.wernerDim p.wernerAlpha p.wernerBeta p.q2p0 p.q2p1 p.q2p2 p.q2p3 p.q2c &&
  ExtendCost.verifyExtendCost p.en3 &&
  SyncNPA.verifySyncNPA p.en4 &&
  verifyNonMarkovGKSL p.en5

/-- **Compositional Pipeline Soundness (EN1–EN5):** Acceptance by `verifyEntanglePipeline`
    jointly certifies:
    (1) Toroidal PPT² mixing residual `L_{ij} ≥ 0` and 2×2 DOC Choi/PPT block PSD,
    (2) Valid NPT Werner state (`d ≥ 3, p(ω) > 0`) and 2-qubit PPT Bell fidelity ceiling `F ≤ 1/2`,
    (3) PPT entanglement-cost trace monotonicity & 2-extendibility fidelity cap `F ≤ 3/4`,
    (4) Tsirelson CHSH ceiling `B² ≤ 8` & threshold-mixing simplex/equivalence, and
    (5) Complete positivity (Kossakowski SOS PSD) & nonnegative witness spectral span. -/
theorem verifyEntanglePipeline_sound (p : EntanglePipelineCert)
    (hok : verifyEntanglePipeline p = true) :
    (le zero (ToroidalPPT2.toroidalResidual p.ad_ij p.p_i p.p_j p.kappa) ∧
     (∀ x y : RatQ, le zero (ToroidalPPT2.docChoiQuad2x2 p.a_ii p.a_jj p.b_ij x y))) ∧
    ((3 ≤ p.wernerDim ∧ lt zero (NPTBoundEnt.wernerSwapParam p.wernerDim p.wernerAlpha p.wernerBeta)) ∧
     le (NPTBoundEnt.twoQubitBellFidelity p.q2p0 p.q2p3 p.q2c) half) ∧
    (le p.en3.trNext p.en3.trCur ∧ le p.en3.bellFidelity (mkQ 3 4)) ∧
    (le (sq (SyncNPA.chshVal p.en4.e00 p.en4.e01 p.en4.e10 p.en4.e11)) (ofInt 8) ∧
     (lt p.en4.theta p.en4.omega ↔ lt half (SyncNPA.thresholdMix p.en4.omega p.en4.theta))) ∧
    ((∀ x1 y1 x2 y2 x3 y3, le zero (qubitKossakowskiQuad p.en5.g1 p.en5.gp p.en5.gphi x1 y1 x2 y2 x3 y3)) ∧
     le zero (wSpan p.en5.lamMin p.en5.lamMax)) := by
  unfold verifyEntanglePipeline at hok
  have h1 := Bool.and_eq_true _ _ |>.mp hok
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have h4 := Bool.and_eq_true _ _ |>.mp h3.1
  have s1 := ToroidalPPT2.verifyToroidalPPT2_sound h4.1
  have s2 := NPTBoundEnt.verifyNPTBoundEnt_sound h4.2
  have s3 := ExtendCost.verifyExtendCost_sound p.en3 h3.2
  have s4 := SyncNPA.verifySyncNPA_sound p.en4 h2.2
  have s5 := verifyNonMarkovGKSL_sound p.en5 h1.2
  exact ⟨s1, s2, ⟨s3.1, s3.2.2⟩, ⟨s4.1, s4.2.2.2⟩, s5⟩

end NonMarkovGKSL
end EntangleCert
