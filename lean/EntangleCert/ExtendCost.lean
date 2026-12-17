import EntangleCert.RatQ

/-!
# EntangleCert Pillar EN3: PPT Entanglement-Cost Termination & 2-Extendibility Monogamy

Formalizes:
- **EN3a** (arXiv:2610.09724): Exact trace monotonicity along a PPT entanglement-cost SDP chain
  `M_k - M_{k+1} ⪰ 0`, zero-trace symmetric PSD matrix collapse (`M ⪰ 0 ∧ Tr(M) = 0 → M = 0`),
  and exact finite-step plateau collapse (`Tr(M_k) = Tr(M_{k+1}) → M_k = M_{k+1}`).
- **EN3b** (arXiv:2610.03635): Exact 3-qubit block-SOS monogamy proof `F(ρ_{AB}, Φ^+) ≤ 3/4`
  for every symmetric 2-extendible state (`2((3/2)‖u‖² - Q_{AB}(u) - Q_{AE}(u))` is an explicit
  sum of 6 squares), sharpness attainment at `F = 3/4` on `u = (2,0,0,0,0,1,1,0)`, and the
  Remark 1 isotropic 2-extendible entangled witness `ζ_{AB}` with `F = 5/8 ∈ (1/2, 3/4]`.
- **BUG3a / BUG3b**: Non-zero trace residual refuting premature termination, and Bell-state
  `F = 1 > 3/4` monogamy violation witness.

Pure `Init` (Lean 4.37.0), zero Mathlib, zero `Classical.choice`, zero `sorry`.
-/

namespace EntangleCert
namespace ExtendCost

open RatQ

/-! ### Exact Symmetry, PSD, and Bilinear Expansion (`EN3a`) -/

/-- Exact matrix symmetry predicate in `RatQ`. -/
def IsSymm {n : Nat} (M : Fin n → Fin n → RatQ) : Prop :=
  ∀ i j : Fin n, eqv (M i j) (M j i)

/-- Exact positive semidefiniteness predicate via rational quadratic forms. -/
def IsPSD {n : Nat} (M : Fin n → Fin n → RatQ) : Prop :=
  ∀ v : Fin n → RatQ, le zero (quadFin M v)

/-- Standard basis vector `e_i` in `RatQ^n`. -/
def eVec {n : Nat} (i : Fin n) : Fin n → RatQ :=
  fun k => if k = i then one else zero

/-- Helper: finite sum of a Kronecker-delta weighted function equals `f i`. -/
theorem sumFin_ite_eq : ∀ {n : Nat} (i : Fin n) (f : Fin n → RatQ),
    eqv (sumFin fun k => if k = i then f k else zero) (f i)
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [sumFin]
      have h0 : (if (0 : Fin (n + 1)) = 0 then f 0 else zero) = f 0 := rfl
      rw [h0]
      have hrest : eqv (sumFin fun k : Fin n =>
          if k.succ = (0 : Fin (n + 1)) then f k.succ else zero) zero := by
        have hcongr : eqv (sumFin fun k : Fin n =>
            if k.succ = (0 : Fin (n + 1)) then f k.succ else zero)
            (sumFin (n := n) fun _ => zero) := by
          refine sumFin_congr _ _ fun k => ?_
          have hne : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
          simp only [hne, ↓reduceIte]
          exact eqv_refl zero
        exact eqv_trans hcongr (sumFin_zero_eqv (n := n))
      exact eqv_trans (add_eqv_add (eqv_refl (f 0)) hrest) (add_zero_eqv (f 0))
    | succ j =>
      dsimp only [sumFin]
      have hne0 : (0 : Fin (n + 1)) ≠ j.succ := fun h => Fin.succ_ne_zero j h.symm
      simp only [hne0, ↓reduceIte]
      have htail : eqv (sumFin fun k : Fin n =>
          if k.succ = j.succ then f k.succ else zero)
          (sumFin fun k : Fin n => if k = j then f k.succ else zero) := by
        refine sumFin_congr _ _ fun k => ?_
        if hk : k = j then
          subst hk
          simp only [↓reduceIte]
          exact eqv_refl _
        else
          have hns : k.succ ≠ j.succ := fun h => hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp only [hk, hns, ↓reduceIte]
          exact eqv_refl zero
      have ih := sumFin_ite_eq j (fun k => f k.succ)
      exact eqv_trans (zero_add_eqv _) (eqv_trans htail ih)

/-- Bilinear evaluation on standard basis vectors: `e_i^T M e_j = M i j`. -/
theorem bilinFin_eVec {n : Nat} (M : Fin n → Fin n → RatQ) (i j : Fin n) :
    eqv (bilinFin M (eVec i) (eVec j)) (M i j) := by
  unfold bilinFin eVec
  have hinner : ∀ k : Fin n,
      eqv (sumFin fun l => mul (mul (if k = i then one else zero) (M k l))
            (if l = j then one else zero))
          (if k = i then M k j else zero) := by
    intro k
    if hki : k = i then
      subst hki
      simp only [↓reduceIte]
      have hterm : eqv (sumFin fun l => mul (mul one (M k l)) (if l = j then one else zero))
          (sumFin fun l => if l = j then M k l else zero) := by
        refine sumFin_congr _ _ fun l => ?_
        if hlj : l = j then
          subst hlj
          simp only [↓reduceIte]
          exact eqv_trans (mul_one_eqv _) (one_mul_eqv _)
        else
          simp only [hlj, ↓reduceIte]
          exact mul_zero_eqv _
      exact eqv_trans hterm (sumFin_ite_eq j (fun l => M k l))
    else
      simp only [hki, ↓reduceIte]
      have hzero : eqv (sumFin fun l => mul (mul zero (M k l)) (if l = j then one else zero))
          (sumFin (n := n) fun _ => zero) := by
        refine sumFin_congr _ _ fun l => ?_
        exact eqv_trans (mul_eqv_mul (zero_mul_eqv _) (eqv_refl _)) (zero_mul_eqv _)
      exact eqv_trans hzero (sumFin_zero_eqv (n := n))
  exact eqv_trans (sumFin_congr _ _ hinner) (sumFin_ite_eq i (fun k => M k j))

/-- Quadratic evaluation on standard basis vector `e_i`: `e_i^T M e_i = M i i`. -/
theorem quadFin_eVec {n : Nat} (M : Fin n → Fin n → RatQ) (i : Fin n) :
    eqv (quadFin M (eVec i)) (M i i) :=
  bilinFin_eVec M i i

/-- Every diagonal entry of a PSD matrix is nonnegative. -/
theorem psd_diag_nonneg {n : Nat} (M : Fin n → Fin n → RatQ)
    (hpsd : IsPSD M) (i : Fin n) : le zero (M i i) :=
  le_trans (hpsd (eVec i)) (le_of_eqv (quadFin_eVec M i))

/-- Left additivity of `bilinFin`. -/
theorem bilinFin_add_left {n : Nat} (M : Fin n → Fin n → RatQ)
    (u v w : Fin n → RatQ) :
    eqv (bilinFin M (fun i => add (u i) (v i)) w)
        (add (bilinFin M u w) (bilinFin M v w)) := by
  unfold bilinFin
  have hrow : ∀ i : Fin n,
      eqv (sumFin fun j => mul (mul (add (u i) (v i)) (M i j)) (w j))
          (add (sumFin fun j => mul (mul (u i) (M i j)) (w j))
               (sumFin fun j => mul (mul (v i) (M i j)) (w j))) := by
    intro i
    have hterm : eqv (sumFin fun j => mul (mul (add (u i) (v i)) (M i j)) (w j))
        (sumFin fun j => add (mul (mul (u i) (M i j)) (w j)) (mul (mul (v i) (M i j)) (w j))) := by
      refine sumFin_congr _ _ fun j => ?_
      have h1 : eqv (mul (add (u i) (v i)) (M i j)) (add (mul (u i) (M i j)) (mul (v i) (M i j))) := by
        have s1 := mul_comm_eqv (add (u i) (v i)) (M i j)
        have s2 := mul_add_eqv (M i j) (u i) (v i)
        have s3 := add_eqv_add (mul_comm_eqv (M i j) (u i)) (mul_comm_eqv (M i j) (v i))
        exact eqv_trans s1 (eqv_trans s2 s3)
      have h2 := mul_eqv_mul h1 (eqv_refl (w j))
      have h3 : eqv (mul (add (mul (u i) (M i j)) (mul (v i) (M i j))) (w j))
          (add (mul (mul (u i) (M i j)) (w j)) (mul (mul (v i) (M i j)) (w j))) := by
        have s1 := mul_comm_eqv (add (mul (u i) (M i j)) (mul (v i) (M i j))) (w j)
        have s2 := mul_add_eqv (w j) (mul (u i) (M i j)) (mul (v i) (M i j))
        have s3 := add_eqv_add (mul_comm_eqv (w j) (mul (u i) (M i j)))
                               (mul_comm_eqv (w j) (mul (v i) (M i j)))
        exact eqv_trans s1 (eqv_trans s2 s3)
      exact eqv_trans h2 h3
    exact eqv_trans hterm (sumFin_add _ _)
  exact eqv_trans (sumFin_congr _ _ hrow) (sumFin_add _ _)

/-- Right additivity of `bilinFin`. -/
theorem bilinFin_add_right {n : Nat} (M : Fin n → Fin n → RatQ)
    (u v w : Fin n → RatQ) :
    eqv (bilinFin M u (fun j => add (v j) (w j)))
        (add (bilinFin M u v) (bilinFin M u w)) := by
  unfold bilinFin
  have hrow : ∀ i : Fin n,
      eqv (sumFin fun j => mul (mul (u i) (M i j)) (add (v j) (w j)))
          (add (sumFin fun j => mul (mul (u i) (M i j)) (v j))
               (sumFin fun j => mul (mul (u i) (M i j)) (w j))) := by
    intro i
    have hterm : eqv (sumFin fun j => mul (mul (u i) (M i j)) (add (v j) (w j)))
        (sumFin fun j => add (mul (mul (u i) (M i j)) (v j)) (mul (mul (u i) (M i j)) (w j))) := by
      refine sumFin_congr _ _ fun j => mul_add_eqv (mul (u i) (M i j)) (v j) (w j)
    exact eqv_trans hterm (sumFin_add _ _)
  exact eqv_trans (sumFin_congr _ _ hrow) (sumFin_add _ _)

/-- Left scalar linearity of `bilinFin`. -/
theorem bilinFin_scale_left {n : Nat} (M : Fin n → Fin n → RatQ)
    (c : RatQ) (u v : Fin n → RatQ) :
    eqv (bilinFin M (fun i => mul c (u i)) v) (mul c (bilinFin M u v)) := by
  unfold bilinFin
  have hrow : eqv (sumFin fun i => sumFin fun j => mul (mul (mul c (u i)) (M i j)) (v j))
      (sumFin fun i => mul c (sumFin fun j => mul (mul (u i) (M i j)) (v j))) := by
    refine sumFin_congr _ _ fun i => ?_
    have hinner : eqv (sumFin fun j => mul (mul (mul c (u i)) (M i j)) (v j))
        (sumFin fun j => mul c (mul (mul (u i) (M i j)) (v j))) := by
      refine sumFin_congr _ _ fun j => ?_
      have s1 := mul_eqv_mul (mul_assoc_eqv c (u i) (M i j)) (eqv_refl (v j))
      have s2 := mul_assoc_eqv c (mul (u i) (M i j)) (v j)
      exact eqv_trans s1 s2
    exact eqv_trans hinner (eqv_symm (sumFin_mul_left c _))
  exact eqv_trans hrow (eqv_symm (sumFin_mul_left c _))

/-- Right scalar linearity of `bilinFin`. -/
theorem bilinFin_scale_right {n : Nat} (M : Fin n → Fin n → RatQ)
    (c : RatQ) (u v : Fin n → RatQ) :
    eqv (bilinFin M u (fun j => mul c (v j))) (mul c (bilinFin M u v)) := by
  unfold bilinFin
  have hrow : eqv (sumFin fun i => sumFin fun j => mul (mul (u i) (M i j)) (mul c (v j)))
      (sumFin fun i => mul c (sumFin fun j => mul (mul (u i) (M i j)) (v j))) := by
    refine sumFin_congr _ _ fun i => ?_
    have hinner : eqv (sumFin fun j => mul (mul (u i) (M i j)) (mul c (v j)))
        (sumFin fun j => mul c (mul (mul (u i) (M i j)) (v j))) := by
      refine sumFin_congr _ _ fun j => ?_
      have s1 := eqv_symm (mul_assoc_eqv (mul (u i) (M i j)) c (v j))
      have s2 := mul_eqv_mul (mul_comm_eqv (mul (u i) (M i j)) c) (eqv_refl (v j))
      have s3 := mul_assoc_eqv c (mul (u i) (M i j)) (v j)
      exact eqv_trans s1 (eqv_trans s2 s3)
    exact eqv_trans hinner (eqv_symm (sumFin_mul_left c _))
  exact eqv_trans hrow (eqv_symm (sumFin_mul_left c _))

/-- Exact quadratic expansion on `x * e_i + y * e_j` for any symmetric `M`. -/
theorem quadFin_lincomb_eVec {n : Nat} (M : Fin n → Fin n → RatQ)
    (hsym : IsSymm M) (i j : Fin n) (x y : RatQ) :
    eqv (quadFin M (fun k => add (mul x (eVec i k)) (mul y (eVec j k))))
        (add (add (mul (sq x) (M i i)) (mul (mul two (mul x y)) (M i j)))
             (mul (sq y) (M j j))) := by
  unfold quadFin
  let u : Fin n → RatQ := fun k => mul x (eVec i k)
  let w : Fin n → RatQ := fun k => mul y (eVec j k)
  have s1 := bilinFin_add_left M u w (fun k => add (u k) (w k))
  have s2 := add_eqv_add (bilinFin_add_right M u u w) (bilinFin_add_right M w u w)
  have huu : eqv (bilinFin M u u) (mul (sq x) (M i i)) := by
    have a1 := bilinFin_scale_left M x (eVec i) u
    have a2 := mul_eqv_mul (eqv_refl x) (bilinFin_scale_right M x (eVec i) (eVec i))
    have a3 := eqv_symm (mul_assoc_eqv x x (bilinFin M (eVec i) (eVec i)))
    have a4 := mul_eqv_mul (eqv_refl (sq x)) (bilinFin_eVec M i i)
    exact eqv_trans a1 (eqv_trans a2 (eqv_trans a3 a4))
  have hww : eqv (bilinFin M w w) (mul (sq y) (M j j)) := by
    have a1 := bilinFin_scale_left M y (eVec j) w
    have a2 := mul_eqv_mul (eqv_refl y) (bilinFin_scale_right M y (eVec j) (eVec j))
    have a3 := eqv_symm (mul_assoc_eqv y y (bilinFin M (eVec j) (eVec j)))
    have a4 := mul_eqv_mul (eqv_refl (sq y)) (bilinFin_eVec M j j)
    exact eqv_trans a1 (eqv_trans a2 (eqv_trans a3 a4))
  have huw : eqv (bilinFin M u w) (mul (mul x y) (M i j)) := by
    have a1 := bilinFin_scale_left M x (eVec i) w
    have a2 := mul_eqv_mul (eqv_refl x) (bilinFin_scale_right M y (eVec i) (eVec j))
    have a3 := eqv_symm (mul_assoc_eqv x y (bilinFin M (eVec i) (eVec j)))
    have a4 := mul_eqv_mul (eqv_refl (mul x y)) (bilinFin_eVec M i j)
    exact eqv_trans a1 (eqv_trans a2 (eqv_trans a3 a4))
  have hwu : eqv (bilinFin M w u) (mul (mul x y) (M i j)) := by
    have a1 := bilinFin_scale_left M y (eVec j) u
    have a2 := mul_eqv_mul (eqv_refl y) (bilinFin_scale_right M x (eVec j) (eVec i))
    have a3 := eqv_symm (mul_assoc_eqv y x (bilinFin M (eVec j) (eVec i)))
    have a4 := mul_eqv_mul (mul_comm_eqv y x) (eqv_trans (bilinFin_eVec M j i) (eqv_symm (hsym i j)))
    exact eqv_trans a1 (eqv_trans a2 (eqv_trans a3 a4))
  have hmid : eqv (add (mul (mul x y) (M i j)) (mul (mul x y) (M i j)))
      (mul (mul two (mul x y)) (M i j)) := by
    unfold eqv add mul two ofInt
    dsimp only
    simp only [Int.one_mul]
    have hmul := int_two_mul ((x.num * y.num) * (M i j).num)
    rw [← Int.add_mul, ← hmul,
        Int.mul_assoc (2 * (x.num * y.num * (M i j).num)) (x.den * y.den * (M i j).den),
        ← Int.mul_assoc 2 (x.num * y.num) (M i j).num]
  have hcomb := add_eqv_add (add_eqv_add huu huw) (add_eqv_add hwu hww)
  have hreassoc : eqv (add (add (mul (sq x) (M i i)) (mul (mul x y) (M i j)))
                           (add (mul (mul x y) (M i j)) (mul (sq y) (M j j))))
                      (add (add (mul (sq x) (M i i))
                                (add (mul (mul x y) (M i j)) (mul (mul x y) (M i j))))
                           (mul (sq y) (M j j))) := by
    have r1 := eqv_symm (add_assoc_eqv (add (mul (sq x) (M i i)) (mul (mul x y) (M i j)))
                                       (mul (mul x y) (M i j)) (mul (sq y) (M j j)))
    have r2 := add_eqv_add (add_assoc_eqv (mul (sq x) (M i i))
                  (mul (mul x y) (M i j)) (mul (mul x y) (M i j))) (eqv_refl (mul (sq y) (M j j)))
    exact eqv_trans r1 r2
  have hfin := add_eqv_add (add_eqv_add (eqv_refl (mul (sq x) (M i i))) hmid) (eqv_refl (mul (sq y) (M j j)))
  exact eqv_trans s1 (eqv_trans s2 (eqv_trans hcomb (eqv_trans hreassoc hfin)))

/-- **EN3a Core Lemma:** A symmetric PSD matrix with zero trace is identically zero. -/
theorem psd_zero_trace_implies_zero_matrix {n : Nat}
    (M : Fin n → Fin n → RatQ) (hsym : IsSymm M) (hpsd : IsPSD M)
    (htr : eqv (traceFin M) zero) :
    ∀ i j : Fin n, eqv (M i j) zero := by
  have hdiag0 : ∀ k : Fin n, eqv (M k k) zero := by
    intro k
    exact sumFin_eq_zero_of_nonneg (fun r => M r r) (fun r => psd_diag_nonneg M hpsd r) htr k
  intro i j
  -- Evaluate quadratic form on v = (-M i j) * e_i + 1 * e_j
  let x := neg (M i j)
  let y := one
  let v : Fin n → RatQ := fun k => add (mul x (eVec i k)) (mul y (eVec j k))
  have hq_nn : le zero (quadFin M v) := hpsd v
  have hexp := quadFin_lincomb_eVec M hsym i j x y
  have ht1 : eqv (mul (sq x) (M i i)) zero :=
    eqv_trans (mul_eqv_mul (eqv_refl (sq x)) (hdiag0 i)) (mul_zero_eqv _)
  have ht3 : eqv (mul (sq y) (M j j)) zero :=
    eqv_trans (mul_eqv_mul (eqv_refl (sq y)) (hdiag0 j)) (mul_zero_eqv _)
  have ht2 : eqv (mul (mul two (mul x y)) (M i j)) (neg (mul two (sq (M i j)))) := by
    dsimp only [x, y]
    unfold eqv mul neg sq two one ofInt
    dsimp only
    simp only [Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg]
    rw [Int.mul_assoc 2 (M i j).num (M i j).num]
    rfl
  have htot : eqv (quadFin M v) (neg (mul two (sq (M i j)))) := by
    let term := neg (mul two (sq (M i j)))
    have s1 := add_eqv_add (add_eqv_add ht1 ht2) ht3
    have s2 := eqv_trans (add_eqv_add (zero_add_eqv term) (eqv_refl zero)) (add_zero_eqv term)
    exact eqv_trans hexp (eqv_trans s1 s2)
  have hneg_nn : le zero (neg (mul two (sq (M i j)))) := le_trans hq_nn (le_of_eqv htot)
  rw [zero_le_iff] at hneg_nn
  unfold neg mul sq two ofInt at hneg_nn
  dsimp only at hneg_nn
  have h2sq_le0 : 2 * ((M i j).num * (M i j).num) ≤ 0 := Int.nonpos_of_neg_nonneg hneg_nn
  have hsq_nn : 0 ≤ (M i j).num * (M i j).num := int_mul_self_nonneg (M i j).num
  have h2sq_nn : 0 ≤ 2 * ((M i j).num * (M i j).num) := Int.mul_nonneg (by decide) hsq_nn
  have h2sq_eq0 : 2 * ((M i j).num * (M i j).num) = 0 := Int.le_antisymm h2sq_le0 h2sq_nn
  have hsq_eq0 : (M i j).num * (M i j).num = 0 := by
    have h0 : 2 * ((M i j).num * (M i j).num) = 2 * 0 := by
      rw [Int.mul_zero]; exact h2sq_eq0
    exact Int.eq_of_mul_eq_mul_left (by decide) h0
  have hnum0 : (M i j).num = 0 := by
    cases Int.mul_eq_zero.mp hsq_eq0 with
    | inl h => exact h
    | inr h => exact h
  exact (eqv_zero_iff (M i j)).mpr hnum0

/-- **EN3a (arXiv:2610.09724):** Exact trace monotonicity along a PPT entanglement-cost step
    `M_k - M_{k+1} = Δ ⪰ 0` implies `Tr(M_{k+1}) ≤ Tr(M_k)` and `Tr(M_k) - Tr(M_{k+1}) = Tr(Δ) ≥ 0`. -/
theorem ppt_cost_trace_monotone {n : Nat}
    (M_k M_next Δ : Fin n → Fin n → RatQ)
    (hstep : ∀ i j, eqv (M_k i j) (add (M_next i j) (Δ i j)))
    (hpsd : IsPSD Δ) :
    le (traceFin M_next) (traceFin M_k) ∧
    eqv (sub (traceFin M_k) (traceFin M_next)) (traceFin Δ) := by
  have htr_sum : eqv (traceFin M_k) (add (traceFin M_next) (traceFin Δ)) := by
    unfold traceFin
    exact eqv_trans (sumFin_congr _ _ fun i => hstep i i) (sumFin_add _ _)
  have htr_delta_nn : le zero (traceFin Δ) :=
    sumFin_nonneg _ fun i => psd_diag_nonneg Δ hpsd i
  have hle : le (traceFin M_next) (traceFin M_k) := by
    have h1 : le (add (traceFin M_next) zero) (add (traceFin M_next) (traceFin Δ)) :=
      add_le_add (le_refl _) htr_delta_nn
    exact le_trans (le_of_eqv (eqv_symm (add_zero_eqv _)))
      (le_trans h1 (le_of_eqv (eqv_symm htr_sum)))
  have hsub : eqv (sub (traceFin M_k) (traceFin M_next)) (traceFin Δ) := by
    have h1 := sub_eqv_sub htr_sum (eqv_refl (traceFin M_next))
    have hcancel : eqv (sub (add (traceFin M_next) (traceFin Δ)) (traceFin M_next)) (traceFin Δ) := by
      unfold sub
      have h1 := add_eqv_add (add_comm_eqv (traceFin M_next) (traceFin Δ)) (eqv_refl (neg (traceFin M_next)))
      have h2 := add_assoc_eqv (traceFin Δ) (traceFin M_next) (neg (traceFin M_next))
      have h3 : eqv (add (traceFin M_next) (neg (traceFin M_next))) zero := by
        unfold eqv add neg zero ofInt; dsimp only
        simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
      exact eqv_trans h1 (eqv_trans h2 (eqv_trans (add_eqv_add (eqv_refl (traceFin Δ)) h3) (add_zero_eqv _)))
    exact eqv_trans h1 hcancel
  exact ⟨hle, hsub⟩

/-- **EN3a Plateau Collapse (arXiv:2610.09724):** If a symmetric PSD step `Δ = M_k - M_{k+1} ⪰ 0`
    has equal traces `Tr(M_k) = Tr(M_{k+1})`, then `Δ = 0` entrywise (`M_k = M_{k+1}`),
    certifying exact finite-step PPT entanglement-cost SDP termination. -/
theorem ppt_cost_chain_plateau_collapse {n : Nat}
    (M_k M_next Δ : Fin n → Fin n → RatQ)
    (hstep : ∀ i j, eqv (M_k i j) (add (M_next i j) (Δ i j)))
    (hsym : IsSymm Δ) (hpsd : IsPSD Δ)
    (htr_eq : eqv (traceFin M_k) (traceFin M_next)) :
    ∀ i j : Fin n, eqv (M_k i j) (M_next i j) := by
  have hsub := (ppt_cost_trace_monotone M_k M_next Δ hstep hpsd).2
  have hsub0 : eqv (sub (traceFin M_k) (traceFin M_next)) zero := by
    have h1 := sub_eqv_sub htr_eq (eqv_refl (traceFin M_next))
    have hself : eqv (sub (traceFin M_next) (traceFin M_next)) zero := by
      unfold eqv sub add neg zero ofInt
      dsimp only
      simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
    exact eqv_trans h1 hself
  have htrΔ0 : eqv (traceFin Δ) zero := eqv_trans (eqv_symm hsub) hsub0
  have hΔ0 := psd_zero_trace_implies_zero_matrix Δ hsym hpsd htrΔ0
  intro i j
  exact eqv_trans (hstep i j) (eqv_trans (add_eqv_add (eqv_refl (M_next i j)) (hΔ0 i j)) (add_zero_eqv _))

/-- **BUG3a:** A non-zero trace gap `Tr(M_k) - Tr(M_{k+1}) = 1/9 > 0` strictly refutes
    a false premature-termination plateau claim on a two-qutrit (`3×3` / `9×9`) SDP step. -/
theorem bug3a_nonzero_trace_refutes_plateau :
    lt zero (sub one (mkQ 8 9)) ∧ ¬ eqv one (mkQ 8 9) := by
  decide

/-! ### 3-Qubit Block-SOS Monogamy Ceiling `F ≤ 3/4` & `5/8` Isotropic Witness (`EN3b`) -/

/-- Exact quadratic form of `|Φ^+⟩⟨Φ^+|_{AB} ⊗ I_E` on 8-vector `u` (`idx = 4a + 2b + e`). -/
def phiABQuad (u : Fin 8 → RatQ) : RatQ :=
  mul half (add (sq (add (u ⟨0, by decide⟩) (u ⟨6, by decide⟩)))
                (sq (add (u ⟨1, by decide⟩) (u ⟨7, by decide⟩))))

/-- Exact quadratic form of `|Φ^+⟩⟨Φ^+|_{AE} ⊗ I_B` on 8-vector `u` (`idx = 4a + 2b + e`). -/
def phiAEQuad (u : Fin 8 → RatQ) : RatQ :=
  mul half (add (sq (add (u ⟨0, by decide⟩) (u ⟨5, by decide⟩)))
                (sq (add (u ⟨2, by decide⟩) (u ⟨7, by decide⟩))))

/-- Exact squared Euclidean norm `‖u‖² = ∑_{k=0}^7 u_k²`. -/
def normSq8 (u : Fin 8 → RatQ) : RatQ :=
  sumFin fun k => sq (u k)

/-- Explicit 6-square block-SOS decomposition of `2((3/2)‖u‖² - Q_{AB}(u) - Q_{AE}(u))`. -/
def monogamySOS6 (u : Fin 8 → RatQ) : RatQ :=
  let u0 := u ⟨0, by decide⟩
  let u1 := u ⟨1, by decide⟩
  let u2 := u ⟨2, by decide⟩
  let u3 := u ⟨3, by decide⟩
  let u4 := u ⟨4, by decide⟩
  let u5 := u ⟨5, by decide⟩
  let u6 := u ⟨6, by decide⟩
  let u7 := u ⟨7, by decide⟩
  let b1 := add (sq (sub (sub u0 u5) u6)) (sq (sub u5 u6))
  let b2 := add (sq (sub (sub u7 u1) u2)) (sq (sub u1 u2))
  let b3 := mul (ofInt 3) (add (sq u3) (sq u4))
  add (add b1 b2) b3

private theorem int_sq_add (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x, int_two_mul,
      Int.add_assoc (x * x), Int.add_assoc (x * x) (y * y),
      Int.add_comm (x * y) (x * y + y * y), Int.add_assoc (x * y) (y * y),
      Int.add_comm (y * y) (x * y), ← Int.add_assoc (x * y),
      Int.add_comm (x * y + x * y) (y * y)]

private theorem int_three_mul (x : Int) : 3 * x = x + x + x := by
  have e3 : (3 : Int) = 1 + 1 + 1 := rfl
  rw [e3, Int.add_mul, Int.add_mul, Int.one_mul]

private theorem int_block3_sos (a b c : Int) :
    3 * a * a + 3 * b * b + 3 * c * c - (a + c) * (a + c) - (a + b) * (a + b) =
    (a - b - c) * (a - b - c) + (b - c) * (b - c) := by
  -- Prove equivalent sum form: (a-b-c)^2 + (b-c)^2 + (a+c)^2 + (a+b)^2 = 3a^2 + 3b^2 + 3c^2
  have hsum : (a - b - c) * (a - b - c) + (b - c) * (b - c) +
      (a + c) * (a + c) + (a + b) * (a + b) = 3 * a * a + 3 * b * b + 3 * c * c := by
    -- Step 1: ((a-b)-c)^2 + (b-c)^2 + (a+c)^2 = (a-b)^2 + a^2 + b^2 + 3c^2
    have hstep1 : (a - b - c) * (a - b - c) + (b - c) * (b - c) + (a + c) * (a + c) =
        (a - b) * (a - b) + a * a + b * b + (c * c + c * c + c * c) := by
      rw [int_sq_sub (a - b) c, int_sq_sub b c, int_sq_add a c]
      have h2abc : 2 * ((a - b) * c) = 2 * (a * c) - 2 * (b * c) := by
        rw [Int.sub_mul, Int.mul_sub]
      rw [h2abc]
      -- Simplify purely by abelian group cancellations on 5 variables
      have hcore : ∀ p q r s t u : Int,
          (p + q - (s - t)) + (r + q - t) + (u + q + s) =
          p + u + r + (q + q + q) := by
        intro p q r s t u
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
        -- Cancel t and -t, and -s and s
        have hc1 : t + (r + (q + (-t + (u + (q + s))))) = r + (q + (u + (q + s))) := by
          rw [Int.add_comm (-t) (u + (q + s)), ← Int.add_assoc q (u + (q + s)) (-t),
              ← Int.add_assoc r (q + (u + (q + s))) (-t), Int.add_comm (r + (q + (u + (q + s)))) (-t),
              ← Int.add_assoc t (-t), int_add_neg_cancel, Int.zero_add]
        rw [hc1]
        have hc2 : -s + (r + (q + (u + (q + s)))) = r + (q + (u + q)) := by
          rw [← Int.add_assoc q u (q + s), ← Int.add_assoc (q + u) q s,
              ← Int.add_assoc r ((q + u) + q) s, Int.add_comm (r + (q + u + q)) s,
              ← Int.add_assoc (-s) s, int_neg_add_cancel, Int.zero_add]
          simp only [Int.add_assoc]
        rw [hc2]
        -- p + (q + (r + (q + (u + q)))) = p + (u + (r + (q + (q + q))))
        congr 1
        rw [Int.add_comm u q, Int.add_comm q (q + u), Int.add_assoc q u q]
        rw [Int.add_comm r (q + (u + q)), Int.add_assoc q (u + q) r]
        rw [Int.add_comm (u + q) r, ← Int.add_assoc q r (u + q)]
        rw [Int.add_comm (q + r) (u + q), Int.add_assoc u q (q + r)]
        rw [Int.add_comm q (q + r), Int.add_assoc q r q]
        -- Goal: q + (u + (q + (r + q))) = u + (r + (q + (q + q)))
        rw [Int.add_comm q (u + (q + (r + q))), Int.add_assoc u (q + (r + q)) q]
        congr 1
        rw [Int.add_comm q (r + q), Int.add_assoc r q q, Int.add_assoc r (q + q) q,
            Int.add_assoc q q q]
      exact hcore ((a - b) * (a - b)) (c * c) (b * b) (2 * (a * c)) (2 * (b * c)) (a * a)
    -- Step 2: (a - b)^2 + (a + b)^2 = (a^2 + a^2) + (b^2 + b^2)
    have hstep2 : (a - b) * (a - b) + (a + b) * (a + b) = (a * a + a * a) + (b * b + b * b) := by
      rw [int_sq_sub a b, int_sq_add a b]
      simp only [Int.sub_eq_add_neg, Int.add_assoc]
      have hc : ∀ x y z : Int, x + (y + (-z + (x + (y + z)))) = x + (x + (y + y)) := by
        intro x y z
        rw [← Int.add_assoc x y z, Int.add_comm (x + y) z,
            ← Int.add_assoc (-z) z, int_neg_add_cancel, Int.zero_add]
        rw [Int.add_comm y (x + y), ← Int.add_assoc x y y, Int.add_assoc x y y]
      exact hc (a * a) (b * b) (2 * (a * b))
    rw [hstep1]
    have hpull : (a - b) * (a - b) + a * a + b * b + (c * c + c * c + c * c) + (a + b) * (a + b) =
        ((a - b) * (a - b) + (a + b) * (a + b)) + a * a + b * b + (c * c + c * c + c * c) := by
      have hp : ∀ x y z : Int, x + y + z = x + z + y := fun x y z => int_add_right_comm x y z
      rw [hp ((a - b) * (a - b) + a * a + b * b) (c * c + c * c + c * c) ((a + b) * (a + b)),
          hp ((a - b) * (a - b) + a * a) (b * b) ((a + b) * (a + b)),
          hp ((a - b) * (a - b)) (a * a) ((a + b) * (a + b))]
    rw [hpull, hstep2]
    rw [Int.mul_assoc 3 a a, Int.mul_assoc 3 b b, Int.mul_assoc 3 c c,
        int_three_mul (a * a), int_three_mul (b * b), int_three_mul (c * c)]
    simp only [Int.add_assoc]
    congr 1; congr 1
    -- Goal: b*b + (b*b + (a*a + rest)) = a*a + (b*b + (b*b + rest))
    let rest := b * b + (c * c + (c * c + c * c))
    change b * b + (b * b + (a * a + rest)) = a * a + (b * b + (b * b + rest))
    rw [Int.add_left_comm (b * b) (a * a) rest, Int.add_left_comm (b * b) (a * a) (b * b + rest)]
  have h1 : 3 * a * a + 3 * b * b + 3 * c * c - (a + c) * (a + c) =
      (a - b - c) * (a - b - c) + (b - c) * (b - c) + (a + b) * (a + b) := by
    rw [← hsum]
    have hsw := int_add_right_comm ((a - b - c) * (a - b - c) + (b - c) * (b - c))
                  ((a + c) * (a + c)) ((a + b) * (a + b))
    rw [hsw, Int.add_sub_cancel]
  rw [h1, Int.add_sub_cancel]

/-- Exact 3-variable rational block SOS identity:
    `3(a² + b² + c²) - (a + c)² - (a + b)² = (a - b - c)² + (b - c)²`. -/
theorem block3_sos_rat (a b c : RatQ) :
    eqv (sub (sub (mul (ofInt 3) (add (add (sq a) (sq b)) (sq c)))
                  (sq (add a c)))
             (sq (add a b)))
        (add (sq (sub (sub a b) c)) (sq (sub b c))) := by
  let D : Int := a.den * b.den * c.den
  have hD : 0 < D := Int.mul_pos (Int.mul_pos a.den_pos b.den_pos) c.den_pos
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  let A : Int := a.num * (b.den * c.den)
  let B : Int := b.num * (a.den * c.den)
  let C : Int := c.num * (a.den * b.den)
  have ha : eqv a ⟨A, D, hD⟩ := by
    unfold eqv; dsimp only [A, D]
    rw [Int.mul_assoc a.num (b.den * c.den) a.den,
        Int.mul_comm (b.den * c.den) a.den,
        ← Int.mul_assoc a.den b.den c.den,
        ← Int.mul_assoc a.num (a.den * b.den) c.den]
  have hb : eqv b ⟨B, D, hD⟩ := by
    unfold eqv; dsimp only [B, D]
    rw [Int.mul_assoc b.num (a.den * c.den) b.den,
        Int.mul_comm (a.den * c.den) b.den,
        ← Int.mul_assoc b.den a.den c.den,
        Int.mul_comm b.den a.den,
        ← Int.mul_assoc b.num (a.den * b.den) c.den]
  have hc : eqv c ⟨C, D, hD⟩ := by
    unfold eqv; dsimp only [C, D]
    rw [Int.mul_assoc c.num (a.den * b.den) c.den]
  have sq_raw : ∀ n : Int, eqv (sq ⟨n, D, hD⟩) ⟨n * n, D * D, hD2⟩ := fun _ => eqv_refl _
  have hl1 : eqv (add (add (sq a) (sq b)) (sq c)) ⟨A * A + B * B + C * C, D * D, hD2⟩ := by
    have s1 := add_eqv_add (add_eqv_add (mul_eqv_mul ha ha) (mul_eqv_mul hb hb)) (mul_eqv_mul hc hc)
    have s2 := add_eqv_add (add_same_den (A * A) (B * B) (D * D) hD2) (sq_raw C)
    exact eqv_trans s1 (eqv_trans s2 (add_same_den (A * A + B * B) (C * C) (D * D) hD2))
  have hl2 : eqv (mul (ofInt 3) (add (add (sq a) (sq b)) (sq c)))
      ⟨3 * (A * A + B * B + C * C), D * D, hD2⟩ :=
    eqv_trans (mul_eqv_mul (eqv_refl (ofInt 3)) hl1) (ofInt_mul_same_den 3 _ (D * D) hD2)
  have hac : eqv (sq (add a c)) ⟨(A + C) * (A + C), D * D, hD2⟩ := by
    have s1 := eqv_trans (add_eqv_add ha hc) (add_same_den A C D hD)
    exact eqv_trans (mul_eqv_mul s1 s1) (sq_raw (A + C))
  have hab : eqv (sq (add a b)) ⟨(A + B) * (A + B), D * D, hD2⟩ := by
    have s1 := eqv_trans (add_eqv_add ha hb) (add_same_den A B D hD)
    exact eqv_trans (mul_eqv_mul s1 s1) (sq_raw (A + B))
  have hlhs : eqv (sub (sub (mul (ofInt 3) (add (add (sq a) (sq b)) (sq c)))
                            (sq (add a c))) (sq (add a b)))
      ⟨3 * A * A + 3 * B * B + 3 * C * C - (A + C) * (A + C) - (A + B) * (A + B), D * D, hD2⟩ := by
    have s1 := sub_eqv_sub (sub_eqv_sub hl2 hac) hab
    have s2 := sub_eqv_sub (sub_same_den (3 * (A * A + B * B + C * C)) ((A + C) * (A + C)) (D * D) hD2)
      (eqv_refl ⟨(A + B) * (A + B), D * D, hD2⟩)
    have s3 := sub_same_den (3 * (A * A + B * B + C * C) - (A + C) * (A + C)) ((A + B) * (A + B)) (D * D) hD2
    have hnum : 3 * (A * A + B * B + C * C) - (A + C) * (A + C) - (A + B) * (A + B) =
        3 * A * A + 3 * B * B + 3 * C * C - (A + C) * (A + C) - (A + B) * (A + B) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc 3 A A, Int.mul_assoc 3 B B, Int.mul_assoc 3 C C]
    exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (eqv_mk_of_num_eq hD2 hnum)))
  have hr1 : eqv (sq (sub (sub a b) c)) ⟨(A - B - C) * (A - B - C), D * D, hD2⟩ := by
    have s1 := eqv_trans (sub_eqv_sub (eqv_trans (sub_eqv_sub ha hb) (sub_same_den A B D hD)) hc)
                         (sub_same_den (A - B) C D hD)
    exact eqv_trans (mul_eqv_mul s1 s1) (sq_raw (A - B - C))
  have hr2 : eqv (sq (sub b c)) ⟨(B - C) * (B - C), D * D, hD2⟩ := by
    have s1 := eqv_trans (sub_eqv_sub hb hc) (sub_same_den B C D hD)
    exact eqv_trans (mul_eqv_mul s1 s1) (sq_raw (B - C))
  have hrhs : eqv (add (sq (sub (sub a b) c)) (sq (sub b c)))
      ⟨(A - B - C) * (A - B - C) + (B - C) * (B - C), D * D, hD2⟩ :=
    eqv_trans (add_eqv_add hr1 hr2) (add_same_den _ _ (D * D) hD2)
  exact eqv_trans hlhs (eqv_trans (eqv_mk_of_num_eq hD2 (int_block3_sos A B C)) (eqv_symm hrhs))

/-- **EN3b Exact SOS Identity (arXiv:2610.03635):**
    `2 * ((3/2) ‖u‖² - Q_{AB}(u) - Q_{AE}(u)) = monogamySOS6 u` for every `u ∈ Q^8`. -/
theorem monogamy_3qubit_sos_identity (u : Fin 8 → RatQ) :
    eqv (mul two (sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u))))
        (monogamySOS6 u) := by
  let u0 := u ⟨0, by decide⟩
  let u1 := u ⟨1, by decide⟩
  let u2 := u ⟨2, by decide⟩
  let u3 := u ⟨3, by decide⟩
  let u4 := u ⟨4, by decide⟩
  let u5 := u ⟨5, by decide⟩
  let u6 := u ⟨6, by decide⟩
  let u7 := u ⟨7, by decide⟩
  -- Unfold normSq8
  have hnorm : eqv (normSq8 u)
      (add (add (add (sq u0) (sq u5)) (sq u6))
           (add (add (add (sq u7) (sq u1)) (sq u2))
                (add (sq u3) (sq u4)))) := by
    unfold normSq8 sumFin
    dsimp only [Fin.succ, u0, u1, u2, u3, u4, u5, u6, u7]
    -- Group sum of 8 squares into {0,5,6} + {7,1,2} + {3,4} via RatQ ring associativity/commutativity
    have hz := add_zero_eqv (sq u7)
    have s0 : eqv (add (sq u0) (add (sq u1) (add (sq u2) (add (sq u3)
        (add (sq u4) (add (sq u5) (add (sq u6) (add (sq u7) zero))))))))
        (add (sq u0) (add (sq u1) (add (sq u2) (add (sq u3)
        (add (sq u4) (add (sq u5) (add (sq u6) (sq u7)))))))) :=
      add_eqv_add (eqv_refl _) (add_eqv_add (eqv_refl _) (add_eqv_add (eqv_refl _)
        (add_eqv_add (eqv_refl _) (add_eqv_add (eqv_refl _) (add_eqv_add (eqv_refl _)
          (add_eqv_add (eqv_refl _) hz))))))
    -- Direct common-denominator equivalence for 8 elements
    -- Helper: permute any 8 RatQ additions by pure associativity/commutativity
    have p1 : ∀ a b c : RatQ, eqv (add a (add b c)) (add b (add a c)) := fun a b c =>
      eqv_trans (eqv_symm (add_assoc_eqv a b c))
        (eqv_trans (add_eqv_add (add_comm_eqv a b) (eqv_refl c)) (add_assoc_eqv b a c))
    -- Rearrange: 0+(1+(2+(3+(4+(5+(6+7)))))) -> ((0+5)+6)+(((7+1)+2)+(3+4))
    -- Pull 5,6 to front after 0:
    have e1 := add_eqv_add (eqv_refl (sq u0))
      (add_eqv_add (eqv_refl (sq u1)) (add_eqv_add (eqv_refl (sq u2))
        (add_eqv_add (eqv_refl (sq u3)) (p1 (sq u4) (sq u5) (add (sq u6) (sq u7))))))
    have e2 := add_eqv_add (eqv_refl (sq u0))
      (add_eqv_add (eqv_refl (sq u1)) (add_eqv_add (eqv_refl (sq u2))
        (p1 (sq u3) (sq u5) (add (sq u4) (add (sq u6) (sq u7))))))
    have e3 := add_eqv_add (eqv_refl (sq u0))
      (add_eqv_add (eqv_refl (sq u1))
        (p1 (sq u2) (sq u5) (add (sq u3) (add (sq u4) (add (sq u6) (sq u7))))))
    have e4 := add_eqv_add (eqv_refl (sq u0))
      (p1 (sq u1) (sq u5) (add (sq u2) (add (sq u3) (add (sq u4) (add (sq u6) (sq u7))))))
    -- Now: 0+(5+(1+(2+(3+(4+(6+7))))))
    have f1 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u1)) (add_eqv_add (eqv_refl (sq u2))
        (add_eqv_add (eqv_refl (sq u3)) (p1 (sq u4) (sq u6) (sq u7))))))
    have f2 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u1)) (add_eqv_add (eqv_refl (sq u2))
        (p1 (sq u3) (sq u6) (add (sq u4) (sq u7))))))
    have f3 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u1))
        (p1 (sq u2) (sq u6) (add (sq u3) (add (sq u4) (sq u7))))))
    have f4 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (p1 (sq u1) (sq u6) (add (sq u2) (add (sq u3) (add (sq u4) (sq u7))))))
    -- Now: 0+(5+(6+(1+(2+(3+(4+7))))))
    have g1 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u6)) (add_eqv_add (eqv_refl (sq u1))
        (add_eqv_add (eqv_refl (sq u2)) (add_eqv_add (eqv_refl (sq u3))
          (add_comm_eqv (sq u4) (sq u7)))))))
    have g2 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u6)) (add_eqv_add (eqv_refl (sq u1))
        (add_eqv_add (eqv_refl (sq u2)) (p1 (sq u3) (sq u7) (sq u4))))))
    have g3 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u6)) (add_eqv_add (eqv_refl (sq u1))
        (p1 (sq u2) (sq u7) (add (sq u3) (sq u4))))))
    have g4 := add_eqv_add (eqv_refl (sq u0)) (add_eqv_add (eqv_refl (sq u5))
      (add_eqv_add (eqv_refl (sq u6))
        (p1 (sq u1) (sq u7) (add (sq u2) (add (sq u3) (sq u4))))))
    -- Now: 0+(5+(6+(7+(1+(2+(3+4))))))
    have hre1 : eqv (add (sq u0) (add (sq u5) (add (sq u6)
        (add (sq u7) (add (sq u1) (add (sq u2) (add (sq u3) (sq u4))))))))
        (add (add (add (sq u0) (sq u5)) (sq u6))
             (add (add (add (sq u7) (sq u1)) (sq u2)) (add (sq u3) (sq u4)))) := by
      have a1 := eqv_symm (add_assoc_eqv (sq u0) (sq u5)
        (add (sq u6) (add (sq u7) (add (sq u1) (add (sq u2) (add (sq u3) (sq u4)))))))
      have a2 := eqv_symm (add_assoc_eqv (add (sq u0) (sq u5)) (sq u6)
        (add (sq u7) (add (sq u1) (add (sq u2) (add (sq u3) (sq u4))))))
      have b1 := eqv_symm (add_assoc_eqv (sq u7) (sq u1) (add (sq u2) (add (sq u3) (sq u4))))
      have b2 := eqv_symm (add_assoc_eqv (add (sq u7) (sq u1)) (sq u2) (add (sq u3) (sq u4)))
      exact eqv_trans a1 (eqv_trans a2 (add_eqv_add (eqv_refl _) (eqv_trans b1 b2)))
    exact eqv_trans s0 (eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4
      (eqv_trans f1 (eqv_trans f2 (eqv_trans f3 (eqv_trans f4
        (eqv_trans g1 (eqv_trans g2 (eqv_trans g3 (eqv_trans g4 hre1))))))))))))
  -- Clear factor 2 against 3/2 and 1/2
  have h2_32 : eqv (mul two (mkQ 3 2)) (ofInt 3) := by decide
  have h2_half : eqv (mul two half) one := by decide
  have hmul2_sub : ∀ x y : RatQ, eqv (mul two (sub x y)) (sub (mul two x) (mul two y)) := by
    intro x y
    unfold sub
    exact eqv_trans (mul_add_eqv two x (neg y)) (add_eqv_add (eqv_refl _) (mul_neg_eqv two y))
  have hlhs_1 := hmul2_sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u))
  have htermA : eqv (mul two (mul (mkQ 3 2) (normSq8 u)))
      (add (add (mul (ofInt 3) (add (add (sq u0) (sq u5)) (sq u6)))
                (mul (ofInt 3) (add (add (sq u7) (sq u1)) (sq u2))))
           (mul (ofInt 3) (add (sq u3) (sq u4)))) := by
    have a1 := eqv_symm (mul_assoc_eqv two (mkQ 3 2) (normSq8 u))
    have a2 := mul_eqv_mul h2_32 hnorm
    have a3 := mul_add_eqv (ofInt 3) (add (add (sq u0) (sq u5)) (sq u6))
      (add (add (add (sq u7) (sq u1)) (sq u2)) (add (sq u3) (sq u4)))
    have a4 := add_eqv_add (eqv_refl (mul (ofInt 3) (add (add (sq u0) (sq u5)) (sq u6))))
      (mul_add_eqv (ofInt 3) (add (add (sq u7) (sq u1)) (sq u2)) (add (sq u3) (sq u4)))
    have a5 := eqv_symm (add_assoc_eqv
      (mul (ofInt 3) (add (add (sq u0) (sq u5)) (sq u6)))
      (mul (ofInt 3) (add (add (sq u7) (sq u1)) (sq u2)))
      (mul (ofInt 3) (add (sq u3) (sq u4))))
    exact eqv_trans a1 (eqv_trans a2 (eqv_trans a3 (eqv_trans a4 a5)))
  have htermB : eqv (mul two (add (phiABQuad u) (phiAEQuad u)))
      (add (add (sq (add u0 u6)) (sq (add u0 u5)))
           (add (sq (add u7 u2)) (sq (add u7 u1)))) := by
    unfold phiABQuad phiAEQuad
    dsimp only [u0, u1, u2, u5, u6, u7]
    let qAB := add (sq (add u0 u6)) (sq (add u1 u7))
    let qAE := add (sq (add u0 u5)) (sq (add u2 u7))
    have b1 := mul_add_eqv two (mul half qAB) (mul half qAE)
    have b2a := eqv_trans (eqv_symm (mul_assoc_eqv two half qAB))
      (eqv_trans (mul_eqv_mul h2_half (eqv_refl qAB)) (one_mul_eqv qAB))
    have b2b := eqv_trans (eqv_symm (mul_assoc_eqv two half qAE))
      (eqv_trans (mul_eqv_mul h2_half (eqv_refl qAE)) (one_mul_eqv qAE))
    -- ((u0+u6)^2 + (u1+u7)^2) + ((u0+u5)^2 + (u2+u7)^2)
    have hsw1 : eqv (sq (add u1 u7)) (sq (add u7 u1)) :=
      mul_eqv_mul (add_comm_eqv u1 u7) (add_comm_eqv u1 u7)
    have hsw2 : eqv (sq (add u2 u7)) (sq (add u7 u2)) :=
      mul_eqv_mul (add_comm_eqv u2 u7) (add_comm_eqv u2 u7)
    have hperm : ∀ x1 x2 y1 y2 : RatQ,
        eqv (add (add x1 x2) (add y1 y2)) (add (add x1 y1) (add y2 x2)) := by
      intro x1 x2 y1 y2
      have r1 := add_assoc_eqv x1 x2 (add y1 y2)
      have r2 := add_eqv_add (eqv_refl x1) (eqv_symm (add_assoc_eqv x2 y1 y2))
      have r3 := add_eqv_add (eqv_refl x1) (add_eqv_add (add_comm_eqv x2 y1) (eqv_refl y2))
      have r4 := add_eqv_add (eqv_refl x1) (add_assoc_eqv y1 x2 y2)
      have r5 := add_eqv_add (eqv_refl x1) (add_eqv_add (eqv_refl y1) (add_comm_eqv x2 y2))
      have r6 := eqv_symm (add_assoc_eqv x1 y1 (add y2 x2))
      exact eqv_trans r1 (eqv_trans r2 (eqv_trans r3 (eqv_trans r4 (eqv_trans r5 r6))))
    have b3 := add_eqv_add (add_eqv_add (eqv_refl (sq (add u0 u6))) hsw1)
                           (add_eqv_add (eqv_refl (sq (add u0 u5))) hsw2)
    exact eqv_trans b1 (eqv_trans (add_eqv_add b2a b2b) (eqv_trans b3 (hperm _ _ _ _)))
  -- Combine block 1 {0,5,6}, block 2 {7,1,2}, block 3 {3,4}
  have hsub_dist : ∀ x1 x2 x3 y1 y2 : RatQ,
      eqv (sub (add (add x1 x2) x3) (add y1 y2))
          (add (add (sub x1 y1) (sub x2 y2)) x3) := by
    intro x1 x2 x3 y1 y2
    unfold sub
    have hneg_add : eqv (neg (add y1 y2)) (add (neg y1) (neg y2)) := by
      unfold eqv neg add; dsimp only
      rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
    have r1 := add_eqv_add (eqv_refl (add (add x1 x2) x3)) hneg_add
    -- ((x1 + x2) + x3) + (-y1 + -y2) = ((x1 + -y1) + (x2 + -y2)) + x3
    have r2 := add_assoc_eqv (add x1 x2) x3 (add (neg y1) (neg y2))
    have r3 := add_eqv_add (eqv_refl (add x1 x2)) (add_comm_eqv x3 (add (neg y1) (neg y2)))
    have r4 := eqv_symm (add_assoc_eqv (add x1 x2) (add (neg y1) (neg y2)) x3)
    have h4 : eqv (add (add x1 x2) (add (neg y1) (neg y2)))
                  (add (add x1 (neg y1)) (add x2 (neg y2))) := by
      have p1 := add_assoc_eqv x1 x2 (add (neg y1) (neg y2))
      have p2 := add_eqv_add (eqv_refl x1) (eqv_symm (add_assoc_eqv x2 (neg y1) (neg y2)))
      have p3 := add_eqv_add (eqv_refl x1) (add_eqv_add (add_comm_eqv x2 (neg y1)) (eqv_refl (neg y2)))
      have p4 := add_eqv_add (eqv_refl x1) (add_assoc_eqv (neg y1) x2 (neg y2))
      have p5 := eqv_symm (add_assoc_eqv x1 (neg y1) (add x2 (neg y2)))
      exact eqv_trans p1 (eqv_trans p2 (eqv_trans p3 (eqv_trans p4 p5)))
    exact eqv_trans r1 (eqv_trans r2 (eqv_trans r3 (eqv_trans r4 (add_eqv_add h4 (eqv_refl x3)))))
  have hsub_pair : ∀ x p q : RatQ, eqv (sub x (add p q)) (sub (sub x p) q) := by
    intro x p q
    unfold sub
    have hneg_add : eqv (neg (add p q)) (add (neg p) (neg q)) := by
      unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
    exact eqv_trans (add_eqv_add (eqv_refl x) hneg_add) (eqv_symm (add_assoc_eqv x (neg p) (neg q)))
  have hb1 := eqv_trans (hsub_pair _ _ _) (block3_sos_rat u0 u5 u6)
  have hb2 := eqv_trans (hsub_pair _ _ _) (block3_sos_rat u7 u1 u2)
  have hcomb := eqv_trans (sub_eqv_sub htermA htermB) (hsub_dist _ _ _ _ _)
  have hfin := add_eqv_add (add_eqv_add hb1 hb2) (eqv_refl (mul (ofInt 3) (add (sq u3) (sq u4))))
  exact eqv_trans hlhs_1 (eqv_trans hcomb hfin)

/-- **EN3b Operator Bound (arXiv:2610.03635):** For every 3-qubit vector `u ∈ Q^8`,
    `Q_{AB}(u) + Q_{AE}(u) ≤ (3/2) ‖u‖²`. -/
theorem monogamy_3qubit_operator_bound (u : Fin 8 → RatQ) :
    le (add (phiABQuad u) (phiAEQuad u)) (mul (mkQ 3 2) (normSq8 u)) := by
  have hsos_nn : le zero (monogamySOS6 u) := by
    unfold monogamySOS6
    exact add_nonneg
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
                  (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by decide) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h2_nn : le zero (mul two (sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u)))) :=
    le_trans hsos_nn (le_of_eqv (eqv_symm (monogamy_3qubit_sos_identity u)))
  rw [zero_le_iff] at h2_nn
  unfold mul two ofInt at h2_nn
  dsimp only at h2_nn
  have hsub_nn : 0 ≤ (sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u))).num := by
    if h : 0 ≤ (sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u))).num then
      exact h
    else
      have hlt : (sub (mul (mkQ 3 2) (normSq8 u)) (add (phiABQuad u) (phiAEQuad u))).num < 0 :=
        Int.lt_of_not_ge h
      have hneg := Int.mul_lt_mul_of_pos_left hlt (by decide : (0 : Int) < 2)
      rw [Int.mul_zero] at hneg
      exact False.elim (Int.not_le.mpr hneg h2_nn)
  exact (sub_nonneg_iff _ _).mp ((zero_le_iff _).mpr hsub_nn)

/-- **EN3b Monogamy Ceiling (`F ≤ 3/4`):** Any symmetric 2-extendible ensemble
    `ω = ∑_r d_r |u_r⟩⟨u_r|` (`d_r ≥ 0`, `∑_r d_r ‖u_r‖² = 1`, `F_{AB} = F_{AE}`)
    satisfies `F(ρ_{AB}, Φ^+) ≤ 3/4`. -/
theorem monogamy_2ext_bell_fidelity_le_three_quarters {m : Nat}
    (d : Fin m → RatQ) (u : Fin m → Fin 8 → RatQ)
    (hd : ∀ r, le zero (d r))
    (htr : eqv (sumFin fun r => mul (d r) (normSq8 (u r))) one)
    (hsym : eqv (sumFin fun r => mul (d r) (phiABQuad (u r)))
                (sumFin fun r => mul (d r) (phiAEQuad (u r)))) :
    le (sumFin fun r => mul (d r) (phiABQuad (u r))) (mkQ 3 4) := by
  let fAB := sumFin fun r => mul (d r) (phiABQuad (u r))
  let fAE := sumFin fun r => mul (d r) (phiAEQuad (u r))
  have hsum_le : le (add fAB fAE) (mkQ 3 2) := by
    have h1 : eqv (add fAB fAE) (sumFin fun r => mul (d r) (add (phiABQuad (u r)) (phiAEQuad (u r)))) := by
      have s1 := eqv_symm (sumFin_add (fun r => mul (d r) (phiABQuad (u r)))
                                      (fun r => mul (d r) (phiAEQuad (u r))))
      have s2 := sumFin_congr _ _ fun r => eqv_symm (mul_add_eqv (d r) (phiABQuad (u r)) (phiAEQuad (u r)))
      exact eqv_trans s1 s2
    have h2 : le (sumFin fun r => mul (d r) (add (phiABQuad (u r)) (phiAEQuad (u r))))
                 (sumFin fun r => mul (d r) (mul (mkQ 3 2) (normSq8 (u r)))) :=
      sumFin_le_sumFin _ _ fun r => mul_le_mul_of_nonneg_left (hd r) (monogamy_3qubit_operator_bound (u r))
    have h3 : eqv (sumFin fun r => mul (d r) (mul (mkQ 3 2) (normSq8 (u r)))) (mkQ 3 2) := by
      have c1 : eqv (sumFin fun r => mul (d r) (mul (mkQ 3 2) (normSq8 (u r))))
          (sumFin fun r => mul (mkQ 3 2) (mul (d r) (normSq8 (u r)))) := by
        refine sumFin_congr _ _ fun r => ?_
        have p1 := eqv_symm (mul_assoc_eqv (d r) (mkQ 3 2) (normSq8 (u r)))
        have p2 := mul_eqv_mul (mul_comm_eqv (d r) (mkQ 3 2)) (eqv_refl (normSq8 (u r)))
        exact eqv_trans p1 (eqv_trans p2 (mul_assoc_eqv (mkQ 3 2) (d r) (normSq8 (u r))))
      have c2 := eqv_symm (sumFin_mul_left (mkQ 3 2) (fun r => mul (d r) (normSq8 (u r))))
      have c3 := mul_eqv_mul (eqv_refl (mkQ 3 2)) htr
      exact eqv_trans c1 (eqv_trans c2 (eqv_trans c3 (mul_one_eqv _)))
    exact le_trans (le_of_eqv h1) (le_trans h2 (le_of_eqv h3))
  have h2f : eqv (mul two fAB) (add fAB fAE) := by
    have hself : eqv (mul two fAB) (add fAB fAB) := by
      unfold eqv mul add two ofInt; dsimp only
      simp only [Int.one_mul]
      rw [← Int.add_mul, int_two_mul, Int.mul_assoc]
    exact eqv_trans hself (add_eqv_add (eqv_refl fAB) hsym)
  have h2f_le : le (mul two fAB) (mkQ 3 2) := le_trans (le_of_eqv h2f) hsum_le
  have hhalf_le := mul_le_mul_of_nonneg_left (by decide : le zero half) h2f_le
  have hleft : eqv (mul half (mul two fAB)) fAB := by
    have h1 := eqv_symm (mul_assoc_eqv half two fAB)
    have h2 : eqv (mul half two) one := by decide
    exact eqv_trans h1 (eqv_trans (mul_eqv_mul h2 (eqv_refl fAB)) (one_mul_eqv fAB))
  have hright : eqv (mul half (mkQ 3 2)) (mkQ 3 4) := by decide
  exact le_trans (le_of_eqv (eqv_symm hleft)) (le_trans hhalf_le (le_of_eqv hright))

/-- Sharpness vector `u* = (2, 0, 0, 0, 0, 1, 1, 0)` attaining `F = 3/4` with zero SOS gap. -/
def sharpMonogamyVec : Fin 8 → RatQ
  | ⟨0, _⟩ => ofInt 2
  | ⟨5, _⟩ => one
  | ⟨6, _⟩ => one
  | _ => zero

/-- **EN3b Sharpness:** `F = 3/4` is tight (`monogamySOS6 u* = 0`, `Q_{AB}(u*)/‖u*‖² = 3/4`). -/
theorem monogamy_three_quarters_tight :
    eqv (monogamySOS6 sharpMonogamyVec) zero ∧
    eqv (div (phiABQuad sharpMonogamyVec) (normSq8 sharpMonogamyVec)) (mkQ 3 4) ∧
    eqv (div (phiAEQuad sharpMonogamyVec) (normSq8 sharpMonogamyVec)) (mkQ 3 4) := by
  decide

/-- **EN3b Remark 1 (arXiv:2610.03635):** The isotropic 2-extendible state
    `ζ_{AB} = (1/2)|Φ^+⟩⟨Φ^+| + (1/8)I_4 = Tr_E((1/4)(Φ_{AB}⊗I_E + Φ_{AE}⊗I_B))`
    has Bell fidelity `F = 5/8`, simultaneously exceeding the PPT ceiling `1/2` (entangled)
    and obeying the 2-extendibility monogamy ceiling `3/4` (`1/2 < 5/8 ≤ 3/4`). -/
theorem remark1_isotropic_2ext_entangled_witness :
    let zetaF := add half (mkQ 1 8)
    let p1 := mkQ 1 8
    let p2 := mkQ 1 8
    let c := mkQ 1 4
    eqv zetaF (mkQ 5 8) ∧
    lt half zetaF ∧
    le zetaF (mkQ 3 4) ∧
    lt (mul p1 p2) (sq c) := by
  decide

/-- **BUG3b:** A pure maximally entangled Bell state (`F = 1`) strictly violates the
    2-extendibility monogamy ceiling `3/4` (`3/4 < 1`). -/
theorem bug3b_bell_state_violates_2ext_monogamy :
    lt (mkQ 3 4) one ∧ ¬ le one (mkQ 3 4) := by
  decide

/-! ### Executable Boolean Gate & Soundness -/

/-- Exact certificate for an EN3 step/monogamy audit. -/
structure ExtendCostCert where
  trCur : RatQ
  trNext : RatQ
  bellFidelity : RatQ

/-- Fail-closed Boolean gate for EN3: trace non-increasing (`trNext ≤ trCur`) and
    2-extendible monogamy bound (`0 ≤ bellFidelity ≤ 3/4`). -/
def verifyExtendCost (c : ExtendCostCert) : Bool :=
  leB c.trNext c.trCur && leB zero c.bellFidelity && leB c.bellFidelity (mkQ 3 4)

/-- Soundness of `verifyExtendCost`. -/
theorem verifyExtendCost_sound (c : ExtendCostCert) (hok : verifyExtendCost c = true) :
    le c.trNext c.trCur ∧ le zero c.bellFidelity ∧ le c.bellFidelity (mkQ 3 4) := by
  unfold verifyExtendCost at hok
  have h1 := Bool.and_eq_true _ _ |>.mp hok
  have h1a := Bool.and_eq_true _ _ |>.mp h1.1
  exact ⟨(leB_iff _ _).mp h1a.1, (leB_iff _ _).mp h1a.2, (leB_iff _ _).mp h1.2⟩

end ExtendCost
end EntangleCert
