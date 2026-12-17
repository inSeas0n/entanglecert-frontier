/-
  EntangleCert/ToroidalPPT2.lean
  Pillar EN1 (arXiv:2609.32979): Toroidal-Core Certificates for PPT-Squared
  Diagonal Orthogonal Covariant (DOC) Channels.
  EN1a: Exact squared classical mixing criterion (AD)_ij^2 >= 4*kappa^2*A_ii*A_jj*D_ii*D_jj => L_ij >= 0.
  EN1b: Remark 1 d=4 rank-1 vs universal separation & Choi/PPT 2x2 block PSD iff.
  BUG1a / BUG1b: Concrete refutation witnesses.
  Zero Mathlib, zero Classical.choice, zero sorryAx.
-/

import EntangleCert.RatQ

namespace EntangleCert
namespace ToroidalPPT2

open RatQ

/-- Classical toroidal residual `L_ij = (AD)_ij - 2 * kappa * p_i * p_j`. -/
def toroidalResidual (ad_ij p_i p_j kappa : RatQ) : RatQ :=
  sub ad_ij (mul (mul two kappa) (mul p_i p_j))

/-- Squared toroidal threshold `4 * kappa^2 * A_ii * A_jj * D_ii * D_jj`. -/
def toroidalSqRhs (a_ii a_jj d_ii d_jj kappa : RatQ) : RatQ :=
  mul (mul (ofInt 4) (sq kappa)) (mul (mul a_ii a_jj) (mul d_ii d_jj))

/-- DOC 2×2 principal Choi/PPT block quadratic form `a_ii x^2 + 2 b_ij x y + a_jj y^2`. -/
def docChoiQuad2x2 (a_ii a_jj b_ij x y : RatQ) : RatQ :=
  add (add (mul a_ii (sq x)) (mul (mul two b_ij) (mul x y))) (mul a_jj (sq y))

/-- Executable boolean checker for squared toroidal mixing (`EN1a`). -/
def checkToroidalMixingB (ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa : RatQ) : Bool :=
  leB zero ad_ij &&
  leB zero a_ii && leB zero a_jj &&
  leB zero d_ii && leB zero d_jj &&
  leB zero p_i && leB zero p_j &&
  leB one kappa &&
  eqvB (sq p_i) (mul a_ii d_ii) &&
  eqvB (sq p_j) (mul a_jj d_jj) &&
  leB (toroidalSqRhs a_ii a_jj d_ii d_jj kappa) (sq ad_ij)

/-- Executable boolean checker for DOC Choi/PPT 2×2 block PSD (`EN1b`). -/
def checkDocChoiBlockB (a_ii a_jj b_ij : RatQ) : Bool :=
  leB zero a_ii && leB zero a_jj && leB (sq b_ij) (mul a_ii a_jj)

/-- Full Pillar EN1 executable verifier combining Choi/PPT block PSD and toroidal mixing. -/
def verifyToroidalPPT2 (ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa : RatQ) : Bool :=
  checkDocChoiBlockB a_ii a_jj b_ij &&
  checkToroidalMixingB ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa

/-- Explicit `arXiv:2609.32979` Remark 1 (`d = 4`) matrix `A = D = blockdiag([[2/5,3/5],[3/5,2/5]], [[0,1],[1,0]])`. -/
def remark1A (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 2 5
  | 0, 1 => mkQ 3 5
  | 1, 0 => mkQ 3 5
  | 1, 1 => mkQ 2 5
  | 2, 3 => one
  | 3, 2 => one
  | _, _ => zero

/-- Explicit `arXiv:2609.32979` Remark 1 (`d = 4`) coherence matrix `B = C = E = F`. -/
def remark1B (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 2 5
  | 0, 1 => mkQ 2 5
  | 1, 0 => mkQ 2 5
  | 1, 1 => mkQ 2 5
  | _, _ => zero

/-- Matrix product `(AD)_ij` for the Remark 1 channel pair (`A = D`). -/
def remark1AD (i j : Fin 4) : RatQ :=
  sumFin fun k : Fin 4 => mul (remark1A i k) (remark1A k j)

/-! ### Algebraic Proofs for `EN1a` and `EN1b` -/

private theorem int_sq_prod4 (k pi pj : Int) :
    2 * k * (pi * pj) * (2 * k * (pi * pj)) = 4 * (k * k) * (pi * pi * (pj * pj)) := by
  have h4 : (4 : Int) = 2 * 2 := rfl
  rw [h4]
  rw [int_mul_four (2 * k) (pi * pj) (2 * k) (pi * pj)]
  rw [int_mul_four 2 k 2 k, int_mul_four pi pj pi pj]

/-- Exact algebraic equivalence `(2 * kappa * p_i * p_j)^2 = 4 * kappa^2 * A_ii * A_jj * D_ii * D_jj`. -/
theorem toroidal_sq_term_eqv {a_ii a_jj d_ii d_jj p_i p_j kappa : RatQ}
    (hpi : eqv (sq p_i) (mul a_ii d_ii))
    (hpj : eqv (sq p_j) (mul a_jj d_jj)) :
    eqv (sq (mul (mul two kappa) (mul p_i p_j)))
        (toroidalSqRhs a_ii a_jj d_ii d_jj kappa) := by
  have h1 : eqv (sq (mul (mul two kappa) (mul p_i p_j)))
      (mul (mul (ofInt 4) (sq kappa)) (mul (sq p_i) (sq p_j))) := by
    unfold eqv sq mul two ofInt
    dsimp only
    rw [int_sq_prod4 kappa.num p_i.num p_j.num]
    have hden : 1 * kappa.den * (p_i.den * p_j.den) * (1 * kappa.den * (p_i.den * p_j.den)) =
        1 * (kappa.den * kappa.den) * (p_i.den * p_i.den * (p_j.den * p_j.den)) := by
      rw [Int.one_mul, Int.one_mul,
          int_mul_four kappa.den (p_i.den * p_j.den) kappa.den (p_i.den * p_j.den),
          int_mul_four p_i.den p_j.den p_i.den p_j.den]
    rw [hden]
  have h2 : eqv (mul (sq p_i) (sq p_j)) (mul (mul a_ii a_jj) (mul d_ii d_jj)) := by
    have s1 := mul_eqv_mul hpi hpj
    have s2 : eqv (mul (mul a_ii d_ii) (mul a_jj d_jj))
        (mul (mul a_ii a_jj) (mul d_ii d_jj)) := by
      unfold eqv mul
      dsimp only
      rw [int_mul_four a_ii.num d_ii.num a_jj.num d_jj.num,
          int_mul_four a_ii.den d_ii.den a_jj.den d_jj.den]
    exact eqv_trans s1 s2
  exact eqv_trans h1 (mul_eqv_mul (eqv_refl _) h2)

/-- **EN1a (arXiv:2609.32979 Thm. 1):** Exact squared toroidal classical mixing criterion
    `(AD)_ij >= 0 ∧ (AD)_ij^2 >= 4 * kappa^2 * A_ii * A_jj * D_ii * D_jj` implies
    nonnegative residual `L_ij = (AD)_ij - 2 * kappa * p_i * p_j >= 0`. -/
theorem toroidal_mixing_residual_nonneg
    {ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa : RatQ}
    (had : le zero ad_ij) (hpi0 : le zero p_i) (hpj0 : le zero p_j) (hk0 : le zero kappa)
    (hpi : eqv (sq p_i) (mul a_ii d_ii)) (hpj : eqv (sq p_j) (mul a_jj d_jj))
    (hsq : le (toroidalSqRhs a_ii a_jj d_ii d_jj kappa) (sq ad_ij)) :
    le zero (toroidalResidual ad_ij p_i p_j kappa) := by
  rw [toroidalResidual, sub_nonneg_iff]
  have hrhs_nn : le zero (mul (mul two kappa) (mul p_i p_j)) :=
    mul_nonneg (mul_nonneg (by decide) hk0) (mul_nonneg hpi0 hpj0)
  have hsq_term : le (sq (mul (mul two kappa) (mul p_i p_j))) (sq ad_ij) :=
    le_trans (le_of_eqv (toroidal_sq_term_eqv hpi hpj)) hsq
  exact le_of_sq_le_sq hrhs_nn had hsq_term

/-- **EN1a Equivalence:** Under nonnegativity, `L_ij >= 0` iff the squared toroidal criterion holds. -/
theorem toroidal_mixing_sq_iff
    {ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa : RatQ}
    (had : le zero ad_ij) (hpi0 : le zero p_i) (hpj0 : le zero p_j) (hk0 : le zero kappa)
    (hpi : eqv (sq p_i) (mul a_ii d_ii)) (hpj : eqv (sq p_j) (mul a_jj d_jj)) :
    le zero (toroidalResidual ad_ij p_i p_j kappa) ↔
      le (toroidalSqRhs a_ii a_jj d_ii d_jj kappa) (sq ad_ij) := by
  constructor
  · intro hres
    rw [toroidalResidual, sub_nonneg_iff] at hres
    have hrhs_nn : le zero (mul (mul two kappa) (mul p_i p_j)) :=
      mul_nonneg (mul_nonneg (by decide) hk0) (mul_nonneg hpi0 hpj0)
    have hsq1 : le (sq (mul (mul two kappa) (mul p_i p_j))) (sq ad_ij) := by
      unfold sq
      have m1 := mul_le_mul_of_nonneg_left hrhs_nn hres
      have m2 := mul_le_mul_of_nonneg_right had hres
      exact le_trans m1 m2
    exact le_trans (le_of_eqv (eqv_symm (toroidal_sq_term_eqv hpi hpj))) hsq1
  · exact toroidal_mixing_residual_nonneg had hpi0 hpj0 hk0 hpi hpj

/-- Rank monotonicity: reducing coherence rank `0 ≤ kappa1 ≤ kappa2` can only strengthen the certificate. -/
theorem toroidal_mixing_monotone_kappa
    {ad_ij a_ii a_jj d_ii d_jj kappa1 kappa2 : RatQ}
    (ha1 : le zero a_ii) (ha2 : le zero a_jj) (hd1 : le zero d_ii) (hd2 : le zero d_jj)
    (hk1 : le zero kappa1) (hk12 : le kappa1 kappa2)
    (hpass2 : le (toroidalSqRhs a_ii a_jj d_ii d_jj kappa2) (sq ad_ij)) :
    le (toroidalSqRhs a_ii a_jj d_ii d_jj kappa1) (sq ad_ij) := by
  have hk2 : le zero kappa2 := le_trans hk1 hk12
  have hksq : le (sq kappa1) (sq kappa2) := by
    unfold sq
    exact le_trans (mul_le_mul_of_nonneg_left hk1 hk12) (mul_le_mul_of_nonneg_right hk2 hk12)
  have hprod_nn : le zero (mul (mul a_ii a_jj) (mul d_ii d_jj)) :=
    mul_nonneg (mul_nonneg ha1 ha2) (mul_nonneg hd1 hd2)
  have h4k : le (mul (ofInt 4) (sq kappa1)) (mul (ofInt 4) (sq kappa2)) :=
    mul_le_mul_of_nonneg_left (by decide) hksq
  have hrhs : le (toroidalSqRhs a_ii a_jj d_ii d_jj kappa1)
      (toroidalSqRhs a_ii a_jj d_ii d_jj kappa2) :=
    mul_le_mul_of_nonneg_right hprod_nn h4k
  exact le_trans hrhs hpass2

/-- Exact Remark 1 entry `(AD)_01 = (2/5)(3/5) + (3/5)(2/5) = 12/25`. -/
theorem toroidal_remark1_ad01_eq :
    eqv (remark1AD ⟨0, by decide⟩ ⟨1, by decide⟩) (mkQ 12 25) := by
  decide

/-- Remark 1 (`d = 4`) fails the universal bound `m = 2`: `144/625 < 256/625` and `L_01 = -4/25 < 0`. -/
theorem toroidal_d4_universal_fails :
    lt (sq (mkQ 12 25)) (toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) ∧
    lt (toroidalResidual (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) zero := by
  decide

/-- Remark 1 (`d = 4`) passes the rank-1 toroidal certificate `kappa = 1`: `64/625 ≤ 144/625`, `L_01 = 4/25 ≥ 0`. -/
theorem toroidal_d4_rank1_passes :
    le (toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) one) (sq (mkQ 12 25)) ∧
    le zero (toroidalResidual (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) one) := by
  decide

/-- **EN1b (arXiv:2609.32979 Rem. 1):** Strict separation between universal `m = 2` (fails) and
    rank-1 coherence `kappa = 1` (certifies EB) on the explicit `d = 4` exact-`Q` channel pair. -/
theorem toroidal_d4_universal_vs_rank1_sep :
    eqv (remark1AD ⟨0, by decide⟩ ⟨1, by decide⟩) (mkQ 12 25) ∧
    lt (sq (mkQ 12 25)) (toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) ∧
    le (toroidalSqRhs (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) one) (sq (mkQ 12 25)) :=
  ⟨toroidal_remark1_ad01_eq, toroidal_d4_universal_fails.1, toroidal_d4_rank1_passes.1⟩

/-! ### DOC Choi / PPT 2×2 Block Positivity (`EN1b`) -/

private theorem int_choi_sos (a d b x y : Int) :
    a * (a * (x * x) + 2 * b * (x * y) + d * (y * y)) =
    (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) := by
  rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul]
  have t1 : a * (a * (x * x)) = a * x * (a * x) := by
    rw [int_mul_four a x a x, Int.mul_assoc]
  have t2 : a * (2 * b * (x * y)) = a * x * (b * y) + b * y * (a * x) := by
    rw [Int.mul_comm (a * x) (b * y), ← int_two_mul, Int.mul_assoc 2 b (x * y),
        Int.mul_left_comm a 2 (b * (x * y))]
    congr 1
    rw [Int.mul_comm (b * y) (a * x), int_mul_four a x b y,
        Int.mul_comm a b, Int.mul_assoc b a (x * y), Int.mul_comm a (x * y),
        ← Int.mul_assoc b (x * y) a, Int.mul_comm (b * (x * y)) a]
  have t3 : a * (d * (y * y)) = a * d * (y * y) := (Int.mul_assoc a d (y * y)).symm
  have t4 : b * y * (b * y) = b * b * (y * y) := int_mul_four b y b y
  rw [t1, t2, t3, t4, Int.sub_eq_add_neg]
  rw [Int.add_assoc (a * x * (a * x)) (a * x * (b * y)),
      Int.add_assoc (a * x * (a * x)) (a * x * (b * y) + (b * y * (a * x) + b * b * (y * y))),
      Int.add_assoc (a * x * (b * y)) (b * y * (a * x) + b * b * (y * y)),
      Int.add_assoc (b * y * (a * x)) (b * b * (y * y)),
      Int.add_comm (b * b * (y * y)) (a * d * (y * y) + -(b * b * (y * y))),
      Int.add_assoc (a * d * (y * y)), int_neg_add_cancel, Int.add_zero,
      ← Int.add_assoc (a * x * (b * y)), ← Int.add_assoc (a * x * (a * x)),
      Int.add_assoc (a * x * (a * x)) (a * x * (b * y)) (b * y * (a * x)),
      Int.add_assoc (a * x * (a * x)) (a * x * (b * y) + b * y * (a * x)) (a * d * (y * y))]

/-- Exact cleared-denominator SOS identity for the 2×2 DOC Choi/PPT block. -/
theorem doc_choi_block_sos_identity (a_ii a_jj b_ij x y : RatQ) :
    eqv (mul a_ii (docChoiQuad2x2 a_ii a_jj b_ij x y))
        (add (sq (add (mul a_ii x) (mul b_ij y)))
             (mul (sub (mul a_ii a_jj) (sq b_ij)) (sq y))) := by
  let D := a_ii.den * a_jj.den * b_ij.den * x.den * y.den
  have hD_pos : 0 < D :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos a_ii.den_pos a_jj.den_pos) b_ij.den_pos) x.den_pos) y.den_pos
  let aN := a_ii.num * (a_jj.den * b_ij.den * x.den * y.den)
  let dN := a_jj.num * (a_ii.den * b_ij.den * x.den * y.den)
  let bN := b_ij.num * (a_ii.den * a_jj.den * x.den * y.den)
  let xN := x.num * (a_ii.den * a_jj.den * b_ij.den * y.den)
  let yN := y.num * (a_ii.den * a_jj.den * b_ij.den * x.den)
  let A : RatQ := ⟨aN, D, hD_pos⟩
  let B : RatQ := ⟨bN, D, hD_pos⟩
  let C : RatQ := ⟨dN, D, hD_pos⟩
  let X : RatQ := ⟨xN, D, hD_pos⟩
  let Y : RatQ := ⟨yN, D, hD_pos⟩
  have ha : eqv a_ii A := by
    unfold eqv; dsimp only [A, aN, D]
    rw [Int.mul_assoc a_ii.num]
    congr 1
    rw [Int.mul_comm a_ii.den a_jj.den, int_mul_right_comm a_jj.den a_ii.den b_ij.den,
        int_mul_right_comm (a_jj.den * b_ij.den) a_ii.den x.den,
        int_mul_right_comm (a_jj.den * b_ij.den * x.den) a_ii.den y.den]
  have hd : eqv a_jj C := by
    unfold eqv; dsimp only [C, dN, D]
    rw [Int.mul_assoc a_jj.num]
    congr 1
    rw [int_mul_right_comm a_ii.den a_jj.den b_ij.den,
        int_mul_right_comm (a_ii.den * b_ij.den) a_jj.den x.den,
        int_mul_right_comm (a_ii.den * b_ij.den * x.den) a_jj.den y.den]
  have hb : eqv b_ij B := by
    unfold eqv; dsimp only [B, bN, D]
    rw [Int.mul_assoc b_ij.num]
    congr 1
    rw [int_mul_right_comm (a_ii.den * a_jj.den) b_ij.den x.den,
        int_mul_right_comm (a_ii.den * a_jj.den * x.den) b_ij.den y.den]
  have hx : eqv x X := by
    unfold eqv; dsimp only [X, xN, D]
    rw [Int.mul_assoc x.num]
    congr 1
    exact int_mul_right_comm (a_ii.den * a_jj.den * b_ij.den) x.den y.den
  have hy : eqv y Y := by
    unfold eqv; dsimp only [Y, yN, D]
    exact (Int.mul_assoc y.num (a_ii.den * a_jj.den * b_ij.den * x.den) y.den).symm
  have hlhs : eqv (mul a_ii (docChoiQuad2x2 a_ii a_jj b_ij x y))
      (mul A (docChoiQuad2x2 A C B X Y)) := by
    unfold docChoiQuad2x2 sq
    exact mul_eqv_mul ha (add_eqv_add
      (add_eqv_add (mul_eqv_mul ha (mul_eqv_mul hx hx))
        (mul_eqv_mul (mul_eqv_mul (eqv_refl two) hb) (mul_eqv_mul hx hy)))
      (mul_eqv_mul hd (mul_eqv_mul hy hy)))
  have hrhs : eqv (add (sq (add (mul a_ii x) (mul b_ij y)))
        (mul (sub (mul a_ii a_jj) (sq b_ij)) (sq y)))
      (add (sq (add (mul A X) (mul B Y)))
        (mul (sub (mul A C) (sq B)) (sq Y))) := by
    unfold sq
    exact add_eqv_add
      (mul_eqv_mul (add_eqv_add (mul_eqv_mul ha hx) (mul_eqv_mul hb hy))
        (add_eqv_add (mul_eqv_mul ha hx) (mul_eqv_mul hb hy)))
      (mul_eqv_mul (sub_eqv_sub (mul_eqv_mul ha hd) (mul_eqv_mul hb hb)) (mul_eqv_mul hy hy))
  -- Collapse LHS and RHS to exact D^4 denominator using add_same_den / sub_same_den
  have hD2 : 0 < D * D := Int.mul_pos hD_pos hD_pos
  have hD3 : 0 < D * (D * D) := Int.mul_pos hD_pos hD2
  have hD4L : 0 < D * (D * (D * D)) := Int.mul_pos hD_pos hD3
  have hD4R : 0 < (D * D) * (D * D) := Int.mul_pos hD2 hD2
  have hL_inner : eqv (docChoiQuad2x2 A C B X Y)
      ⟨aN * (xN * xN) + 2 * bN * (xN * yN) + dN * (yN * yN), D * (D * D), hD3⟩ := by
    unfold docChoiQuad2x2
    have h2b : eqv (mul two B) ⟨2 * bN, D, hD_pos⟩ := ofInt_mul_same_den 2 bN D hD_pos
    have hm2 : eqv (mul (mul two B) (mul X Y)) ⟨2 * bN * (xN * yN), D * (D * D), hD3⟩ :=
      mul_eqv_mul h2b (eqv_refl _)
    have hs1 : eqv (add (mul A (sq X)) (mul (mul two B) (mul X Y)))
        ⟨aN * (xN * xN) + 2 * bN * (xN * yN), D * (D * D), hD3⟩ :=
      eqv_trans (add_eqv_add (eqv_refl _) hm2) (add_same_den _ _ _ hD3)
    exact eqv_trans (add_eqv_add hs1 (eqv_refl _)) (add_same_den _ _ _ hD3)
  have hL : eqv (mul A (docChoiQuad2x2 A C B X Y))
      ⟨aN * (aN * (xN * xN) + 2 * bN * (xN * yN) + dN * (yN * yN)), D * (D * (D * D)), hD4L⟩ :=
    mul_eqv_mul (eqv_refl A) hL_inner
  have hR1 : eqv (sq (add (mul A X) (mul B Y)))
      ⟨(aN * xN + bN * yN) * (aN * xN + bN * yN), (D * D) * (D * D), hD4R⟩ := by
    unfold sq
    have ha1 := add_same_den (aN * xN) (bN * yN) (D * D) hD2
    exact mul_eqv_mul ha1 ha1
  have hR2 : eqv (mul (sub (mul A C) (sq B)) (sq Y))
      ⟨(aN * dN - bN * bN) * (yN * yN), (D * D) * (D * D), hD4R⟩ :=
    mul_eqv_mul (sub_same_den (aN * dN) (bN * bN) (D * D) hD2) (eqv_refl _)
  have hR : eqv (add (sq (add (mul A X) (mul B Y))) (mul (sub (mul A C) (sq B)) (sq Y)))
      ⟨(aN * xN + bN * yN) * (aN * xN + bN * yN) + (aN * dN - bN * bN) * (yN * yN),
        (D * D) * (D * D), hD4R⟩ :=
    eqv_trans (add_eqv_add hR1 hR2) (add_same_den _ _ _ hD4R)
  have hden_eq : D * (D * (D * D)) = (D * D) * (D * D) := (Int.mul_assoc D D (D * D)).symm
  have hmid : eqv
      ⟨aN * (aN * (xN * xN) + 2 * bN * (xN * yN) + dN * (yN * yN)), D * (D * (D * D)), hD4L⟩
      ⟨(aN * xN + bN * yN) * (aN * xN + bN * yN) + (aN * dN - bN * bN) * (yN * yN),
        (D * D) * (D * D), hD4R⟩ := by
    rw [int_choi_sos aN dN bN xN yN]
    exact eqv_of_den_eq hD4L hD4R hden_eq
  exact eqv_trans hlhs (eqv_trans hL (eqv_trans hmid (eqv_trans (eqv_symm hR) (eqv_symm hrhs))))

/-- **EN1b Choi/PPT 2×2 PSD Equivalence:** `[[a_ii, b_ij], [b_ij, a_jj]]` is PSD iff
    `a_ii >= 0 ∧ a_jj >= 0 ∧ b_ij^2 <= a_ii * a_jj`. -/
theorem doc_choi_block_psd_iff (a_ii a_jj b_ij : RatQ) :
    (∀ x y : RatQ, le zero (docChoiQuad2x2 a_ii a_jj b_ij x y)) ↔
      (le zero a_ii ∧ le zero a_jj ∧ le (sq b_ij) (mul a_ii a_jj)) := by
  constructor
  · intro hpsd
    have ha : le zero a_ii := by
      have h10 := hpsd one zero
      have heq : eqv (docChoiQuad2x2 a_ii a_jj b_ij one zero) a_ii := by
        unfold docChoiQuad2x2
        have s1 : eqv (mul a_ii (sq one)) a_ii := mul_one_eqv a_ii
        have s2 : eqv (mul (mul two b_ij) (mul one zero)) zero :=
          eqv_trans (mul_eqv_mul (eqv_refl _) (mul_zero_eqv one)) (mul_zero_eqv _)
        have s3 : eqv (mul a_jj (sq zero)) zero :=
          eqv_trans (mul_eqv_mul (eqv_refl _) (mul_zero_eqv zero)) (mul_zero_eqv _)
        have s12 : eqv (add (mul a_ii (sq one)) (mul (mul two b_ij) (mul one zero))) a_ii :=
          eqv_trans (add_eqv_add s1 s2) (add_zero_eqv a_ii)
        exact eqv_trans (add_eqv_add s12 s3) (add_zero_eqv a_ii)
      exact le_trans h10 (le_of_eqv heq)
    have hd : le zero a_jj := by
      have h01 := hpsd zero one
      have heq : eqv (docChoiQuad2x2 a_ii a_jj b_ij zero one) a_jj := by
        unfold docChoiQuad2x2
        have s1 : eqv (mul a_ii (sq zero)) zero :=
          eqv_trans (mul_eqv_mul (eqv_refl _) (mul_zero_eqv zero)) (mul_zero_eqv _)
        have s2 : eqv (mul (mul two b_ij) (mul zero one)) zero :=
          eqv_trans (mul_eqv_mul (eqv_refl _) (zero_mul_eqv one)) (mul_zero_eqv _)
        have s3 : eqv (mul a_jj (sq one)) a_jj := mul_one_eqv a_jj
        have s12 : eqv (add (mul a_ii (sq zero)) (mul (mul two b_ij) (mul zero one))) zero :=
          eqv_trans (add_eqv_add s1 s2) (add_zero_eqv zero)
        exact eqv_trans (add_eqv_add s12 s3) (zero_add_eqv a_jj)
      exact le_trans h01 (le_of_eqv heq)
    have hdet : le (sq b_ij) (mul a_ii a_jj) := by
      if ha0 : eqv a_ii zero then
        -- When a_ii = 0, plug x = -(a_jj + 1), y = 2 * b_ij -> quad = -4 * b_ij^2 >= 0 => b_ij^2 <= 0 = a_ii * a_jj
        have htest := hpsd (neg (add a_jj one)) (mul two b_ij)
        have hq : eqv (docChoiQuad2x2 a_ii a_jj b_ij (neg (add a_jj one)) (mul two b_ij))
            (neg (mul (ofInt 4) (sq b_ij))) := by
          unfold docChoiQuad2x2
          have t0 : eqv (mul a_ii (sq (neg (add a_jj one)))) zero :=
            eqv_trans (mul_eqv_mul ha0 (eqv_refl _)) (zero_mul_eqv _)
          have h12 : eqv (add (mul a_ii (sq (neg (add a_jj one))))
              (mul (mul two b_ij) (mul (neg (add a_jj one)) (mul two b_ij))))
              (mul (mul two b_ij) (mul (neg (add a_jj one)) (mul two b_ij))) :=
            eqv_trans (add_eqv_add t0 (eqv_refl _)) (zero_add_eqv _)
          have h4b : eqv (sq (mul two b_ij)) (mul (ofInt 4) (sq b_ij)) := by
            unfold eqv sq mul two ofInt; dsimp only
            rw [Int.one_mul, Int.one_mul]
            have h4 : (2 : Int) * b_ij.num * (2 * b_ij.num) = 4 * (b_ij.num * b_ij.num) := by
              have e4 : (4 : Int) = 2 * 2 := rfl
              rw [e4, int_mul_four 2 b_ij.num 2 b_ij.num]
            rw [h4]
          have hm1 : eqv (mul (mul two b_ij) (mul (neg (add a_jj one)) (mul two b_ij)))
              (mul (neg (add a_jj one)) (mul (ofInt 4) (sq b_ij))) := by
            have s1 := eqv_symm (mul_assoc_eqv (mul two b_ij) (neg (add a_jj one)) (mul two b_ij))
            have s2 := mul_eqv_mul (mul_comm_eqv (mul two b_ij) (neg (add a_jj one))) (eqv_refl (mul two b_ij))
            have s3 := mul_assoc_eqv (neg (add a_jj one)) (mul two b_ij) (mul two b_ij)
            exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (mul_eqv_mul (eqv_refl _) h4b)))
          have hm2 : eqv (mul a_jj (sq (mul two b_ij)))
              (mul a_jj (mul (ofInt 4) (sq b_ij))) :=
            mul_eqv_mul (eqv_refl a_jj) h4b
          have hsum := add_eqv_add (eqv_trans h12 hm1) hm2
          have hdist : eqv (add (mul (neg (add a_jj one)) (mul (ofInt 4) (sq b_ij)))
              (mul a_jj (mul (ofInt 4) (sq b_ij))))
              (mul (add (neg (add a_jj one)) a_jj) (mul (ofInt 4) (sq b_ij))) := by
            have s1 := add_eqv_add
              (mul_comm_eqv (neg (add a_jj one)) (mul (ofInt 4) (sq b_ij)))
              (mul_comm_eqv a_jj (mul (ofInt 4) (sq b_ij)))
            have s2 := eqv_symm (mul_add_eqv (mul (ofInt 4) (sq b_ij)) (neg (add a_jj one)) a_jj)
            exact eqv_trans s1 (eqv_trans s2 (mul_comm_eqv _ _))
          have hcancel : eqv (add (neg (add a_jj one)) a_jj) (ofInt (-1)) := by
            unfold eqv add neg one ofInt; dsimp only
            simp only [Int.mul_one, Int.one_mul, Int.neg_add, Int.add_mul, Int.neg_mul]
            rw [Int.add_assoc (-(a_jj.num * a_jj.den)), Int.add_comm (-(a_jj.den * a_jj.den)),
                ← Int.add_assoc, int_neg_add_cancel, Int.zero_add]
          have hm_neg1 : eqv (mul (ofInt (-1)) (mul (ofInt 4) (sq b_ij)))
              (neg (mul (ofInt 4) (sq b_ij))) := by
            unfold eqv mul neg ofInt; dsimp only
            simp only [Int.one_mul, Int.neg_mul]
          exact eqv_trans hsum (eqv_trans hdist (eqv_trans (mul_eqv_mul hcancel (eqv_refl _)) hm_neg1))
        have hneg_nn : le zero (neg (mul (ofInt 4) (sq b_ij))) := le_trans htest (le_of_eqv hq)
        have h4b_le0 : le (mul (ofInt 4) (sq b_ij)) zero := by
          rw [zero_le_iff] at hneg_nn
          unfold neg at hneg_nn; dsimp only at hneg_nn
          unfold le zero ofInt; dsimp only
          simp only [Int.mul_one, Int.zero_mul]
          exact Int.nonpos_of_neg_nonneg hneg_nn
        have hb_le0 : le (sq b_ij) zero := by
          unfold le mul zero ofInt at h4b_le0
          unfold le zero ofInt
          dsimp only at h4b_le0 ⊢
          simp only [Int.mul_one, Int.zero_mul] at h4b_le0 ⊢
          have h4pos : (0 : Int) < 4 := by decide
          rw [← Int.mul_zero 4] at h4b_le0
          exact Int.le_of_mul_le_mul_left h4b_le0 h4pos
        have haa0 : eqv zero (mul a_ii a_jj) :=
          eqv_symm (eqv_trans (mul_eqv_mul ha0 (eqv_refl a_jj)) (zero_mul_eqv a_jj))
        exact le_trans hb_le0 (le_of_eqv haa0)
      else
        -- a_ii > 0: plug x = -b_ij, y = a_ii into SOS identity!
        have hpos : lt zero a_ii := by
          rw [zero_le_iff] at ha
          rw [eqv_zero_iff] at ha0
          rw [zero_lt_iff]
          exact int_pos_of_nonneg_of_ne_zero ha ha0
        have hq := hpsd (neg b_ij) a_ii
        have hsos := doc_choi_block_sos_identity a_ii a_jj b_ij (neg b_ij) a_ii
        have hmul_nn : le zero (mul a_ii (docChoiQuad2x2 a_ii a_jj b_ij (neg b_ij) a_ii)) :=
          mul_nonneg ha hq
        have hrhs_nn : le zero (add (sq (add (mul a_ii (neg b_ij)) (mul b_ij a_ii)))
            (mul (sub (mul a_ii a_jj) (sq b_ij)) (sq a_ii))) :=
          le_trans hmul_nn (le_of_eqv hsos)
        have hzero_term : eqv (add (mul a_ii (neg b_ij)) (mul b_ij a_ii)) zero := by
          unfold eqv add mul neg zero ofInt
          dsimp only
          simp only [Int.mul_one, Int.zero_mul, Int.mul_neg, Int.neg_mul]
          have hc : a_ii.num * b_ij.num * (b_ij.den * a_ii.den) =
              b_ij.num * a_ii.num * (a_ii.den * b_ij.den) := by
            rw [Int.mul_comm a_ii.num b_ij.num, Int.mul_comm b_ij.den a_ii.den]
          rw [hc, int_neg_add_cancel]
        have hsq0 : eqv (sq (add (mul a_ii (neg b_ij)) (mul b_ij a_ii))) zero :=
          (sq_eq_zero_iff _).mpr hzero_term
        have hprod_nn : le zero (mul (sub (mul a_ii a_jj) (sq b_ij)) (sq a_ii)) := by
          let rest := mul (sub (mul a_ii a_jj) (sq b_ij)) (sq a_ii)
          have heq := eqv_trans (add_eqv_add hsq0 (eqv_refl rest)) (zero_add_eqv rest)
          exact le_trans hrhs_nn (le_of_eqv heq)
        have hsqa_pos : lt zero (sq a_ii) := sq_pos_of_ne_zero ha0
        rw [zero_le_iff] at hprod_nn
        rw [zero_lt_iff] at hsqa_pos
        unfold mul at hprod_nn
        dsimp only at hprod_nn
        have hsub_nn : 0 ≤ (sub (mul a_ii a_jj) (sq b_ij)).num := by
          if hs : 0 ≤ (sub (mul a_ii a_jj) (sq b_ij)).num then
            exact hs
          else
            have hlt : (sub (mul a_ii a_jj) (sq b_ij)).num < 0 := Int.lt_of_not_ge hs
            have hneg : 0 < -(sub (mul a_ii a_jj) (sq b_ij)).num := Int.neg_pos_of_neg hlt
            have hprod_pos : 0 < (-(sub (mul a_ii a_jj) (sq b_ij)).num) * (sq a_ii).num :=
              Int.mul_pos hneg hsqa_pos
            rw [Int.neg_mul] at hprod_pos
            have hneg_lt : (sub (mul a_ii a_jj) (sq b_ij)).num * (sq a_ii).num < 0 :=
              Int.lt_of_sub_pos (by rw [Int.zero_sub]; exact hprod_pos)
            exact False.elim (Int.not_le.mpr hneg_lt hprod_nn)
        exact (sub_nonneg_iff _ _).mp ((zero_le_iff _).mpr hsub_nn)
    exact ⟨ha, hd, hdet⟩
  · rintro ⟨ha, hd, hdet⟩ x y
    if ha0 : eqv a_ii zero then
      -- a_ii = 0 and b_ij^2 <= 0 => b_ij = 0 => quad = a_jj * y^2 >= 0
      have hmul0 : eqv (mul a_ii a_jj) zero :=
        eqv_trans (mul_eqv_mul ha0 (eqv_refl a_jj)) (zero_mul_eqv a_jj)
      have hb_le0 : le (sq b_ij) zero := le_trans hdet (le_of_eqv hmul0)
      have hb_eq0 : eqv b_ij zero :=
        (sq_eq_zero_iff b_ij).mp (le_antisymm_eqv hb_le0 (sq_nonneg b_ij))
      have hq_eq : eqv (mul a_jj (sq y)) (docChoiQuad2x2 a_ii a_jj b_ij x y) := by
        unfold docChoiQuad2x2
        have t1 : eqv (mul a_ii (sq x)) zero :=
          eqv_trans (mul_eqv_mul ha0 (eqv_refl _)) (zero_mul_eqv _)
        have t2 : eqv (mul (mul two b_ij) (mul x y)) zero :=
          eqv_trans (mul_eqv_mul (eqv_trans (mul_eqv_mul (eqv_refl two) hb_eq0) (mul_zero_eqv two)) (eqv_refl _))
            (zero_mul_eqv _)
        have t12 : eqv (add (mul a_ii (sq x)) (mul (mul two b_ij) (mul x y))) zero :=
          eqv_trans (add_eqv_add t1 t2) (add_zero_eqv zero)
        exact eqv_symm (eqv_trans (add_eqv_add t12 (eqv_refl _)) (zero_add_eqv _))
      exact le_trans (mul_nonneg hd (sq_nonneg y)) (le_of_eqv hq_eq)
    else
      -- a_ii > 0: SOS identity gives a_ii * quad >= 0 => quad >= 0
      have ha_pos : lt zero a_ii := by
        rw [zero_le_iff] at ha; rw [eqv_zero_iff] at ha0; rw [zero_lt_iff]
        exact int_pos_of_nonneg_of_ne_zero ha ha0
      have hsub_nn : le zero (sub (mul a_ii a_jj) (sq b_ij)) := (sub_nonneg_iff _ _).mpr hdet
      have hrhs_nn : le zero (add (sq (add (mul a_ii x) (mul b_ij y)))
          (mul (sub (mul a_ii a_jj) (sq b_ij)) (sq y))) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hsub_nn (sq_nonneg y))
      have hmul_nn : le zero (mul a_ii (docChoiQuad2x2 a_ii a_jj b_ij x y)) :=
        le_trans hrhs_nn (le_of_eqv (eqv_symm (doc_choi_block_sos_identity a_ii a_jj b_ij x y)))
      rw [zero_le_iff] at hmul_nn ⊢
      rw [zero_lt_iff] at ha_pos
      unfold mul at hmul_nn
      dsimp only at hmul_nn
      if hq : 0 ≤ (docChoiQuad2x2 a_ii a_jj b_ij x y).num then
        exact hq
      else
        have hlt : (docChoiQuad2x2 a_ii a_jj b_ij x y).num < 0 := Int.lt_of_not_ge hq
        have hprod_pos : 0 < a_ii.num * (-(docChoiQuad2x2 a_ii a_jj b_ij x y).num) :=
          Int.mul_pos ha_pos (Int.neg_pos_of_neg hlt)
        rw [Int.mul_neg] at hprod_pos
        have hneg_lt : a_ii.num * (docChoiQuad2x2 a_ii a_jj b_ij x y).num < 0 :=
          Int.lt_of_sub_pos (by rw [Int.zero_sub]; exact hprod_pos)
        exact False.elim (Int.not_le.mpr hneg_lt hmul_nn)

/-- Remark 1 coherence block satisfies Choi/PPT PSD: `(2/5)^2 <= (2/5)*(2/5)`. -/
theorem doc_remark1_choi_ppt_valid :
    checkDocChoiBlockB (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) = true := by
  decide

/-- **Pillar EN1 Soundness:** If `verifyToroidalPPT2` returns `true`, then both
    the exact squared toroidal residual `L_ij >= 0` and 2×2 DOC Choi/PPT block PSD hold. -/
theorem verifyToroidalPPT2_sound
    {ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa : RatQ}
    (h : verifyToroidalPPT2 ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa = true) :
    le zero (toroidalResidual ad_ij p_i p_j kappa) ∧
    (∀ x y : RatQ, le zero (docChoiQuad2x2 a_ii a_jj b_ij x y)) := by
  unfold verifyToroidalPPT2 checkDocChoiBlockB checkToroidalMixingB at h
  simp only [Bool.and_eq_true, leB, eqvB, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha_ii, ha_jj⟩, hb_sq⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨had, _⟩, _⟩, _⟩, _⟩, hpi0⟩, hpj0⟩, hk1⟩, hpi⟩, hpj⟩, hsq⟩⟩
  have hk0 : le zero kappa := le_trans (by decide) hk1
  exact ⟨toroidal_mixing_residual_nonneg had hpi0 hpj0 hk0 hpi hpj hsq,
    (doc_choi_block_psd_iff a_ii a_jj b_ij).mpr ⟨ha_ii, ha_jj, hb_sq⟩⟩

/-- **BUG1a Witness:** Universal `m = 2` fails on Remark 1 (`L_01 = -4/25 < 0`) and is rejected. -/
theorem bug1a_universal_m2_refuted :
    verifyToroidalPPT2 (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5)
      (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (ofInt 2) = false ∧
    eqv (toroidalResidual (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) (mkQ (-4) 25) := by
  decide

/-- **BUG1b Witness:** Over-coherent `B_01 = 3/5` with `A_00 = A_11 = 2/5` breaks Choi/PPT PSD
    (`9/25 > 4/25`, negative quadratic witness `-2/5 < 0` at `x = 1, y = -1`) and is rejected. -/
theorem bug1b_overcoherent_choi_refuted :
    lt (docChoiQuad2x2 (mkQ 2 5) (mkQ 2 5) (mkQ 3 5) one (neg one)) zero ∧
    verifyToroidalPPT2 (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5)
      (mkQ 2 5) (mkQ 2 5) (mkQ 3 5) one = false := by
  decide

end ToroidalPPT2
end EntangleCert
