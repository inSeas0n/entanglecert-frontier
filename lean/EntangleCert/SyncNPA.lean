import EntangleCert.RatQ

/-!
# EntangleCert Pillar EN4: Synchronous NPA Nonlocality & Threshold-Mixing Reduction

Formalizes:
- **EN4a** (arXiv:2612.01706 / NPA Level-1): Pure-`Q` Tsirelson SOS identity for the 4×4 level-1
  CHSH moment Gram matrix `Γ`:
  `u₀ᵀ Γ u₀ + u₁ᵀ Γ u₁ = 4 - B²/2 ≥ 0 ⟹ B² ≤ 8` (exact zero-sqrt Tsirelson bound `|B| ≤ 2√2`),
  rational strict-PD quantum realization at `B = 14/5` (`B² = 196/25 < 8`), synchronous tracial
  symmetry `Γ_{ij} = Γ_{ji}`, and explicit PR-box (`B = 4`) refutation (`-4 < 0`).
- **EN4b** (arXiv:2510.04943 Thm. 1): Exact threshold-mixing reduction `ω ↦ ω'` mapping arbitrary
  threshold `θ ∈ [0, 1]` to `1/2` with verified probability-simplex invariance `ω' ∈ [0, 1]` and
  strict threshold equivalence `ω > θ ↔ ω' > 1/2`.
- **BUG4a / BUG4b**: PR-box non-PSD witness (`u₀ᵀ Γ u₀ + u₁ᵀ Γ u₁ = -4 < 0`) and wrong-branch
  probability overflow `1/(2·(1/4)) = 2 > 1` at `θ = 1/4`.

Pure `Init` (Lean 4.37.0), zero Mathlib, zero `Classical.choice`, zero `sorry`.
-/

namespace EntangleCert
namespace SyncNPA

open RatQ

/-! ### Level-1 NPA CHSH Moment Gram Matrix & Pure-`Q` Tsirelson SOS (`EN4a`) -/

/-- Exact 4×4 symmetric level-1 NPA CHSH Gram matrix in basis `(A₀, A₁, B₀, B₁)`:
    unit diagonal, `Γ_{01} = a`, `Γ_{23} = b`, and correlators `(e00, e01, e10, e11)`. -/
def chshGram (a b e00 e01 e10 e11 : RatQ) : Fin 4 → Fin 4 → RatQ
  | ⟨0, _⟩, ⟨0, _⟩ => one
  | ⟨0, _⟩, ⟨1, _⟩ => a
  | ⟨0, _⟩, ⟨2, _⟩ => e00
  | ⟨0, _⟩, ⟨3, _⟩ => e01
  | ⟨1, _⟩, ⟨0, _⟩ => a
  | ⟨1, _⟩, ⟨1, _⟩ => one
  | ⟨1, _⟩, ⟨2, _⟩ => e10
  | ⟨1, _⟩, ⟨3, _⟩ => e11
  | ⟨2, _⟩, ⟨0, _⟩ => e00
  | ⟨2, _⟩, ⟨1, _⟩ => e10
  | ⟨2, _⟩, ⟨2, _⟩ => one
  | ⟨2, _⟩, ⟨3, _⟩ => b
  | ⟨3, _⟩, ⟨0, _⟩ => e01
  | ⟨3, _⟩, ⟨1, _⟩ => e11
  | ⟨3, _⟩, ⟨2, _⟩ => b
  | ⟨3, _⟩, ⟨3, _⟩ => one

/-- CHSH Bell functional `B = e00 + e01 + e10 - e11`. -/
def chshVal (e00 e01 e10 e11 : RatQ) : RatQ :=
  sub (add (add e00 e01) e10) e11

/-- First SOS dual vector `u₀ = (B/2, 0, -1, -1)`. -/
def chshU0 (B : RatQ) : Fin 4 → RatQ
  | ⟨0, _⟩ => mul half B
  | ⟨1, _⟩ => zero
  | ⟨2, _⟩ => neg one
  | ⟨3, _⟩ => neg one

/-- Second SOS dual vector `u₁ = (0, B/2, -1, 1)`. -/
def chshU1 (B : RatQ) : Fin 4 → RatQ
  | ⟨0, _⟩ => zero
  | ⟨1, _⟩ => mul half B
  | ⟨2, _⟩ => neg one
  | ⟨3, _⟩ => one

private theorem fin4_forall {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 n) h)

/-- Synchronous / tracial symmetry: `chshGram` is identically symmetric (`Γ_{ij} = Γ_{ji}`). -/
theorem chshGram_symmetric (a b e00 e01 e10 e11 : RatQ) (i j : Fin 4) :
    eqv (chshGram a b e00 e01 e10 e11 i j) (chshGram a b e00 e01 e10 e11 j i) := by
  revert j; revert i
  refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;> exact eqv_refl _

/-- Explicit evaluation of `u₀ᵀ Γ u₀ = (B/2)² - B(e00 + e01) + 2 + 2b`. -/
theorem quadFin_chshU0 (a b e00 e01 e10 e11 B : RatQ) :
    eqv (quadFin (chshGram a b e00 e01 e10 e11) (chshU0 B))
        (add (add (sq (mul half B)) (neg (mul B (add e00 e01))))
             (add two (mul two b))) := by
  let x := mul half B
  have h2x : eqv (mul two x) B := by
    have s1 := eqv_symm (mul_assoc_eqv two half B)
    have s2 : eqv (mul two half) one := by decide
    exact eqv_trans s1 (eqv_trans (mul_eqv_mul s2 (eqv_refl B)) (one_mul_eqv B))
  have hxneg : ∀ e : RatQ, eqv (mul (mul x e) (neg one)) (neg (mul x e)) := fun e =>
    eqv_trans (mul_neg_eqv _ one) (neg_eqv_neg (mul_one_eqv _))
  have hnegx : ∀ e : RatQ, eqv (mul (mul (neg one) e) x) (neg (mul x e)) := fun e => by
    have s1 := mul_eqv_mul (eqv_trans (neg_mul_eqv one e) (neg_eqv_neg (one_mul_eqv e))) (eqv_refl x)
    exact eqv_trans s1 (eqv_trans (neg_mul_eqv e x) (neg_eqv_neg (mul_comm_eqv e x)))
  have hnn : ∀ c : RatQ, eqv (mul (mul (neg one) c) (neg one)) c := fun c => by
    have s1 := mul_eqv_mul (eqv_trans (neg_mul_eqv one c) (neg_eqv_neg (one_mul_eqv c))) (eqv_refl (neg one))
    have s2 := eqv_trans (neg_mul_eqv c (neg one)) (neg_eqv_neg (eqv_trans (mul_neg_eqv c one) (neg_eqv_neg (mul_one_eqv c))))
    have hnn_id : eqv (neg (neg c)) c := by
      unfold eqv neg; dsimp only; rw [Int.neg_neg]
    exact eqv_trans s1 (eqv_trans s2 hnn_id)
  have hz0 : ∀ c d : RatQ, eqv (mul (mul c d) zero) zero := fun _ _ => mul_zero_eqv _
  have h0z : ∀ c d : RatQ, eqv (mul (mul zero c) d) zero := fun _ _ =>
    eqv_trans (mul_eqv_mul (zero_mul_eqv _) (eqv_refl _)) (zero_mul_eqv _)
  -- Evaluate each of the 4 rows
  unfold quadFin bilinFin sumFin chshGram chshU0
  dsimp only [Fin.succ]
  -- Row 0: x*1*x + x*a*0 + x*e00*(-1) + x*e01*(-1) + 0
  have r0 : eqv (add (mul (mul x one) x)
                (add (mul (mul x a) zero)
                (add (mul (mul x e00) (neg one))
                (add (mul (mul x e01) (neg one)) zero))))
                (add (sq x) (add (neg (mul x e00)) (neg (mul x e01)))) := by
    have t0 := mul_eqv_mul (mul_one_eqv x) (eqv_refl x)
    have t1 := hz0 x a
    have t2 := hxneg e00
    have t3 := eqv_trans (add_zero_eqv _) (hxneg e01)
    exact add_eqv_add t0 (eqv_trans (add_eqv_add t1 (add_eqv_add t2 t3)) (zero_add_eqv _))
  -- Row 1: all zeros
  have r1 : eqv (add (mul (mul zero a) x)
                (add (mul (mul zero one) zero)
                (add (mul (mul zero e10) (neg one))
                (add (mul (mul zero e11) (neg one)) zero)))) zero := by
    have t0 := h0z a x
    have t1 := h0z one zero
    have t2 := h0z e10 (neg one)
    have t3 := eqv_trans (add_zero_eqv _) (h0z e11 (neg one))
    exact eqv_trans (add_eqv_add t0 (add_eqv_add t1 (add_eqv_add t2 t3)))
      (eqv_trans (zero_add_eqv _) (eqv_trans (zero_add_eqv _) (zero_add_eqv _)))
  -- Row 2: (-1)*e00*x + (-1)*e10*0 + (-1)*1*(-1) + (-1)*b*(-1) + 0 = -x*e00 + (1 + b)
  have r2 : eqv (add (mul (mul (neg one) e00) x)
                (add (mul (mul (neg one) e10) zero)
                (add (mul (mul (neg one) one) (neg one))
                (add (mul (mul (neg one) b) (neg one)) zero))))
                (add (neg (mul x e00)) (add one b)) := by
    have t0 := hnegx e00
    have t1 := hz0 (neg one) e10
    have t2 := hnn one
    have t3 := eqv_trans (add_zero_eqv _) (hnn b)
    exact add_eqv_add t0 (eqv_trans (add_eqv_add t1 (add_eqv_add t2 t3)) (zero_add_eqv _))
  -- Row 3: (-1)*e01*x + (-1)*e11*0 + (-1)*b*(-1) + (-1)*1*(-1) + 0 = -x*e01 + (b + 1)
  have r3 : eqv (add (mul (mul (neg one) e01) x)
                (add (mul (mul (neg one) e11) zero)
                (add (mul (mul (neg one) b) (neg one))
                (add (mul (mul (neg one) one) (neg one)) zero))))
                (add (neg (mul x e01)) (add b one)) := by
    have t0 := hnegx e01
    have t1 := hz0 (neg one) e11
    have t2 := hnn b
    have t3 := eqv_trans (add_zero_eqv _) (hnn one)
    exact add_eqv_add t0 (eqv_trans (add_eqv_add t1 (add_eqv_add t2 t3)) (zero_add_eqv _))
  have hrows : eqv (add (add (sq x) (add (neg (mul x e00)) (neg (mul x e01))))
                        (add zero (add (add (neg (mul x e00)) (add one b))
                                       (add (add (neg (mul x e01)) (add b one)) zero))))
                   (add (add (sq x) (neg (mul B (add e00 e01)))) (add two (mul two b))) := by
    have s_clean := add_eqv_add (eqv_refl (add (sq x) (add (neg (mul x e00)) (neg (mul x e01)))))
      (eqv_trans (zero_add_eqv (add (add (neg (mul x e00)) (add one b))
                                    (add (add (neg (mul x e01)) (add b one)) zero)))
        (add_eqv_add (eqv_refl (add (neg (mul x e00)) (add one b)))
                     (add_zero_eqv (add (neg (mul x e01)) (add b one)))))
    -- Group negative x terms and (1+b)+(b+1)
    have h2e : eqv (add (add (neg (mul x e00)) (neg (mul x e01)))
                        (add (neg (mul x e00)) (neg (mul x e01))))
                   (neg (mul B (add e00 e01))) := by
      have ha : eqv (add (neg (mul x e00)) (neg (mul x e01))) (neg (mul x (add e00 e01))) := by
        have hna : eqv (neg (add (mul x e00) (mul x e01))) (add (neg (mul x e00)) (neg (mul x e01))) := by
          unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
        exact eqv_trans (eqv_symm hna) (neg_eqv_neg (eqv_symm (mul_add_eqv x e00 e01)))
      have hdup : ∀ q : RatQ, eqv (add (neg q) (neg q)) (neg (mul two q)) := fun q => by
        unfold eqv add neg mul two ofInt; dsimp only
        simp only [Int.one_mul]
        rw [← Int.add_mul, ← Int.neg_add, ← int_two_mul, Int.mul_assoc]
      have hb := eqv_trans (add_eqv_add ha ha) (hdup (mul x (add e00 e01)))
      have hc := neg_eqv_neg (eqv_trans (eqv_symm (mul_assoc_eqv two x (add e00 e01)))
        (mul_eqv_mul h2x (eqv_refl (add e00 e01))))
      exact eqv_trans hb hc
    have h2b : eqv (add (add one b) (add b one)) (add two (mul two b)) := by
      have s1 := add_eqv_add (eqv_refl (add one b)) (add_comm_eqv b one)
      have h12 : eqv (add one one) two := by decide
      have hb2 : eqv (add b b) (mul two b) := by
        unfold eqv add mul two ofInt; dsimp only
        simp only [Int.one_mul]
        rw [← Int.add_mul, ← int_two_mul, Int.mul_assoc]
      have p4 : eqv (add (add one b) (add one b)) (add (add one one) (add b b)) := by
        have q1 := add_assoc_eqv one b (add one b)
        have q2 := add_eqv_add (eqv_refl one) (eqv_symm (add_assoc_eqv b one b))
        have q3 := add_eqv_add (eqv_refl one) (add_eqv_add (add_comm_eqv b one) (eqv_refl b))
        have q4 := add_eqv_add (eqv_refl one) (add_assoc_eqv one b b)
        have q5 := eqv_symm (add_assoc_eqv one one (add b b))
        exact eqv_trans q1 (eqv_trans q2 (eqv_trans q3 (eqv_trans q4 q5)))
      exact eqv_trans s1 (eqv_trans p4 (add_eqv_add h12 hb2))
    -- Rearrange (sq x + p) + ((q1 + r1) + (q2 + r2)) -> (sq x + (p + (q1 + q2))) + (r1 + r2)
    have hre : ∀ a0 p q1 r1 q2 r2 : RatQ,
        eqv (add (add a0 p) (add (add q1 r1) (add q2 r2)))
            (add (add a0 (add p (add q1 q2))) (add r1 r2)) := by
      intro a0 p q1 r1 q2 r2
      have hqr : eqv (add (add q1 r1) (add q2 r2)) (add (add q1 q2) (add r1 r2)) := by
        have t1 := add_assoc_eqv q1 r1 (add q2 r2)
        have t2 := add_eqv_add (eqv_refl q1) (eqv_symm (add_assoc_eqv r1 q2 r2))
        have t3 := add_eqv_add (eqv_refl q1) (add_eqv_add (add_comm_eqv r1 q2) (eqv_refl r2))
        have t4 := add_eqv_add (eqv_refl q1) (add_assoc_eqv q2 r1 r2)
        have t5 := eqv_symm (add_assoc_eqv q1 q2 (add r1 r2))
        exact eqv_trans t1 (eqv_trans t2 (eqv_trans t3 (eqv_trans t4 t5)))
      have u1 := add_eqv_add (eqv_refl (add a0 p)) hqr
      have u2 := eqv_symm (add_assoc_eqv (add a0 p) (add q1 q2) (add r1 r2))
      have u3 := add_eqv_add (add_assoc_eqv a0 p (add q1 q2)) (eqv_refl (add r1 r2))
      exact eqv_trans u1 (eqv_trans u2 u3)
    exact eqv_trans s_clean (eqv_trans (hre _ _ _ _ _ _)
      (add_eqv_add (add_eqv_add (eqv_refl (sq x)) h2e) h2b))
  exact eqv_trans (add_eqv_add r0 (add_eqv_add r1 (add_eqv_add r2 (add_eqv_add r3 (eqv_refl zero))))) hrows

/-- Explicit evaluation of `u₁ᵀ Γ u₁ = (B/2)² - B(e10 - e11) + 2 - 2b`. -/
theorem quadFin_chshU1 (a b e00 e01 e10 e11 B : RatQ) :
    eqv (quadFin (chshGram a b e00 e01 e10 e11) (chshU1 B))
        (add (add (sq (mul half B)) (neg (mul B (sub e10 e11))))
             (add two (neg (mul two b)))) := by
  let x := mul half B
  have h2x : eqv (mul two x) B := by
    have s1 := eqv_symm (mul_assoc_eqv two half B)
    have s2 : eqv (mul two half) one := by decide
    exact eqv_trans s1 (eqv_trans (mul_eqv_mul s2 (eqv_refl B)) (one_mul_eqv B))
  have hxneg : ∀ e : RatQ, eqv (mul (mul x e) (neg one)) (neg (mul x e)) := fun e =>
    eqv_trans (mul_neg_eqv _ one) (neg_eqv_neg (mul_one_eqv _))
  have hxpos : ∀ e : RatQ, eqv (mul (mul x e) one) (mul x e) := fun e => mul_one_eqv _
  have hnegx : ∀ e : RatQ, eqv (mul (mul (neg one) e) x) (neg (mul x e)) := fun e => by
    have s1 := mul_eqv_mul (eqv_trans (neg_mul_eqv one e) (neg_eqv_neg (one_mul_eqv e))) (eqv_refl x)
    exact eqv_trans s1 (eqv_trans (neg_mul_eqv e x) (neg_eqv_neg (mul_comm_eqv e x)))
  have hposx : ∀ e : RatQ, eqv (mul (mul one e) x) (mul x e) := fun e =>
    eqv_trans (mul_eqv_mul (one_mul_eqv e) (eqv_refl x)) (mul_comm_eqv e x)
  have hnn : ∀ c : RatQ, eqv (mul (mul (neg one) c) (neg one)) c := fun c => by
    have s1 := mul_eqv_mul (eqv_trans (neg_mul_eqv one c) (neg_eqv_neg (one_mul_eqv c))) (eqv_refl (neg one))
    have s2 := eqv_trans (neg_mul_eqv c (neg one)) (neg_eqv_neg (eqv_trans (mul_neg_eqv c one) (neg_eqv_neg (mul_one_eqv c))))
    have hnn_id : eqv (neg (neg c)) c := by
      unfold eqv neg; dsimp only; rw [Int.neg_neg]
    exact eqv_trans s1 (eqv_trans s2 hnn_id)
  have hnp : ∀ c : RatQ, eqv (mul (mul (neg one) c) one) (neg c) := fun c =>
    eqv_trans (mul_one_eqv _) (eqv_trans (neg_mul_eqv one c) (neg_eqv_neg (one_mul_eqv c)))
  have hpn : ∀ c : RatQ, eqv (mul (mul one c) (neg one)) (neg c) := fun c =>
    eqv_trans (mul_eqv_mul (one_mul_eqv c) (eqv_refl (neg one)))
      (eqv_trans (mul_neg_eqv c one) (neg_eqv_neg (mul_one_eqv c)))
  have hpp : ∀ c : RatQ, eqv (mul (mul one c) one) c := fun c =>
    eqv_trans (mul_one_eqv _) (one_mul_eqv c)
  have hz0 : ∀ c d : RatQ, eqv (mul (mul c d) zero) zero := fun _ _ => mul_zero_eqv _
  have h0z : ∀ c d : RatQ, eqv (mul (mul zero c) d) zero := fun _ _ =>
    eqv_trans (mul_eqv_mul (zero_mul_eqv _) (eqv_refl _)) (zero_mul_eqv _)
  unfold quadFin bilinFin sumFin chshGram chshU1
  dsimp only [Fin.succ]
  -- Row 0: all zeros
  have r0 : eqv (add (mul (mul zero one) zero)
                (add (mul (mul zero a) x)
                (add (mul (mul zero e00) (neg one))
                (add (mul (mul zero e01) one) zero)))) zero := by
    have t0 := h0z one zero
    have t1 := h0z a x
    have t2 := h0z e00 (neg one)
    have t3 := eqv_trans (add_zero_eqv _) (h0z e01 one)
    exact eqv_trans (add_eqv_add t0 (add_eqv_add t1 (add_eqv_add t2 t3)))
      (eqv_trans (zero_add_eqv _) (eqv_trans (zero_add_eqv _) (zero_add_eqv _)))
  -- Row 1: 0 + x^2 + (-x*e10) + x*e11
  have r1 : eqv (add (mul (mul x a) zero)
                (add (mul (mul x one) x)
                (add (mul (mul x e10) (neg one))
                (add (mul (mul x e11) one) zero))))
                (add (sq x) (add (neg (mul x e10)) (mul x e11))) := by
    have t0 := hz0 x a
    have t1 := mul_eqv_mul (mul_one_eqv x) (eqv_refl x)
    have t2 := hxneg e10
    have t3 := eqv_trans (add_zero_eqv _) (hxpos e11)
    exact eqv_trans (add_eqv_add t0 (add_eqv_add t1 (add_eqv_add t2 t3))) (zero_add_eqv _)
  -- Row 2: 0 + (-x*e10) + (1 + (-b))
  have r2 : eqv (add (mul (mul (neg one) e00) zero)
                (add (mul (mul (neg one) e10) x)
                (add (mul (mul (neg one) one) (neg one))
                (add (mul (mul (neg one) b) one) zero))))
                (add (neg (mul x e10)) (add one (neg b))) := by
    have t0 := hz0 (neg one) e00
    have t1 := hnegx e10
    have t2 := hnn one
    have t3 := eqv_trans (add_zero_eqv _) (hnp b)
    exact eqv_trans (add_eqv_add t0 (add_eqv_add t1 (add_eqv_add t2 t3))) (zero_add_eqv _)
  -- Row 3: 0 + (x*e11) + ((-b) + 1)
  have r3 : eqv (add (mul (mul one e01) zero)
                (add (mul (mul one e11) x)
                (add (mul (mul one b) (neg one))
                (add (mul (mul one one) one) zero))))
                (add (mul x e11) (add (neg b) one)) := by
    have t0 := hz0 one e01
    have t1 := hposx e11
    have t2 := hpn b
    have t3 := eqv_trans (add_zero_eqv _) (hpp one)
    exact eqv_trans (add_eqv_add t0 (add_eqv_add t1 (add_eqv_add t2 t3))) (zero_add_eqv _)
  have hrows : eqv (add zero (add (add (sq x) (add (neg (mul x e10)) (mul x e11)))
                        (add (add (neg (mul x e10)) (add one (neg b)))
                             (add (add (mul x e11) (add (neg b) one)) zero))))
                   (add (add (sq x) (neg (mul B (sub e10 e11)))) (add two (neg (mul two b)))) := by
    have s_clean := eqv_trans
      (zero_add_eqv (add (add (sq x) (add (neg (mul x e10)) (mul x e11)))
                         (add (add (neg (mul x e10)) (add one (neg b)))
                              (add (add (mul x e11) (add (neg b) one)) zero))))
      (add_eqv_add (eqv_refl (add (sq x) (add (neg (mul x e10)) (mul x e11))))
        (add_eqv_add (eqv_refl (add (neg (mul x e10)) (add one (neg b))))
                     (add_zero_eqv (add (mul x e11) (add (neg b) one)))))
    have h2e : eqv (add (add (neg (mul x e10)) (mul x e11))
                        (add (neg (mul x e10)) (mul x e11)))
                   (neg (mul B (sub e10 e11))) := by
      have ha : eqv (add (neg (mul x e10)) (mul x e11)) (neg (mul x (sub e10 e11))) := by
        unfold sub
        have h1 := mul_add_eqv x e10 (neg e11)
        have h2 := add_eqv_add (eqv_refl (mul x e10)) (mul_neg_eqv x e11)
        have h3 : eqv (neg (add (mul x e10) (neg (mul x e11))))
                      (add (neg (mul x e10)) (mul x e11)) := by
          unfold eqv neg add; dsimp only
          rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.neg_neg]
        exact eqv_trans (eqv_symm h3) (neg_eqv_neg (eqv_symm (eqv_trans h1 h2)))
      have hdup : ∀ q : RatQ, eqv (add (neg q) (neg q)) (neg (mul two q)) := fun q => by
        unfold eqv add neg mul two ofInt; dsimp only
        simp only [Int.one_mul]
        rw [← Int.add_mul, ← Int.neg_add, ← int_two_mul, Int.mul_assoc]
      have hb := eqv_trans (add_eqv_add ha ha) (hdup (mul x (sub e10 e11)))
      have hc := neg_eqv_neg (eqv_trans (eqv_symm (mul_assoc_eqv two x (sub e10 e11)))
        (mul_eqv_mul h2x (eqv_refl (sub e10 e11))))
      exact eqv_trans hb hc
    have h2b : eqv (add (add one (neg b)) (add (neg b) one)) (add two (neg (mul two b))) := by
      have s1 := add_eqv_add (eqv_refl (add one (neg b))) (add_comm_eqv (neg b) one)
      have h12 : eqv (add one one) two := by decide
      have hb2 : eqv (add (neg b) (neg b)) (neg (mul two b)) := by
        unfold eqv add neg mul two ofInt; dsimp only
        simp only [Int.one_mul]
        rw [← Int.add_mul, ← Int.neg_add, ← int_two_mul, Int.mul_assoc]
      have p4 : eqv (add (add one (neg b)) (add one (neg b))) (add (add one one) (add (neg b) (neg b))) := by
        have q1 := add_assoc_eqv one (neg b) (add one (neg b))
        have q2 := add_eqv_add (eqv_refl one) (eqv_symm (add_assoc_eqv (neg b) one (neg b)))
        have q3 := add_eqv_add (eqv_refl one) (add_eqv_add (add_comm_eqv (neg b) one) (eqv_refl (neg b)))
        have q4 := add_eqv_add (eqv_refl one) (add_assoc_eqv one (neg b) (neg b))
        have q5 := eqv_symm (add_assoc_eqv one one (add (neg b) (neg b)))
        exact eqv_trans q1 (eqv_trans q2 (eqv_trans q3 (eqv_trans q4 q5)))
      exact eqv_trans s1 (eqv_trans p4 (add_eqv_add h12 hb2))
    have hre : ∀ a0 p q1 r1 q2 r2 : RatQ,
        eqv (add (add a0 p) (add (add q1 r1) (add q2 r2)))
            (add (add a0 (add p (add q1 q2))) (add r1 r2)) := by
      intro a0 p q1 r1 q2 r2
      have hqr : eqv (add (add q1 r1) (add q2 r2)) (add (add q1 q2) (add r1 r2)) := by
        have t1 := add_assoc_eqv q1 r1 (add q2 r2)
        have t2 := add_eqv_add (eqv_refl q1) (eqv_symm (add_assoc_eqv r1 q2 r2))
        have t3 := add_eqv_add (eqv_refl q1) (add_eqv_add (add_comm_eqv r1 q2) (eqv_refl r2))
        have t4 := add_eqv_add (eqv_refl q1) (add_assoc_eqv q2 r1 r2)
        have t5 := eqv_symm (add_assoc_eqv q1 q2 (add r1 r2))
        exact eqv_trans t1 (eqv_trans t2 (eqv_trans t3 (eqv_trans t4 t5)))
      have u1 := add_eqv_add (eqv_refl (add a0 p)) hqr
      have u2 := eqv_symm (add_assoc_eqv (add a0 p) (add q1 q2) (add r1 r2))
      have u3 := add_eqv_add (add_assoc_eqv a0 p (add q1 q2)) (eqv_refl (add r1 r2))
      exact eqv_trans u1 (eqv_trans u2 u3)
    exact eqv_trans s_clean (eqv_trans (hre _ _ _ _ _ _)
      (add_eqv_add (add_eqv_add (eqv_refl (sq x)) h2e) h2b))
  exact eqv_trans (add_eqv_add r0 (add_eqv_add r1 (add_eqv_add r2 (add_eqv_add r3 (eqv_refl zero))))) hrows

/-- **EN4a Tsirelson SOS Identity (arXiv:2612.01706):**
    `u₀ᵀ Γ u₀ + u₁ᵀ Γ u₁ = 4 - B²/2` identically for all `a, b, e00, e01, e10, e11 ∈ Q`.
    Notice `a` is absent and `+2b - 2b = 0` cancels identically. -/
theorem chsh_npa_sos_identity (a b e00 e01 e10 e11 : RatQ) :
    let B := chshVal e00 e01 e10 e11
    eqv (add (quadFin (chshGram a b e00 e01 e10 e11) (chshU0 B))
             (quadFin (chshGram a b e00 e01 e10 e11) (chshU1 B)))
        (sub (ofInt 4) (mul half (sq B))) := by
  intro B
  have h0 := quadFin_chshU0 a b e00 e01 e10 e11 B
  have h1 := quadFin_chshU1 a b e00 e01 e10 e11 B
  have hsum := add_eqv_add h0 h1
  -- Pair terms: (sq (B/2) + sq (B/2)) + (-B(e00+e01) + -B(e10-e11)) + ((2 + 2b) + (2 - 2b))
  have hpair : ∀ s1 p1 q1 s2 p2 q2 : RatQ,
      eqv (add (add (add s1 p1) q1) (add (add s2 p2) q2))
          (add (add (add s1 s2) (add p1 p2)) (add q1 q2)) := by
    intro s1 p1 q1 s2 p2 q2
    have h2 : ∀ a1 b1 a2 b2 : RatQ,
        eqv (add (add a1 b1) (add a2 b2)) (add (add a1 a2) (add b1 b2)) := by
      intro a1 b1 a2 b2
      have r1 := add_assoc_eqv a1 b1 (add a2 b2)
      have r2 := add_eqv_add (eqv_refl a1) (eqv_symm (add_assoc_eqv b1 a2 b2))
      have r3 := add_eqv_add (eqv_refl a1) (add_eqv_add (add_comm_eqv b1 a2) (eqv_refl b2))
      have r4 := add_eqv_add (eqv_refl a1) (add_assoc_eqv a2 b1 b2)
      have r5 := eqv_symm (add_assoc_eqv a1 a2 (add b1 b2))
      exact eqv_trans r1 (eqv_trans r2 (eqv_trans r3 (eqv_trans r4 r5)))
    exact eqv_trans (h2 (add s1 p1) q1 (add s2 p2) q2)
      (add_eqv_add (h2 s1 p1 s2 p2) (eqv_refl (add q1 q2)))
  have hsq : eqv (add (sq (mul half B)) (sq (mul half B))) (mul half (sq B)) := by
    unfold eqv add sq mul half
    dsimp only
    simp only [Int.one_mul]
    rw [← Int.add_mul, ← int_two_mul]
    have h4 : (2 * B.den) * (2 * B.den) = 2 * (2 * (B.den * B.den)) := by
      rw [int_mul_four 2 B.den 2 B.den, Int.mul_assoc 2 2 (B.den * B.den)]
    rw [h4]
    rw [Int.mul_assoc 2 (B.num * B.num) (2 * (2 * (B.den * B.den))),
        Int.mul_assoc 2 (B.num * B.num * (2 * (2 * (B.den * B.den)))) (2 * (B.den * B.den))]
    -- Goal: 2 * (B.num*B.num * (2*(2*(B.den*B.den))) * (2*(B.den*B.den)))
    --     = B.num*B.num * (2*(2*(B.den*B.den)) * (2*(2*(B.den*B.den))))
    rw [Int.mul_assoc (B.num * B.num) (2 * (2 * (B.den * B.den))) (2 * (B.den * B.den)),
        Int.mul_left_comm 2 (B.num * B.num),
        Int.mul_left_comm 2 (2 * (2 * (B.den * B.den)))]
  have hBsum : eqv (add (add e00 e01) (sub e10 e11)) B := by
    unfold chshVal sub at *
    exact eqv_symm (add_assoc_eqv (add e00 e01) e10 (neg e11))
  have hnegB : eqv (add (neg (mul B (add e00 e01))) (neg (mul B (sub e10 e11)))) (neg (sq B)) := by
    have hna : eqv (neg (add (mul B (add e00 e01)) (mul B (sub e10 e11))))
                   (add (neg (mul B (add e00 e01))) (neg (mul B (sub e10 e11)))) := by
      unfold eqv neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
    exact eqv_trans (eqv_symm hna)
      (neg_eqv_neg (eqv_trans (eqv_symm (mul_add_eqv B _ _)) (mul_eqv_mul (eqv_refl B) hBsum)))
  have hfour : eqv (add (add two (mul two b)) (add two (neg (mul two b)))) (ofInt 4) := by
    have h2 : eqv (add (add two (mul two b)) (add two (neg (mul two b))))
                  (add (add two two) (add (mul two b) (neg (mul two b)))) := by
      have r1 := add_assoc_eqv two (mul two b) (add two (neg (mul two b)))
      have r2 := add_eqv_add (eqv_refl two) (eqv_symm (add_assoc_eqv (mul two b) two (neg (mul two b))))
      have r3 := add_eqv_add (eqv_refl two)
        (add_eqv_add (add_comm_eqv (mul two b) two) (eqv_refl (neg (mul two b))))
      have r4 := add_eqv_add (eqv_refl two) (add_assoc_eqv two (mul two b) (neg (mul two b)))
      have r5 := eqv_symm (add_assoc_eqv two two (add (mul two b) (neg (mul two b))))
      exact eqv_trans r1 (eqv_trans r2 (eqv_trans r3 (eqv_trans r4 r5)))
    have h22 : eqv (add two two) (ofInt 4) := by decide
    have hbc : eqv (add (mul two b) (neg (mul two b))) zero := by
      unfold eqv add neg zero ofInt; dsimp only
      simp only [Int.mul_one, Int.zero_mul, Int.neg_mul, int_add_neg_cancel]
    exact eqv_trans h2 (eqv_trans (add_eqv_add h22 hbc) (add_zero_eqv _))
  have hhalf_sub : eqv (add (mul half (sq B)) (neg (sq B))) (neg (mul half (sq B))) := by
    let Q := sq B
    change eqv (add (mul half Q) (neg Q)) (neg (mul half Q))
    unfold eqv add neg mul half
    dsimp only
    simp only [Int.one_mul, Int.neg_mul]
    have h2 : Q.num * Q.den + -(Q.num * (2 * Q.den)) = -(Q.num * Q.den) := by
      rw [← Int.mul_assoc Q.num 2 Q.den, Int.mul_comm Q.num 2, Int.mul_assoc 2 Q.num Q.den,
          int_two_mul, Int.neg_add, ← Int.add_assoc, int_add_neg_cancel, Int.zero_add]
    rw [h2, Int.neg_mul, Int.mul_assoc Q.num Q.den (2 * Q.den), Int.mul_comm Q.den (2 * Q.den)]
  have hfin : eqv (add (add (mul half (sq B)) (neg (sq B))) (ofInt 4))
                  (sub (ofInt 4) (mul half (sq B))) :=
    eqv_trans (add_eqv_add hhalf_sub (eqv_refl (ofInt 4))) (add_comm_eqv _ (ofInt 4))
  exact eqv_trans hsum (eqv_trans (hpair _ _ _ _ _ _)
    (eqv_trans (add_eqv_add (add_eqv_add hsq hnegB) hfour) hfin))

/-- **EN4a Pure-`Q` Tsirelson Bound (`B² ≤ 8`):** Any PSD level-1 NPA CHSH Gram matrix satisfies
    `B² ≤ 8` (exact zero-sqrt proof of `|B| ≤ 2√2`). -/
theorem chsh_tsirelson_sq_le_eight (a b e00 e01 e10 e11 : RatQ)
    (hpsd : ∀ v : Fin 4 → RatQ, le zero (quadFin (chshGram a b e00 e01 e10 e11) v)) :
    le (sq (chshVal e00 e01 e10 e11)) (ofInt 8) := by
  let B := chshVal e00 e01 e10 e11
  have hsum_nn : le zero (add (quadFin (chshGram a b e00 e01 e10 e11) (chshU0 B))
                              (quadFin (chshGram a b e00 e01 e10 e11) (chshU1 B))) :=
    add_nonneg (hpsd (chshU0 B)) (hpsd (chshU1 B))
  have hgap_nn : le zero (sub (ofInt 4) (mul half (sq B))) :=
    le_trans hsum_nn (le_of_eqv (chsh_npa_sos_identity a b e00 e01 e10 e11))
  have hhalf_le : le (mul half (sq B)) (ofInt 4) := (sub_nonneg_iff _ _).mp hgap_nn
  have hmul2 := mul_le_mul_of_nonneg_left (by decide : le zero two) hhalf_le
  have hl : eqv (mul two (mul half (sq B))) (sq B) := by
    have h1 := eqv_symm (mul_assoc_eqv two half (sq B))
    have h2 : eqv (mul two half) one := by decide
    exact eqv_trans h1 (eqv_trans (mul_eqv_mul h2 (eqv_refl (sq B))) (one_mul_eqv (sq B)))
  have hr : eqv (mul two (ofInt 4)) (ofInt 8) := by decide
  exact le_trans (le_of_eqv (eqv_symm hl)) (le_trans hmul2 (le_of_eqv hr))

/-- **BUG4a (PR-Box Refutation):** The Popescu–Rohrlich box `(e00, e01, e10, e11) = (1, 1, 1, -1)`
    has `B = 4`, `u₀ᵀ Γ u₀ + u₁ᵀ Γ u₁ = -4 < 0`, refuting PSD for every choice of `(a, b)`. -/
theorem pr_box_not_psd (a b : RatQ) :
    ¬ (∀ v : Fin 4 → RatQ, le zero (quadFin (chshGram a b one one one (neg one)) v)) := by
  intro hpsd
  have hle := chsh_tsirelson_sq_le_eight a b one one one (neg one) hpsd
  have hlt : lt (ofInt 8) (sq (chshVal one one one (neg one))) := by decide
  exact not_le_of_lt hlt hle

/-- Explicit rational PR-box negative SOS witness value `-4 < 0`. -/
theorem bug4a_pr_box_sos_value_neg :
    let B := chshVal one one one (neg one)
    eqv B (ofInt 4) ∧
    eqv (sub (ofInt 4) (mul half (sq B))) (ofInt (-4)) ∧
    lt (sub (ofInt 4) (mul half (sq B))) zero := by
  decide

/-- Rational quantum CHSH witness `e00 = e01 = e10 = 7/10, e11 = -7/10` (`B = 14/5 = 2.8`),
    strictly violating the classical Bell bound `B² = 4` (`196/25 > 4`) while obeying Tsirelson
    `196/25 ≤ 8` with an explicit exact `LDL^T` certificate `d = (1, 1, 1/50, 1/50) > 0`. -/
def chshQuantumL : Fin 4 → Fin 4 → RatQ
  | ⟨0, _⟩, ⟨0, _⟩ => one
  | ⟨1, _⟩, ⟨1, _⟩ => one
  | ⟨2, _⟩, ⟨0, _⟩ => mkQ 7 10
  | ⟨2, _⟩, ⟨1, _⟩ => mkQ 7 10
  | ⟨2, _⟩, ⟨2, _⟩ => one
  | ⟨3, _⟩, ⟨0, _⟩ => mkQ 7 10
  | ⟨3, _⟩, ⟨1, _⟩ => mkQ (-7) 10
  | ⟨3, _⟩, ⟨3, _⟩ => one
  | _, _ => zero

def chshQuantumD : Fin 4 → RatQ
  | ⟨0, _⟩ => one
  | ⟨1, _⟩ => one
  | ⟨2, _⟩ => mkQ 1 50
  | ⟨3, _⟩ => mkQ 1 50

theorem chsh_rational_quantum_ldlt_psd :
    IsLDLT (chshGram zero zero (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10))
           chshQuantumL chshQuantumD ∧
    (∀ k : Fin 4, lt zero (chshQuantumD k)) ∧
    lt (ofInt 4) (sq (chshVal (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10))) ∧
    le (sq (chshVal (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10))) (ofInt 8) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;> decide
  · refine fin4_forall ?_ ?_ ?_ ?_ <;> decide

/-! ### Exact Threshold-Mixing Reduction (`EN4b`, arXiv:2510.04943 Thm. 1) -/

/-- High-threshold branch (`θ ≥ 1/2`): `ω' = ω / (2θ)`. -/
def thresholdMixHigh (omega theta : RatQ) : RatQ :=
  div omega (mul two theta)

/-- Low-threshold branch (`θ < 1/2`): `ω' = 1 - (1 - ω) / (2(1 - θ))`. -/
def thresholdMixLow (omega theta : RatQ) : RatQ :=
  sub one (div (sub one omega) (mul two (sub one theta)))

/-- Unified Theorem 1 threshold-mixing map `ω ↦ ω'`. -/
def thresholdMix (omega theta : RatQ) : RatQ :=
  if leB half theta then thresholdMixHigh omega theta else thresholdMixLow omega theta

private theorem div_mul_cancel_eqv {a b : RatQ} (hb : lt zero b) :
    eqv (mul (div a b) b) a := by
  have hb_pos : 0 < b.num := (zero_lt_iff b).mp hb
  unfold div inv
  have hpos : b.num > 0 := hb_pos
  simp only [hpos, ↓reduceDIte]
  unfold eqv mul; dsimp only
  rw [Int.mul_assoc (a.num * b.den) b.num a.den,
      Int.mul_comm b.num a.den,
      ← Int.mul_assoc (a.num * b.den) a.den b.num,
      Int.mul_assoc a.num b.den a.den,
      Int.mul_comm b.den a.den,
      ← Int.mul_assoc a.num a.den b.den,
      Int.mul_assoc (a.num * a.den) b.den b.num,
      Int.mul_comm b.den b.num,
      Int.mul_assoc a.num a.den (b.num * b.den),
      ← Int.mul_assoc a.den b.num b.den]

private theorem le_of_mul_pos_right {a b c : RatQ} (hc : lt zero c)
    (h : le (mul a c) (mul b c)) : le a b := by
  if hab : leB a b = true then
    exact (leB_iff a b).mp hab
  else
    have hba : lt b a := by
      unfold leB at hab
      unfold lt
      exact Int.lt_of_not_ge (fun hle => hab (decide_eq_true hle))
    have hlt : lt (mul b c) (mul a c) := by
      have hpos := mul_pos ((sub_pos_iff a b).mpr hba) hc
      have hdist : eqv (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
        unfold sub
        have s1 := mul_comm_eqv (add a (neg b)) c
        have s2 := mul_add_eqv c a (neg b)
        have s3 := add_eqv_add (mul_comm_eqv c a) (eqv_trans (mul_neg_eqv c b) (neg_eqv_neg (mul_comm_eqv c b)))
        exact eqv_trans s1 (eqv_trans s2 s3)
      exact (sub_pos_iff _ _).mp (lt_of_lt_of_le hpos (le_of_eqv hdist))
    exact False.elim (not_le_of_lt hlt h)

private theorem lt_of_mul_pos_right {a b c : RatQ} (hc : lt zero c)
    (h : lt (mul a c) (mul b c)) : lt a b := by
  if hab : ltB a b = true then
    exact (ltB_iff a b).mp hab
  else
    have hba : le b a := by
      unfold ltB at hab
      unfold le
      exact Int.not_lt.mp (fun hlt => hab (decide_eq_true hlt))
    have hle := mul_le_mul_of_nonneg_right (le_of_lt hc) hba
    exact False.elim (not_le_of_lt h hle)

private theorem mul_lt_mul_of_pos_right {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul a c) (mul b c) := by
  have hpos := mul_pos ((sub_pos_iff b a).mpr hab) hc
  have hdist : eqv (mul (sub b a) c) (sub (mul b c) (mul a c)) := by
    unfold sub
    have s1 := mul_comm_eqv (add b (neg a)) c
    have s2 := mul_add_eqv c b (neg a)
    have s3 := add_eqv_add (mul_comm_eqv c b) (eqv_trans (mul_neg_eqv c a) (neg_eqv_neg (mul_comm_eqv c a)))
    exact eqv_trans s1 (eqv_trans s2 s3)
  exact (sub_pos_iff _ _).mp (lt_of_lt_of_le hpos (le_of_eqv hdist))

/-- **EN4b High Branch Range (`θ ≥ 1/2`):** `0 ≤ ω ≤ 1` implies `0 ≤ ω/(2θ) ≤ 1`. -/
theorem threshold_mix_high_range {omega theta : RatQ}
    (hw0 : le zero omega) (hw1 : le omega one) (hth : le half theta) :
    le zero (thresholdMixHigh omega theta) ∧ le (thresholdMixHigh omega theta) one := by
  have hth_pos : lt zero theta := lt_of_lt_of_le (by decide : lt zero half) hth
  have h2t_pos : lt zero (mul two theta) := mul_pos (by decide : lt zero two) hth_pos
  have h1_le_2t : le one (mul two theta) := by
    have h1 : eqv one (mul two half) := by decide
    exact le_trans (le_of_eqv h1) (mul_le_mul_of_nonneg_left (by decide : le zero two) hth)
  have hmul_eq := div_mul_cancel_eqv (a := omega) h2t_pos
  refine ⟨?_, ?_⟩
  · refine le_of_mul_pos_right h2t_pos ?_
    exact le_trans (le_of_eqv (zero_mul_eqv _)) (le_trans hw0 (le_of_eqv (eqv_symm hmul_eq)))
  · refine le_of_mul_pos_right h2t_pos ?_
    exact le_trans (le_of_eqv hmul_eq) (le_trans hw1 (le_trans h1_le_2t (le_of_eqv (eqv_symm (one_mul_eqv _)))))

/-- **EN4b High Branch Equivalence (`θ ≥ 1/2`):** `ω > θ ↔ ω/(2θ) > 1/2`. -/
theorem threshold_mix_high_iff {omega theta : RatQ} (hth : le half theta) :
    lt theta omega ↔ lt half (thresholdMixHigh omega theta) := by
  have hth_pos : lt zero theta := lt_of_lt_of_le (by decide : lt zero half) hth
  have h2t_pos : lt zero (mul two theta) := mul_pos (by decide : lt zero two) hth_pos
  have hmul_eq := div_mul_cancel_eqv (a := omega) h2t_pos
  have hhalf_2t : eqv (mul half (mul two theta)) theta := by
    have s1 := eqv_symm (mul_assoc_eqv half two theta)
    have s2 : eqv (mul half two) one := by decide
    exact eqv_trans s1 (eqv_trans (mul_eqv_mul s2 (eqv_refl theta)) (one_mul_eqv theta))
  constructor
  · intro h
    refine lt_of_mul_pos_right h2t_pos ?_
    exact lt_of_le_of_lt (le_of_eqv hhalf_2t) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hmul_eq)))
  · intro h
    have hmul := mul_lt_mul_of_pos_right h2t_pos h
    exact lt_of_le_of_lt (le_of_eqv (eqv_symm hhalf_2t)) (lt_of_lt_of_le hmul (le_of_eqv hmul_eq))

/-- **EN4b Low Branch Range (`θ < 1/2`):** `0 ≤ ω ≤ 1` implies `0 ≤ 1 - (1-ω)/(2(1-θ)) ≤ 1`. -/
theorem threshold_mix_low_range {omega theta : RatQ}
    (hw0 : le zero omega) (hw1 : le omega one) (hth : lt theta half) :
    le zero (thresholdMixLow omega theta) ∧ le (thresholdMixLow omega theta) one := by
  have h1t_ge : le half (sub one theta) := by
    have hgt : lt half (sub one theta) := by
      have h1 : lt (sub one half) (sub one theta) := by
        unfold lt sub add neg one half ofInt; dsimp only
        simp only [Int.mul_one, Int.one_mul]
        unfold lt half at hth; dsimp only at hth
        simp only [Int.one_mul] at hth
        have hadd : theta.den + theta.num * 2 < theta.den + theta.den :=
          Int.add_lt_add_left hth theta.den
        have hsub := Int.sub_lt_sub_right hadd (theta.num * 2)
        rw [Int.add_sub_cancel] at hsub
        have h2 : (theta.den + -theta.num) * 2 = theta.den + theta.den - theta.num * 2 := by
          rw [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.mul_comm theta.den 2, int_two_mul]
        have h21 : (2 : Int) + -1 = 1 := rfl
        rw [h2, h21, Int.one_mul]; exact hsub
      exact lt_of_le_of_lt (by decide : le half (sub one half)) h1
    exact le_of_lt hgt
  have h1w0 : le zero (sub one omega) := (sub_nonneg_iff one omega).mpr hw1
  have h1w1 : le (sub one omega) one := by
    have hdiff : eqv (sub one (sub one omega)) omega := by
      unfold eqv sub add neg one ofInt; dsimp only
      simp only [Int.mul_one, Int.one_mul, Int.neg_add, Int.neg_neg]
      rw [← Int.add_assoc, int_add_neg_cancel, Int.zero_add]
    exact (sub_nonneg_iff _ _).mp (le_trans hw0 (le_of_eqv (eqv_symm hdiff)))
  have hhigh := threshold_mix_high_range h1w0 h1w1 h1t_ge
  unfold thresholdMixLow thresholdMixHigh at *
  refine ⟨(sub_nonneg_iff one _).mpr hhigh.2, ?_⟩
  have hdiff : eqv (sub one (sub one (div (sub one omega) (mul two (sub one theta)))))
                   (div (sub one omega) (mul two (sub one theta))) := by
    unfold eqv sub add neg one ofInt; dsimp only
    simp only [Int.mul_one, Int.one_mul, Int.neg_add, Int.neg_neg]
    rw [← Int.add_assoc, int_add_neg_cancel, Int.zero_add]
  exact (sub_nonneg_iff _ _).mp (le_trans hhigh.1 (le_of_eqv (eqv_symm hdiff)))

/-- **EN4b Low Branch Equivalence (`θ < 1/2`):** `ω > θ ↔ 1 - (1-ω)/(2(1-θ)) > 1/2`. -/
theorem threshold_mix_low_iff {omega theta : RatQ} (hth : lt theta half) :
    lt theta omega ↔ lt half (thresholdMixLow omega theta) := by
  have h1t_pos : lt zero (sub one theta) :=
    lt_of_lt_of_le (by decide : lt zero half)
      (le_of_lt (by
        have h1 : lt (sub one half) (sub one theta) := by
          unfold lt sub add neg one half ofInt; dsimp only
          simp only [Int.mul_one, Int.one_mul]
          unfold lt half at hth; dsimp only at hth
          simp only [Int.one_mul] at hth
          -- 1 * (theta.den) < (theta.den - theta.num) * 2
          have h2t : theta.num * 2 < theta.den := hth
          have hadd : theta.den + theta.num * 2 < theta.den + theta.den :=
            Int.add_lt_add_left h2t theta.den
          have hsub := Int.sub_lt_sub_right hadd (theta.num * 2)
          rw [Int.add_sub_cancel] at hsub
          have h2 : (theta.den + -theta.num) * 2 = theta.den + theta.den - theta.num * 2 := by
            rw [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.mul_comm theta.den 2, int_two_mul]
          have h21 : (2 : Int) + -1 = 1 := rfl
          rw [h2, h21, Int.one_mul]; exact hsub
        exact lt_of_le_of_lt (by decide : le half (sub one half)) h1))
  have h2_1t_pos : lt zero (mul two (sub one theta)) := mul_pos (by decide : lt zero two) h1t_pos
  have hmul_eq := div_mul_cancel_eqv (a := sub one omega) h2_1t_pos
  have hhalf_eq : eqv (mul half (mul two (sub one theta))) (sub one theta) := by
    have s1 := eqv_symm (mul_assoc_eqv half two (sub one theta))
    have s2 : eqv (mul half two) one := by decide
    exact eqv_trans s1 (eqv_trans (mul_eqv_mul s2 (eqv_refl _)) (one_mul_eqv _))
  -- Equivalence: half < 1 - q ↔ q < half ↔ q * 2(1-theta) < half * 2(1-theta) ↔ 1-omega < 1-theta ↔ theta < omega
  have hsub_half : ∀ q : RatQ, lt half (sub one q) ↔ lt q half := by
    intro q
    constructor <;> intro h
    · unfold lt sub add neg one half ofInt at h; dsimp only at h
      simp only [Int.mul_one, Int.one_mul] at h
      unfold lt half; dsimp only; simp only [Int.one_mul]
      have h2 : (q.den + -q.num) * 2 = q.den + q.den - q.num * 2 := by
        rw [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.mul_comm q.den 2, int_two_mul]
      rw [h2] at h
      have h3 := Int.add_lt_add_right h (q.num * 2)
      rw [Int.sub_add_cancel] at h3
      have h3' : q.num * 2 + q.den < q.den + q.den := by
        rw [Int.add_comm (q.num * 2) q.den]; exact h3
      have h4 := Int.sub_lt_sub_right h3' q.den
      rw [Int.add_sub_cancel, Int.add_sub_cancel] at h4
      exact h4
    · unfold lt half at h; dsimp only at h; simp only [Int.one_mul] at h
      unfold lt sub add neg one half ofInt; dsimp only
      simp only [Int.mul_one, Int.one_mul]
      have h2 : (q.den + -q.num) * 2 = q.den + q.den - q.num * 2 := by
        rw [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.mul_comm q.den 2, int_two_mul]
      rw [h2]
      have h3 := Int.add_lt_add_left h q.den
      have h4 := Int.sub_lt_sub_right h3 (q.num * 2)
      rw [Int.add_sub_cancel] at h4
      exact h4
  have h1sub : lt theta omega ↔ lt (sub one omega) (sub one theta) := by
    constructor <;> intro h
    · unfold lt at h
      unfold lt sub add neg one ofInt; dsimp only
      simp only [Int.mul_one, Int.one_mul, Int.add_mul, Int.neg_mul]
      have hneg := Int.neg_lt_neg h
      have hadd := Int.add_lt_add_left hneg (omega.den * theta.den)
      have hc : omega.den * theta.den = theta.den * omega.den := Int.mul_comm omega.den theta.den
      rw [Int.mul_comm omega.num theta.den]
      conv at hadd => rhs; rw [hc]
      rw [Int.mul_comm omega.num theta.den] at hadd
      exact hadd
    · unfold lt sub add neg one ofInt at h; dsimp only at h
      simp only [Int.mul_one, Int.one_mul, Int.add_mul, Int.neg_mul] at h
      unfold lt
      have hc : omega.den * theta.den = theta.den * omega.den := Int.mul_comm omega.den theta.den
      rw [hc] at h
      have hneg := Int.lt_of_add_lt_add_left h
      have hpos := Int.neg_lt_neg hneg
      rw [Int.neg_neg, Int.neg_neg] at hpos
      exact hpos
  unfold thresholdMixLow
  rw [hsub_half, h1sub]
  constructor
  · intro h
    refine lt_of_mul_pos_right h2_1t_pos ?_
    exact lt_of_le_of_lt (le_of_eqv hmul_eq) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hhalf_eq)))
  · intro h
    have hmul := mul_lt_mul_of_pos_right h2_1t_pos h
    exact lt_of_le_of_lt (le_of_eqv (eqv_symm hmul_eq)) (lt_of_lt_of_le hmul (le_of_eqv hhalf_eq))

/-- **EN4b Unified Theorem 1 (arXiv:2510.04943):** For all `0 ≤ ω ≤ 1` and `θ ∈ [0, 1]`,
    `thresholdMix ω θ ∈ [0, 1]` and `ω > θ ↔ thresholdMix ω θ > 1/2`. -/
theorem threshold_mix_equivalence {omega theta : RatQ}
    (hw0 : le zero omega) (hw1 : le omega one) :
    le zero (thresholdMix omega theta) ∧
    le (thresholdMix omega theta) one ∧
    (lt theta omega ↔ lt half (thresholdMix omega theta)) := by
  unfold thresholdMix
  if h : leB half theta = true then
    simp only [h, ↓reduceIte]
    have hth : le half theta := (leB_iff half theta).mp h
    have hr := threshold_mix_high_range hw0 hw1 hth
    exact ⟨hr.1, hr.2, threshold_mix_high_iff hth⟩
  else
    simp only [h]
    have hth : lt theta half := by
      unfold leB at h; unfold lt
      exact Int.lt_of_not_ge (fun hle => h (decide_eq_true hle))
    have hr := threshold_mix_low_range hw0 hw1 hth
    exact ⟨hr.1, hr.2, threshold_mix_low_iff hth⟩

/-- **BUG4b:** Applying the high-threshold branch `ω / (2θ)` below `1/2` (at `ω = 1, θ = 1/4`)
    produces `ω' = 2 > 1` (invalid probability!), while `thresholdMix 1 (1/4) = 1 ∈ [0, 1]`. -/
theorem bug4b_wrong_branch_exceeds_one :
    eqv (thresholdMixHigh one (mkQ 1 4)) two ∧
    lt one (thresholdMixHigh one (mkQ 1 4)) ∧
    eqv (thresholdMix one (mkQ 1 4)) one := by
  decide

/-! ### Executable Boolean Gate & Soundness -/

/-- Exact certificate for an EN4 CHSH + threshold-mixing instance. -/
structure SyncNPACert where
  e00 : RatQ
  e01 : RatQ
  e10 : RatQ
  e11 : RatQ
  omega : RatQ
  theta : RatQ

/-- Fail-closed Boolean gate for EN4: Tsirelson bound `B² ≤ 8` and valid probability simplex
    `0 ≤ ω ≤ 1`, `0 ≤ θ ≤ 1`. -/
def verifySyncNPA (c : SyncNPACert) : Bool :=
  let B := chshVal c.e00 c.e01 c.e10 c.e11
  leB (sq B) (ofInt 8) && leB zero c.omega && leB c.omega one &&
  leB zero c.theta && leB c.theta one

/-- Soundness of `verifySyncNPA`: certified CHSH bound `B² ≤ 8` and valid threshold-mixing
    equivalence `0 ≤ ω' ≤ 1 ∧ (ω > θ ↔ ω' > 1/2)`. -/
theorem verifySyncNPA_sound (c : SyncNPACert) (hok : verifySyncNPA c = true) :
    le (sq (chshVal c.e00 c.e01 c.e10 c.e11)) (ofInt 8) ∧
    le zero (thresholdMix c.omega c.theta) ∧
    le (thresholdMix c.omega c.theta) one ∧
    (lt c.theta c.omega ↔ lt half (thresholdMix c.omega c.theta)) := by
  unfold verifySyncNPA at hok
  dsimp only at hok
  have h1 := Bool.and_eq_true _ _ |>.mp hok
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have h4 := Bool.and_eq_true _ _ |>.mp h3.1
  have hB := (leB_iff _ _).mp h4.1
  have hw0 := (leB_iff _ _).mp h4.2
  have hw1 := (leB_iff _ _).mp h3.2
  have hmix := threshold_mix_equivalence (theta := c.theta) hw0 hw1
  exact ⟨hB, hmix.1, hmix.2.1, hmix.2.2⟩

end SyncNPA
end EntangleCert
