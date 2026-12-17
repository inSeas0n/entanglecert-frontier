/-
  EntangleCert/RatQ.lean
  Pure-Init Lean 4.37.0 exact rational substrate, finite sums,
  realified Hermitian quadratic-form equivalence (arXiv:2609.09033 Lem. 1),
  and exact LDL^T PSD / strict-PD quadratic-form soundness.
  Zero Mathlib, zero Classical.choice, zero sorryAx, zero omega, zero ac_rfl.
-/

namespace EntangleCert

/-! ### Constructive `Int` Helper Lemmas (Zero `Classical.choice`) -/

theorem int_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem int_mul_four (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

theorem int_add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

theorem int_add_four (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d, ← Int.add_assoc]

theorem int_add_neg_cancel (a : Int) : a + -a = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]

theorem int_neg_add_cancel (a : Int) : -a + a = 0 := by
  rw [Int.add_comm, int_add_neg_cancel]

theorem int_le_iff_zero_le_add_neg (a b : Int) : b ≤ a ↔ 0 ≤ a + -b := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h (-b)
    rw [int_add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h b
    rw [Int.zero_add, Int.add_assoc, int_neg_add_cancel, Int.add_zero] at h1
    exact h1

theorem int_lt_iff_zero_lt_add_neg (a b : Int) : b < a ↔ 0 < a + -b := by
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h (-b)
    rw [int_add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h b
    rw [Int.zero_add, Int.add_assoc, int_neg_add_cancel, Int.add_zero] at h1
    exact h1

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hlt : x < 0 := Int.lt_of_not_ge h
    have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos (Int.le_of_lt hlt)
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

theorem int_pos_of_nonneg_of_ne_zero {x : Int} (hnn : 0 ≤ x) (hne : x ≠ 0) : 0 < x := by
  if h : 0 < x then
    exact h
  else
    have hle : x ≤ 0 := Int.not_lt.mp h
    exact False.elim (hne (Int.le_antisymm hle hnn))

theorem int_add_eq_zero_left {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 := by
  have h1 : a ≤ a + b := by
    have t := Int.add_le_add_left hb a
    rw [Int.add_zero] at t
    exact t
  rw [hab] at h1
  exact Int.le_antisymm h1 ha

theorem int_add_eq_zero_right {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : b = 0 := by
  rw [Int.add_comm] at hab
  exact int_add_eq_zero_left hb ha hab

theorem int_ofNat_natAbs_of_nonneg {x : Int} (h : 0 ≤ x) : ((x.natAbs : Nat) : Int) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) h)

theorem int_natAbs_pos_of_pos {x : Int} (h : 0 < x) : 0 < x.natAbs := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (Int.lt_irrefl 0 h)
    | succ k => exact Nat.zero_lt_succ k
  | negSucc n =>
    have hlt := Int.negSucc_lt_zero n
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans h hlt))

theorem int_ofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k => exact Int.ofNat_succ_pos k

theorem int_two_mul (a : Int) : 2 * a = a + a := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, Int.add_mul, Int.one_mul]

theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [int_two_mul, Int.neg_add]
  rw [Int.add_assoc (x * x), Int.add_comm (-(x * y)) (-(x * y) + y * y),
      ← Int.add_assoc (x * x), Int.add_comm (-(x * y)) (y * y),
      ← Int.add_assoc (x * x) (y * y), Int.add_assoc (x * x + y * y)]

theorem int_two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := int_mul_self_nonneg (x - y)
  rw [int_sq_sub, Int.sub_eq_add_neg] at h
  exact (int_le_iff_zero_le_add_neg (x * x + y * y) (2 * (x * y))).mpr h

/-- Exact rational number represented as `num / den` with strictly positive `Int` denominator. -/
structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatQ

def ofInt (n : Int) : RatQ :=
  ⟨n, 1, by decide⟩

def ofNat (n : Nat) : RatQ :=
  ⟨(n : Int), 1, by decide⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def two : RatQ := ofInt 2
def half : RatQ := ⟨1, 2, by decide⟩

/-- Reduce a rational number to lowest terms with strictly positive denominator.
    Uses a constructive decidable divisibility guard so `reduce` and `reduce_equiv`
    require zero `Classical.choice` and zero `Quot.sound`. -/
def reduce (q : RatQ) : RatQ :=
  let g : Int := (Nat.gcd q.num.natAbs q.den.natAbs : Int)
  if h : 0 < g ∧ (q.num / g) * g = q.num ∧ (q.den / g) * g = q.den ∧ 0 < q.den / g then
    ⟨q.num / g, q.den / g, h.2.2.2⟩
  else
    q

def mkQ (n d : Int) (hd : 0 < d := by decide) : RatQ :=
  reduce ⟨n, d, hd⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ :=
  mul a a

def abs (a : RatQ) : RatQ :=
  if a.num ≥ 0 then a else neg a

/-- Exact reciprocal for nonzero numerator (returns zero defensively if num = 0). -/
def inv (a : RatQ) : RatQ :=
  if h : a.num > 0 then
    ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then
    ⟨-a.den, -a.num, Int.neg_pos_of_neg h2⟩
  else
    zero

def div (a b : RatQ) : RatQ :=
  mul a (inv b)

/-- Semantic rational equality (cross-multiplied exact `Int` equality). -/
def eqv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact rational order `a ≤ b`. -/
def le (a b : RatQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational strict order `a < b`. -/
def lt (a b : RatQ) : Prop :=
  a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def eqvB (a b : RatQ) : Bool := decide (eqv a b)
def leB (a b : RatQ) : Bool := decide (le a b)
def ltB (a b : RatQ) : Bool := decide (lt a b)

theorem eqvB_iff (a b : RatQ) : eqvB a b = true ↔ eqv a b := decide_eq_true_iff
theorem leB_iff (a b : RatQ) : leB a b = true ↔ le a b := decide_eq_true_iff
theorem ltB_iff (a b : RatQ) : ltB a b = true ↔ lt a b := decide_eq_true_iff

instance : Add RatQ := ⟨add⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Neg RatQ := ⟨neg⟩

/-- Exact canonical `"p/q"` string representation (reduced). -/
def toFracString (q : RatQ) : String :=
  let r := reduce q
  if r.den == 1 then s!"{r.num}" else s!"{r.num}/{r.den}"

/-- Exact canonical `"p/q"` JSON string always including numerator and denominator. -/
def toPairJson (q : RatQ) : String :=
  let r := reduce q
  s!"\"{r.num}/{r.den}\""

/-- Finite sum over a list of rationals. -/
def sumList : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (sumList xs)

/-- Exact dot product of two rational lists. -/
def dotList : List RatQ → List RatQ → RatQ
  | [], _ => zero
  | _, [] => zero
  | x :: xs, y :: ys => add (mul x y) (dotList xs ys)

/-- Finite sum over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => zero
  | _ + 1, f => add (f 0) (sumFin (fun i => f i.succ))

/-- Bilinear form `x^T M y` on `Fin n`. -/
def bilinFin {n : Nat} (M : Fin n → Fin n → RatQ) (x y : Fin n → RatQ) : RatQ :=
  sumFin fun i => sumFin fun j => mul (mul (x i) (M i j)) (y j)

/-- Quadratic form `x^T M x` on `Fin n`. -/
def quadFin {n : Nat} (M : Fin n → Fin n → RatQ) (x : Fin n → RatQ) : RatQ :=
  bilinFin M x x

/-- Trace of an `n × n` rational matrix. -/
def traceFin {n : Nat} (M : Fin n → Fin n → RatQ) : RatQ :=
  sumFin fun i => M i i

/-! ### Core Arithmetic, Order, and Sum-of-Squares Theorems -/

theorem den_int_pos (q : RatQ) : (0 : Int) < q.den := q.den_pos

theorem den_int_ne_zero (q : RatQ) : q.den ≠ 0 := Int.ne_of_gt q.den_pos

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_mk_of_num_eq {a b D : Int} (hD : 0 < D) (h : a = b) :
    eqv ⟨a, D, hD⟩ ⟨b, D, hD⟩ := by
  rw [h]; exact eqv_refl _

theorem add_same_den (a b D : Int) (hD : 0 < D) :
    eqv (add ⟨a, D, hD⟩ ⟨b, D, hD⟩) ⟨a + b, D, hD⟩ := by
  unfold eqv add
  dsimp only
  rw [← Int.add_mul, Int.mul_assoc]

theorem sub_same_den (a b D : Int) (hD : 0 < D) :
    eqv (sub ⟨a, D, hD⟩ ⟨b, D, hD⟩) ⟨a - b, D, hD⟩ := by
  unfold eqv sub add neg
  dsimp only
  rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul, Int.mul_assoc]

theorem ofInt_mul_same_den (k a D : Int) (hD : 0 < D) :
    eqv (mul (ofInt k) ⟨a, D, hD⟩) ⟨k * a, D, hD⟩ := by
  unfold eqv mul ofInt
  dsimp only
  rw [Int.one_mul]

theorem neg_same_den (a D : Int) (hD : 0 < D) :
    neg ⟨a, D, hD⟩ = ⟨-a, D, hD⟩ := rfl

theorem scale_eqv (q : RatQ) (k : Int) (hk : 0 < k) :
    eqv q ⟨q.num * k, q.den * k, Int.mul_pos q.den_pos hk⟩ := by
  unfold eqv
  dsimp only
  rw [Int.mul_comm q.den k, ← Int.mul_assoc]

theorem eqv_of_den_eq {n D1 D2 : Int} (h1 : 0 < D1) (h2 : 0 < D2) (hd : D1 = D2) :
    eqv ⟨n, D1, h1⟩ ⟨n, D2, h2⟩ := by
  unfold eqv
  dsimp only
  rw [hd]

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  apply Int.eq_of_mul_eq_mul_right (den_int_ne_zero b)
  rw [int_mul_right_comm a.num c.den b.den, hab,
      int_mul_right_comm b.num a.den c.den, hbc,
      int_mul_right_comm c.num b.den a.den]

theorem reduce_equiv (q : RatQ) : eqv (reduce q) q := by
  unfold reduce
  dsimp only
  split
  · rename_i h
    unfold eqv
    dsimp only
    let g : Int := (Nat.gcd q.num.natAbs q.den.natAbs : Int)
    have hg0 : g ≠ 0 := Int.ne_of_gt h.1
    apply Int.eq_of_mul_eq_mul_right hg0
    calc
      q.num / g * q.den * g
          = (q.num / g * g) * q.den := int_mul_right_comm _ _ _
      _ = q.num * q.den := by rw [h.2.1]
      _ = q.num * (q.den / g * g) := by rw [h.2.2.1]
      _ = q.num * (q.den / g) * g := (Int.mul_assoc _ _ _).symm
  · exact eqv_refl q

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := by
  unfold eqv at h
  unfold le
  rw [h]
  exact Int.le_refl _

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := Int.le_of_lt h

theorem not_le_of_lt {a b : RatQ} (h : lt b a) : ¬ le a b := Int.not_le.mpr h

theorem le_antisymm_eqv {a b : RatQ} (h1 : le a b) (h2 : le b a) : eqv a b :=
  Int.le_antisymm h1 h2

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) b.den_pos

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le at hab
  unfold lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.den_pos
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt h1 h2) (Int.le_of_lt b.den_pos)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt at *
  unfold le at hbc
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le h1 h2) (Int.le_of_lt b.den_pos)

theorem zero_le_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofInt
  simp

theorem zero_lt_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  unfold lt zero ofInt
  simp

theorem eqv_zero_iff (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero ofInt
  simp

theorem abs_nonneg (a : RatQ) : le zero (abs a) := by
  unfold abs
  split
  · rename_i h
    rw [zero_le_iff]; exact h
  · rename_i h
    rw [zero_le_iff]; unfold neg; dsimp only
    exact Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))

theorem le_abs_self (a : RatQ) : le a (abs a) := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    unfold le neg
    dsimp only
    have ha : a.num ≤ 0 := Int.le_of_lt (Int.lt_of_not_ge h)
    have hneg : a.num ≤ -a.num := Int.le_trans ha (Int.neg_nonneg_of_nonpos ha)
    exact Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt a.den_pos)

theorem neg_le_abs_self (a : RatQ) : le (neg a) (abs a) := by
  unfold abs
  split
  · rename_i h
    unfold le neg
    dsimp only
    have hneg : -a.num ≤ a.num := Int.le_trans (Int.neg_nonpos_of_nonneg h) h
    exact Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt a.den_pos)
  · exact le_refl (neg a)

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  unfold eqv add
  dsimp only
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  dsimp only
  rw [Int.mul_assoc a.den b.den c.den]
  congr 1
  simp only [Int.add_mul]
  rw [Int.mul_assoc a.num b.den c.den,
      int_mul_right_comm b.num a.den c.den,
      Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den,
      Int.add_assoc]

theorem add_zero_eqv (a : RatQ) : eqv (add a zero) a := by
  unfold eqv add zero ofInt
  simp

theorem zero_add_eqv (a : RatQ) : eqv (add zero a) a := by
  unfold eqv add zero ofInt
  simp

theorem add_eqv_add {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *
  dsimp only
  simp only [Int.add_mul]
  rw [int_mul_four a1.num b1.den a2.den b2.den,
      int_mul_four a2.num b2.den a1.den b1.den,
      Int.mul_comm b2.den b1.den, ha]
  rw [Int.mul_comm a2.den b2.den, int_mul_four b1.num a1.den b2.den a2.den,
      Int.mul_comm a1.den b1.den, int_mul_four b2.num a2.den b1.den a1.den,
      Int.mul_comm a2.den a1.den, hb]

theorem mul_eqv_mul {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *
  dsimp only
  rw [int_mul_four a1.num b1.num a2.den b2.den,
      int_mul_four a2.num b2.num a1.den b1.den, ha, hb]

theorem neg_eqv_neg {a b : RatQ} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

theorem sub_eqv_sub {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (sub a1 b1) (sub a2 b2) :=
  add_eqv_add ha (neg_eqv_neg hb)

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  dsimp only
  simp only [Int.add_mul]
  have hcd_nn : 0 ≤ c.den * d.den := Int.mul_nonneg (Int.le_of_lt c.den_pos) (Int.le_of_lt d.den_pos)
  have hab_nn : 0 ≤ a.den * b.den := Int.mul_nonneg (Int.le_of_lt a.den_pos) (Int.le_of_lt b.den_pos)
  have p1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab hcd_nn
  have p2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd hab_nn
  rw [int_mul_four a.num c.den b.den d.den,
      int_mul_four b.num d.den a.den c.den, Int.mul_comm d.den c.den,
      Int.mul_comm b.den d.den, int_mul_four c.num a.den d.den b.den,
      Int.mul_comm a.den c.den, int_mul_four d.num b.den c.den a.den,
      Int.mul_comm b.den a.den]
  exact Int.add_le_add p1 p2

theorem add_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  exact le_trans (le_of_eqv (eqv_symm (add_zero_eqv zero))) h

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at *
  unfold mul
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [zero_lt_iff] at *
  unfold mul
  exact Int.mul_pos ha hb

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  unfold eqv mul
  dsimp only
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem mul_assoc_eqv (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eqv mul
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem mul_le_mul_of_nonneg_left {c a b : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  rw [zero_le_iff] at hc
  unfold le mul at *
  dsimp only
  rw [int_mul_four c.num a.num c.den b.den, int_mul_four c.num b.num c.den a.den]
  exact Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (Int.le_of_lt c.den_pos))

theorem mul_le_mul_of_nonneg_right {c a b : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul a c) (mul b c) :=
  le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eqv (mul_comm_eqv c b)))

theorem sub_nonneg_iff (a b : RatQ) : le zero (sub a b) ↔ le b a := by
  unfold le sub add neg zero ofInt
  dsimp only
  simp only [Int.zero_mul, Int.neg_mul, Int.mul_one]
  exact (int_le_iff_zero_le_add_neg (a.num * b.den) (b.num * a.den)).symm

theorem sub_pos_iff (a b : RatQ) : lt zero (sub a b) ↔ lt b a := by
  unfold lt sub add neg zero ofInt
  dsimp only
  simp only [Int.zero_mul, Int.neg_mul, Int.mul_one]
  exact (int_lt_iff_zero_lt_add_neg (a.num * b.den) (b.num * a.den)).symm

theorem sq_nonneg (a : RatQ) : le zero (sq a) := by
  rw [zero_le_iff]
  unfold sq mul
  dsimp only
  exact int_mul_self_nonneg a.num

theorem sq_pos_of_ne_zero {a : RatQ} (ha : ¬ eqv a zero) : lt zero (sq a) := by
  rw [eqv_zero_iff] at ha
  rw [zero_lt_iff]
  unfold sq mul
  dsimp only
  exact int_pos_of_nonneg_of_ne_zero (int_mul_self_nonneg a.num) (Int.mul_ne_zero ha ha)

theorem sq_eq_zero_iff (a : RatQ) : eqv (sq a) zero ↔ eqv a zero := by
  rw [eqv_zero_iff, eqv_zero_iff]
  unfold sq mul
  dsimp only
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => exact h1
    | inr h2 => exact h2
  · intro h
    rw [h]
    rfl

theorem le_of_sq_le_sq {a b : RatQ} (ha : le zero a) (hb : le zero b)
    (hsq : le (sq a) (sq b)) : le a b := by
  rw [zero_le_iff] at ha hb
  unfold le sq mul at *
  dsimp only at *
  let x := a.num * b.den
  let y := b.num * a.den
  have hx : 0 ≤ x := Int.mul_nonneg ha (Int.le_of_lt b.den_pos)
  have hy : 0 ≤ y := Int.mul_nonneg hb (Int.le_of_lt a.den_pos)
  have hxy : x * x ≤ y * y := by
    have ex : x * x = a.num * a.num * (b.den * b.den) := int_mul_four a.num b.den a.num b.den
    have ey : y * y = b.num * b.num * (a.den * a.den) := int_mul_four b.num a.den b.num a.den
    rw [ex, ey]
    exact hsq
  if h : x ≤ y then
    exact h
  else
    have hlt : y < x := Int.lt_of_not_ge h
    have hxpos : 0 < x := Int.lt_of_le_of_lt hy hlt
    have hmul1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hy
    have hmul2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hlt hxpos
    exact False.elim (Int.not_le.mpr (Int.lt_of_le_of_lt hmul1 hmul2) hxy)

theorem two_mul_le_add_sq (a b : RatQ) :
    le (mul two (mul a b)) (add (sq a) (sq b)) := by
  unfold le sq add mul two ofInt
  dsimp only
  simp only [Int.one_mul]
  let x := a.num * b.den
  let y := b.num * a.den
  have hineq : 2 * (x * y) ≤ x * x + y * y := int_two_mul_le_sq_add_sq x y
  have elhs : 2 * (a.num * b.num) * (a.den * a.den * (b.den * b.den)) =
      (2 * (x * y)) * (a.den * b.den) := by
    dsimp only [x, y]
    rw [Int.mul_assoc 2, Int.mul_assoc 2]
    congr 1
    rw [int_mul_four a.den a.den b.den b.den, Int.mul_comm a.den b.den,
        ← Int.mul_assoc (a.num * b.num),
        int_mul_four a.num b.num b.den a.den]
  have erhs : (a.num * a.num * (b.den * b.den) + b.num * b.num * (a.den * a.den)) * (a.den * b.den) =
      (x * x + y * y) * (a.den * b.den) := by
    dsimp only [x, y]
    congr 1
    rw [int_mul_four a.num b.den a.num b.den, int_mul_four b.num a.den b.num a.den]
  rw [elhs, erhs]
  have hpos : 0 ≤ a.den * b.den := Int.mul_nonneg (Int.le_of_lt a.den_pos) (Int.le_of_lt b.den_pos)
  exact Int.mul_le_mul_of_nonneg_right hineq hpos

theorem sumList_nonneg : ∀ (xs : List RatQ),
    (∀ x ∈ xs, le zero x) → le zero (sumList xs)
  | [], _ => le_refl zero
  | x :: xs, h =>
    add_nonneg (h x (List.Mem.head xs))
      (sumList_nonneg xs (fun y hy => h y (List.Mem.tail x hy)))

theorem sumList_eq_zero_of_nonneg : ∀ (xs : List RatQ),
    (∀ x ∈ xs, le zero x) → eqv (sumList xs) zero → ∀ x ∈ xs, eqv x zero
  | [], _, _, _, h => nomatch h
  | x :: xs, hnn, hsum, y, hy => by
    have hx : le zero x := hnn x (List.Mem.head xs)
    have hxs : le zero (sumList xs) := sumList_nonneg xs (fun z hz => hnn z (List.Mem.tail x hz))
    rw [zero_le_iff] at hx hxs
    rw [eqv_zero_iff] at hsum
    unfold sumList add at hsum
    dsimp only at hsum
    have hdx := x.den_pos
    have hdxs := (sumList xs).den_pos
    have ht1 : 0 ≤ x.num * (sumList xs).den := Int.mul_nonneg hx (Int.le_of_lt hdxs)
    have ht2 : 0 ≤ (sumList xs).num * x.den := Int.mul_nonneg hxs (Int.le_of_lt hdx)
    have hz1 : x.num * (sumList xs).den = 0 := int_add_eq_zero_left ht1 ht2 hsum
    have hz2 : (sumList xs).num * x.den = 0 := int_add_eq_zero_right ht1 ht2 hsum
    have hx0 : x.num = 0 := by
      cases Int.mul_eq_zero.mp hz1 with
      | inl h => exact h
      | inr h => exact False.elim (Int.ne_of_gt hdxs h)
    have hxs0 : (sumList xs).num = 0 := by
      cases Int.mul_eq_zero.mp hz2 with
      | inl h => exact h
      | inr h => exact False.elim (Int.ne_of_gt hdx h)
    cases hy with
    | head =>
      rw [eqv_zero_iff]; exact hx0
    | tail _ hmem =>
      exact sumList_eq_zero_of_nonneg xs (fun z hz => hnn z (List.Mem.tail x hz))
        ((eqv_zero_iff _).mpr hxs0) y hmem

theorem sumFin_nonneg : ∀ {n : Nat} (f : Fin n → RatQ),
    (∀ i, le zero (f i)) → le zero (sumFin f)
  | 0, _, _ => le_refl zero
  | _ + 1, f, h =>
    add_nonneg (h 0) (sumFin_nonneg (fun i => f i.succ) (fun i => h i.succ))

theorem sumFin_le_sumFin : ∀ {n : Nat} (f g : Fin n → RatQ),
    (∀ i, le (f i) (g i)) → le (sumFin f) (sumFin g)
  | 0, _, _, _ => le_refl zero
  | _ + 1, f, g, h =>
    add_le_add (h 0) (sumFin_le_sumFin (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem sumFin_eq_zero_of_nonneg : ∀ {n : Nat} (f : Fin n → RatQ),
    (∀ i, le zero (f i)) → eqv (sumFin f) zero → ∀ i, eqv (f i) zero
  | 0, _, _, _, i => nomatch i
  | _ + 1, f, hnn, hsum, i => by
    have h0 : le zero (f 0) := hnn 0
    have htail : le zero (sumFin (fun j => f j.succ)) :=
      sumFin_nonneg (fun j => f j.succ) (fun j => hnn j.succ)
    rw [zero_le_iff] at h0 htail
    rw [eqv_zero_iff] at hsum
    unfold sumFin add at hsum
    dsimp only at hsum
    have hd0 := (f 0).den_pos
    have hdt := (sumFin (fun j => f j.succ)).den_pos
    have ht1 : 0 ≤ (f 0).num * (sumFin (fun j => f j.succ)).den :=
      Int.mul_nonneg h0 (Int.le_of_lt hdt)
    have ht2 : 0 ≤ (sumFin (fun j => f j.succ)).num * (f 0).den :=
      Int.mul_nonneg htail (Int.le_of_lt hd0)
    have hz1 : (f 0).num * (sumFin (fun j => f j.succ)).den = 0 := int_add_eq_zero_left ht1 ht2 hsum
    have hz2 : (sumFin (fun j => f j.succ)).num * (f 0).den = 0 := int_add_eq_zero_right ht1 ht2 hsum
    have hf0 : (f 0).num = 0 := by
      cases Int.mul_eq_zero.mp hz1 with
      | inl h => exact h
      | inr h => exact False.elim (Int.ne_of_gt hdt h)
    have hft : (sumFin (fun j => f j.succ)).num = 0 := by
      cases Int.mul_eq_zero.mp hz2 with
      | inl h => exact h
      | inr h => exact False.elim (Int.ne_of_gt hd0 h)
    refine Fin.cases ?_ ?_ i
    · rw [eqv_zero_iff]; exact hf0
    · intro j
      exact sumFin_eq_zero_of_nonneg (fun k => f k.succ) (fun k => hnn k.succ)
        ((eqv_zero_iff _).mpr hft) j

theorem sumFin_pos_of_nonneg_of_exists_pos : ∀ {n : Nat} (f : Fin n → RatQ),
    (∀ i, le zero (f i)) → (∃ k, lt zero (f k)) → lt zero (sumFin f)
  | 0, _, _, ⟨k, _⟩ => nomatch k
  | _ + 1, f, hnn, ⟨k, hk⟩ => by
    have h0 : le zero (f 0) := hnn 0
    have htail : le zero (sumFin (fun j => f j.succ)) :=
      sumFin_nonneg (fun j => f j.succ) (fun j => hnn j.succ)
    refine Fin.cases ?_ ?_ k hk
    · intro hk0
      rw [zero_lt_iff] at hk0 ⊢
      rw [zero_le_iff] at htail
      unfold sumFin add
      dsimp only
      have p1 : 0 < (f 0).num * (sumFin (fun j => f j.succ)).den :=
        Int.mul_pos hk0 (sumFin (fun j => f j.succ)).den_pos
      have p2 : 0 ≤ (sumFin (fun j => f j.succ)).num * (f 0).den :=
        Int.mul_nonneg htail (Int.le_of_lt (f 0).den_pos)
      exact Int.add_pos_of_pos_of_nonneg p1 p2
    · intro j hkj
      have htail_pos : lt zero (sumFin (fun m => f m.succ)) :=
        sumFin_pos_of_nonneg_of_exists_pos (fun m => f m.succ) (fun m => hnn m.succ) ⟨j, hkj⟩
      rw [zero_lt_iff] at htail_pos ⊢
      rw [zero_le_iff] at h0
      unfold sumFin add
      dsimp only
      have p1 : 0 ≤ (f 0).num * (sumFin (fun m => f m.succ)).den :=
        Int.mul_nonneg h0 (Int.le_of_lt (sumFin (fun m => f m.succ)).den_pos)
      have p2 : 0 < (sumFin (fun m => f m.succ)).num * (f 0).den :=
        Int.mul_pos htail_pos (f 0).den_pos
      exact Int.add_pos_of_nonneg_of_pos p1 p2

theorem sumFin_congr : ∀ {n : Nat} (f g : Fin n → RatQ),
    (∀ i, eqv (f i) (g i)) → eqv (sumFin f) (sumFin g)
  | 0, _, _, _ => eqv_refl zero
  | _ + 1, f, g, h =>
    add_eqv_add (h 0) (sumFin_congr (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → RatQ),
    eqv (sumFin (fun i => add (f i) (g i))) (add (sumFin f) (sumFin g))
  | 0, _, _ => eqv_symm (add_zero_eqv zero)
  | _ + 1, f, g => by
    have ih := sumFin_add (fun i => f i.succ) (fun i => g i.succ)
    unfold sumFin
    have h1 := add_eqv_add (eqv_refl (add (f 0) (g 0))) ih
    have hrearr : ∀ a b c d : RatQ,
        eqv (add (add a b) (add c d)) (add (add a c) (add b d)) := by
      intro a b c d
      have s1 := add_assoc_eqv a b (add c d)
      have s2 := add_eqv_add (eqv_refl a) (eqv_symm (add_assoc_eqv b c d))
      have s3 := add_eqv_add (eqv_refl a) (add_eqv_add (add_comm_eqv b c) (eqv_refl d))
      have s4 := add_eqv_add (eqv_refl a) (add_assoc_eqv c b d)
      have s5 := eqv_symm (add_assoc_eqv a c (add b d))
      exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (eqv_trans s4 s5)))
    exact eqv_trans h1 (hrearr (f 0) (g 0) _ _)

theorem mul_add_eqv (c a b : RatQ) : eqv (mul c (add a b)) (add (mul c a) (mul c b)) := by
  unfold eqv mul add
  dsimp only
  simp only [Int.mul_add, Int.add_mul]
  have h1 : c.num * (a.num * b.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * a.num * (c.den * b.den) * (c.den * (a.den * b.den)) := by
    rw [← Int.mul_assoc c.num a.num b.den,
        Int.mul_assoc (c.num * a.num) b.den,
        Int.mul_assoc (c.num * a.num) (c.den * b.den)]
    congr 1
    rw [Int.mul_comm (c.den * a.den) (c.den * b.den),
        ← Int.mul_assoc b.den (c.den * b.den),
        Int.mul_comm b.den (c.den * b.den),
        Int.mul_assoc (c.den * b.den) b.den,
        Int.mul_comm b.den (c.den * a.den),
        Int.mul_assoc c.den a.den b.den]
  have h2 : c.num * (b.num * a.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * b.num * (c.den * a.den) * (c.den * (a.den * b.den)) := by
    rw [← Int.mul_assoc c.num b.num a.den,
        Int.mul_assoc (c.num * b.num) a.den,
        Int.mul_assoc (c.num * b.num) (c.den * a.den)]
    congr 1
    rw [← Int.mul_assoc a.den (c.den * a.den),
        Int.mul_comm a.den (c.den * a.den),
        Int.mul_assoc (c.den * a.den) a.den,
        Int.mul_left_comm a.den c.den b.den]
  rw [h1, h2]

theorem mul_zero_eqv (a : RatQ) : eqv (mul a zero) zero := by
  unfold eqv mul zero ofInt
  simp

theorem zero_mul_eqv (a : RatQ) : eqv (mul zero a) zero := by
  unfold eqv mul zero ofInt
  simp

theorem mul_one_eqv (a : RatQ) : eqv (mul a one) a := by
  unfold eqv mul one ofInt
  simp

theorem one_mul_eqv (a : RatQ) : eqv (mul one a) a := by
  unfold eqv mul one ofInt
  simp

theorem sumFin_mul_left : ∀ {n : Nat} (c : RatQ) (f : Fin n → RatQ),
    eqv (mul c (sumFin f)) (sumFin (fun i => mul c (f i)))
  | 0, c, _ => mul_zero_eqv c
  | _ + 1, c, f => by
    unfold sumFin
    have h1 := mul_add_eqv c (f 0) (sumFin (fun i => f i.succ))
    have ih := sumFin_mul_left c (fun i => f i.succ)
    exact eqv_trans h1 (add_eqv_add (eqv_refl _) ih)

theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → RatQ) (c : RatQ),
    eqv (mul (sumFin f) c) (sumFin (fun i => mul (f i) c))
  | _, f, c => by
    have h1 := mul_comm_eqv (sumFin f) c
    have h2 := sumFin_mul_left c f
    have h3 := sumFin_congr (fun i => mul c (f i)) (fun i => mul (f i) c)
      (fun i => mul_comm_eqv c (f i))
    exact eqv_trans h1 (eqv_trans h2 h3)

theorem sumFin_zero_eqv : ∀ {n : Nat}, eqv (sumFin (n := n) (fun _ => zero)) zero
  | 0 => eqv_refl zero
  | _ + 1 => eqv_trans (zero_add_eqv _) sumFin_zero_eqv

theorem sumFin_swap : ∀ {m n : Nat} (f : Fin m → Fin n → RatQ),
    eqv (sumFin fun i => sumFin fun j => f i j) (sumFin fun j => sumFin fun i => f i j)
  | 0, _, _ => eqv_symm sumFin_zero_eqv
  | m + 1, n, f => by
    have ih := sumFin_swap (m := m) (n := n) (fun i j => f i.succ j)
    have h1 : eqv (add (sumFin fun j => f 0 j) (sumFin fun i => sumFin fun j => f i.succ j))
        (add (sumFin fun j => f 0 j) (sumFin fun j => sumFin fun i => f i.succ j)) :=
      add_eqv_add (eqv_refl _) ih
    have h2 := eqv_symm (sumFin_add (fun j => f 0 j) (fun j => sumFin fun i => f i.succ j))
    exact eqv_trans h1 h2

/-! ### Realified Hermitian Quadratic-Form Equivalence (arXiv:2609.09033 Lem. 1) -/

/-- Entrywise contribution of a complex Hermitian term `Re((x_i - i y_i)(K_re + i K_im)(x_j + i y_j))`. -/
def hermTermRe (kre kim xi yi xj yj : RatQ) : RatQ :=
  add (add (mul (mul xi kre) xj) (mul (mul yi kre) yj))
      (add (mul (mul yi kim) xj) (neg (mul (mul xi kim) yj)))

/-- Entrywise contribution of the 2n×2n realified symmetric block `[[K_re, -K_im], [K_im, K_re]]`. -/
def realifiedBlockTerm (kre kim xi yi xj yj : RatQ) : RatQ :=
  add (add (mul (mul xi kre) xj) (mul (mul xi (neg kim)) yj))
      (add (mul (mul yi kim) xj) (mul (mul yi kre) yj))

theorem mul_neg_eqv (a b : RatQ) : eqv (mul a (neg b)) (neg (mul a b)) := by
  unfold eqv mul neg
  dsimp only
  rw [Int.mul_neg]

theorem neg_mul_eqv (a b : RatQ) : eqv (mul (neg a) b) (neg (mul a b)) := by
  unfold eqv mul neg
  dsimp only
  rw [Int.neg_mul]

/-- Pointwise Hermitian realification identity (`2609.09033` Lem. 1). -/
theorem realify_term_eq (kre kim xi yi xj yj : RatQ) :
    eqv (hermTermRe kre kim xi yi xj yj) (realifiedBlockTerm kre kim xi yi xj yj) := by
  unfold hermTermRe realifiedBlockTerm
  have hneg : eqv (mul (mul xi (neg kim)) yj) (neg (mul (mul xi kim) yj)) := by
    have s1 := mul_eqv_mul (mul_neg_eqv xi kim) (eqv_refl yj)
    exact eqv_trans s1 (neg_mul_eqv (mul xi kim) yj)
  have hswap : ∀ a b c d : RatQ,
      eqv (add (add a b) (add c d)) (add (add a d) (add c b)) := by
    intro a b c d
    have s1 := add_assoc_eqv a b (add c d)
    have s2 := add_eqv_add (eqv_refl a) (eqv_symm (add_assoc_eqv b c d))
    have s3 := add_eqv_add (eqv_refl a) (add_eqv_add (add_comm_eqv b c) (eqv_refl d))
    have s4 := add_eqv_add (eqv_refl a) (add_assoc_eqv c b d)
    have s5 := add_eqv_add (eqv_refl a) (add_eqv_add (eqv_refl c) (add_comm_eqv b d))
    have s6 := add_eqv_add (eqv_refl a) (eqv_symm (add_assoc_eqv c d b))
    have s7 := add_eqv_add (eqv_refl a) (add_eqv_add (add_comm_eqv c d) (eqv_refl b))
    have s8 := add_eqv_add (eqv_refl a) (add_assoc_eqv d c b)
    have s9 := eqv_symm (add_assoc_eqv a d (add c b))
    exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (eqv_trans s4
      (eqv_trans s5 (eqv_trans s6 (eqv_trans s7 (eqv_trans s8 s9)))))))
  exact eqv_trans (hswap _ _ _ _)
    (add_eqv_add (add_eqv_add (eqv_refl _) (eqv_symm hneg)) (eqv_refl _))

/-- Full `n`-dimensional Hermitian quadratic form equals the `2n`-dimensional realified quadratic form. -/
theorem realify_quadform_eq {n : Nat}
    (Kre Kim : Fin n → Fin n → RatQ) (x y : Fin n → RatQ) :
    eqv
      (sumFin fun i => sumFin fun j => hermTermRe (Kre i j) (Kim i j) (x i) (y i) (x j) (y j))
      (sumFin fun i => sumFin fun j => realifiedBlockTerm (Kre i j) (Kim i j) (x i) (y i) (x j) (y j)) :=
  sumFin_congr _ _ fun i =>
    sumFin_congr _ _ fun j => realify_term_eq (Kre i j) (Kim i j) (x i) (y i) (x j) (y j)

/-! ### Exact `LDL^T` PSD and Strict-PD Soundness -/

/-- Exact `LDL^T` factorization predicate: `M_{ij} = ∑_k L_{ik} d_k L_{jk}`. -/
def IsLDLT {n : Nat} (M L : Fin n → Fin n → RatQ) (d : Fin n → RatQ) : Prop :=
  ∀ i j : Fin n, eqv (M i j) (sumFin fun k => mul (mul (L i k) (d k)) (L j k))

/-- Transformed coordinate `(L^T v)_k = ∑_i L_{ik} v_i`. -/
def ltMulVec {n : Nat} (L : Fin n → Fin n → RatQ) (v : Fin n → RatQ) (k : Fin n) : RatQ :=
  sumFin fun i => mul (L i k) (v i)

private theorem ldlt_term_rearrange (vi lik dk ljk vj : Int) :
    vi * (lik * dk * ljk) * vj = dk * (lik * vi * (ljk * vj)) := by
  rw [← Int.mul_assoc vi (lik * dk) ljk, Int.mul_assoc (vi * (lik * dk)) ljk vj]
  rw [Int.mul_comm (vi * (lik * dk)) (ljk * vj)]
  rw [Int.mul_comm dk (lik * vi * (ljk * vj))]
  rw [Int.mul_assoc (lik * vi) (ljk * vj) dk]
  rw [Int.mul_comm (lik * vi) (ljk * vj * dk)]
  rw [Int.mul_assoc (ljk * vj) dk (lik * vi)]
  congr 1
  rw [Int.mul_comm vi (lik * dk), Int.mul_assoc lik dk vi,
      Int.mul_comm lik (dk * vi), Int.mul_assoc dk vi lik, Int.mul_comm vi lik]

/-- Exact quadratic-form identity `v^T M v = ∑_k d_k * ((L^T v)_k)^2`. -/
theorem ldlt_quadform_eq {n : Nat} (M L : Fin n → Fin n → RatQ)
    (d v : Fin n → RatQ) (hfact : IsLDLT M L d) :
    eqv (quadFin M v) (sumFin fun k => mul (d k) (sq (ltMulVec L v k))) := by
  unfold quadFin bilinFin
  have step1 : eqv
      (sumFin fun i => sumFin fun j => mul (mul (v i) (M i j)) (v j))
      (sumFin fun i => sumFin fun j =>
        sumFin fun k => mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j)) := by
    refine sumFin_congr _ _ fun i => sumFin_congr _ _ fun j => ?_
    have h1 := mul_eqv_mul (mul_eqv_mul (eqv_refl (v i)) (hfact i j)) (eqv_refl (v j))
    have h2 := mul_eqv_mul (sumFin_mul_left (v i) (fun k => mul (mul (L i k) (d k)) (L j k))) (eqv_refl (v j))
    have h3 := sumFin_mul_right (fun k => mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j)
    exact eqv_trans h1 (eqv_trans h2 h3)
  have step2 : eqv
      (sumFin fun i => sumFin fun j =>
        sumFin fun k => mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j))
      (sumFin fun k => sumFin fun i => sumFin fun j =>
        mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j)) := by
    have s1 := sumFin_congr _ _ fun i => sumFin_swap (fun j k =>
      mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j))
    have s2 := sumFin_swap (fun i k => sumFin fun j =>
      mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j))
    exact eqv_trans s1 s2
  have step3 : eqv
      (sumFin fun k => sumFin fun i => sumFin fun j =>
        mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j))
      (sumFin fun k => mul (d k) (sq (ltMulVec L v k))) := by
    refine sumFin_congr _ _ fun k => ?_
    have hterm : ∀ i j,
        eqv (mul (mul (v i) (mul (mul (L i k) (d k)) (L j k))) (v j))
            (mul (d k) (mul (mul (L i k) (v i)) (mul (L j k) (v j)))) := by
      intro i j
      unfold eqv mul
      dsimp only
      rw [ldlt_term_rearrange (v i).num (L i k).num (d k).num (L j k).num (v j).num,
          ldlt_term_rearrange (v i).den (L i k).den (d k).den (L j k).den (v j).den]
    have r1 := sumFin_congr _ _ fun i => sumFin_congr _ _ fun j => hterm i j
    have r2 := sumFin_congr _ _ fun i => eqv_symm (sumFin_mul_left (d k)
      (fun j => mul (mul (L i k) (v i)) (mul (L j k) (v j))))
    have r3 := eqv_symm (sumFin_mul_left (d k)
      (fun i => sumFin fun j => mul (mul (L i k) (v i)) (mul (L j k) (v j))))
    have r4 : eqv
        (sumFin fun i => sumFin fun j => mul (mul (L i k) (v i)) (mul (L j k) (v j)))
        (sq (ltMulVec L v k)) := by
      unfold sq ltMulVec
      have q1 := sumFin_congr _ _ fun i => eqv_symm (sumFin_mul_left (mul (L i k) (v i))
        (fun j => mul (L j k) (v j)))
      have q2 := eqv_symm (sumFin_mul_right (fun i => mul (L i k) (v i))
        (sumFin fun j => mul (L j k) (v j)))
      exact eqv_trans q1 q2
    exact eqv_trans r1 (eqv_trans r2 (eqv_trans r3 (mul_eqv_mul (eqv_refl (d k)) r4)))
  exact eqv_trans step1 (eqv_trans step2 step3)

/-- Exact `LDL^T` PSD soundness: nonnegative pivots certify `v^T M v ≥ 0` for all `v`. -/
theorem ldlt_psd {n : Nat} (M L : Fin n → Fin n → RatQ) (d : Fin n → RatQ)
    (hfact : IsLDLT M L d) (hd : ∀ k, le zero (d k)) (v : Fin n → RatQ) :
    le zero (quadFin M v) := by
  have heq := ldlt_quadform_eq M L d v hfact
  have hnn : le zero (sumFin fun k => mul (d k) (sq (ltMulVec L v k))) :=
    sumFin_nonneg _ fun k => mul_nonneg (hd k) (sq_nonneg _)
  exact le_trans hnn (le_of_eqv (eqv_symm heq))

/-- Exact `LDL^T` strict-PD soundness: positive pivots and non-vanishing `(L^T v)_k` certify `v^T M v > 0`. -/
theorem ldlt_strict_pd {n : Nat} (M L : Fin n → Fin n → RatQ) (d : Fin n → RatQ)
    (hfact : IsLDLT M L d) (hd : ∀ k, lt zero (d k))
    (v : Fin n → RatQ) (hne : ∃ k, ¬ eqv (ltMulVec L v k) zero) :
    lt zero (quadFin M v) := by
  have heq := ldlt_quadform_eq M L d v hfact
  rcases hne with ⟨k, hk⟩
  have hpos : lt zero (sumFin fun i => mul (d i) (sq (ltMulVec L v i))) :=
    sumFin_pos_of_nonneg_of_exists_pos
      (fun i => mul (d i) (sq (ltMulVec L v i)))
      (fun i => mul_nonneg (le_of_lt (hd i)) (sq_nonneg _))
      ⟨k, mul_pos (hd k) (sq_pos_of_ne_zero hk)⟩
  exact lt_of_lt_of_le hpos (le_of_eqv (eqv_symm heq))

end RatQ
end EntangleCert
