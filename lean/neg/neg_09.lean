import EntangleCert

-- Negative control neg_09 (EN5a / BUG5a):
-- Unnormalized 2x witness w = (2, 0) on c = (-1/2, 1/2) gives lhs = 2 > 1 and MUST FAIL <= 1.
open EntangleCert RatQ

theorem neg_09_false_unnormalized_witness_lb :
    le (mul (ofInt (-2)) (add (mul (mkQ (-1) 2) two) (mul half zero))) one := by
  decide
