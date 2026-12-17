import EntangleCert

-- Negative control neg_01 (EN1a / BUG1a):
-- Universal m = 2 MUST FAIL on Remark 1's (AD)_01 = 12/25 (L_01 = -4/25 < 0).
open EntangleCert RatQ ToroidalPPT2

theorem neg_01_false_universal_m2_passes :
    le zero (toroidalResidual (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (ofInt 2)) := by
  decide
