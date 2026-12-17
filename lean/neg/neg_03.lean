import EntangleCert

-- Negative control neg_03 (EN2a / BUG2a):
-- Separable positive-beta d=8 Werner state (47I + 6SWAP)/3056 MUST FAIL NPT verification.
open EntangleCert RatQ NPTBoundEnt

theorem neg_03_false_separable_werner_npt :
    verifyWernerNPT 8 (mkQ 47 3056) (mkQ 6 3056) = true := by
  decide
