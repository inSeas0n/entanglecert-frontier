import EntangleCert

-- Negative control neg_10 (EN5b / BUG5b):
-- Non-physical qubit GKSL regression gamma_+ = -1/100 gives -1/50 < 0 and MUST FAIL PSD.
open EntangleCert RatQ NonMarkovGKSL

theorem neg_10_false_negative_gp_psd :
    le zero (qubitKossakowskiQuad (mkQ 1 5) (mkQ (-1) 100) (mkQ 2 5) one zero zero one zero zero) := by
  decide
