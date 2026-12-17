import EntangleCert

-- Negative control neg_02 (EN1b / BUG1b):
-- Over-coherent B_01 = 3/5 at A_00 = A_11 = 2/5 MUST FAIL DOC Choi/PPT PSD.
open EntangleCert RatQ ToroidalPPT2

theorem neg_02_false_overcoherent_choi_psd :
    le zero (docChoiQuad2x2 (mkQ 2 5) (mkQ 2 5) (mkQ 3 5) one (neg one)) := by
  decide
