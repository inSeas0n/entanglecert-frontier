import EntangleCert

-- Negative control neg_08 (EN4b / BUG4b):
-- Wrong high-threshold mixing branch at omega = 1, theta = 1/4 gives 2 > 1 and MUST FAIL <= 1.
open EntangleCert RatQ SyncNPA

theorem neg_08_false_wrong_threshold_branch :
    le (thresholdMixHigh one (mkQ 1 4)) one := by
  decide
