import EntangleCert

-- Negative control neg_07 (EN4a / BUG4a):
-- Popescu-Rohrlich box E = (1, 1, 1, -1) (B = 4) MUST FAIL Tsirelson bound B^2 <= 8.
open EntangleCert RatQ SyncNPA

theorem neg_07_false_pr_box_tsirelson :
    le (sq (chshVal one one one (neg one))) (ofInt 8) := by
  decide
