import EntangleCert

-- Negative control neg_05 (EN3a / BUG3a):
-- Increasing PPT cost chain trace Tr_next = 10/9 > Tr_cur = 1 MUST FAIL verification.
open EntangleCert RatQ ExtendCost

theorem neg_05_false_nonmonotone_ppt_cost :
    verifyExtendCost { trCur := one, trNext := mkQ 10 9, bellFidelity := half } = true := by
  decide
