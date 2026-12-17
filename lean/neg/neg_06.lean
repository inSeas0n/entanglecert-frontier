import EntangleCert

-- Negative control neg_06 (EN3b / BUG3b):
-- Pure Bell state F = 1 MUST FAIL 2-extendibility monogamy ceiling F <= 3/4.
open EntangleCert RatQ ExtendCost

theorem neg_06_false_bell_state_2ext_monogamy :
    le one (mkQ 3 4) := by
  decide
