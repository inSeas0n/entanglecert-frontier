import EntangleCert

-- Negative control neg_04 (EN2b / BUG2b):
-- NPT isotropic 2-qubit state (p=(3/8,1/8,1/8,3/8), c=1/4, F=5/8) MUST FAIL F <= 1/2.
open EntangleCert RatQ NPTBoundEnt

theorem neg_04_false_isotropic_bell_le_half :
    le (twoQubitBellFidelity (mkQ 3 8) (mkQ 3 8) (mkQ 1 4)) half := by
  decide
