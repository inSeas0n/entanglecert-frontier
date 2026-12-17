"""EntangleCert v1.0.0 — Proof-Carrying Quantum Entanglement & Open-Quantum Physicality."""

from entanglecert.ir import CertReceipt, SchemaValidationError
from entanglecert.rat_ldlt import LDLTVerdict, ldlt_verify_psd_q, verify_hermitian_psd_q
from entanglecert.shim import (
    certify_choi_or_density,
    certify_kossakowski,
    guard_clarabel_solution,
)

__version__ = "1.0.0"

__all__ = [
    "CertReceipt",
    "LDLTVerdict",
    "SchemaValidationError",
    "__version__",
    "certify_choi_or_density",
    "certify_kossakowski",
    "guard_clarabel_solution",
    "ldlt_verify_psd_q",
    "verify_hermitian_psd_q",
]
