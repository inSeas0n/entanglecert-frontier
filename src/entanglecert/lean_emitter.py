"""Standalone Pure-Init Lean 4.37.0 per-certificate proof witness emitter."""

from __future__ import annotations

from fractions import Fraction

from entanglecert.ir import (
    GKSLKossakowskiCert,
    SyncNPACert,
    ToroidalPPT2Cert,
    WernerNPTCert,
)


def _ratq_expr(q: Fraction) -> str:
    if q.denominator == 1:
        return f"(ofInt ({q.numerator}))"
    return f"(mkQ ({q.numerator}) {q.denominator})"


def emit_toroidal_lean_cert(cert: ToroidalPPT2Cert, theorem_name: str = "emitted_en1_cert") -> str:
    return (
        "import EntangleCert\n\n"
        "open EntangleCert RatQ ToroidalPPT2\n\n"
        f"theorem {theorem_name} :\n"
        "    verifyToroidalPPT2\n"
        f"      {_ratq_expr(cert.ad_ij)} {_ratq_expr(cert.a_ii)} {_ratq_expr(cert.a_jj)}\n"
        f"      {_ratq_expr(cert.d_ii)} {_ratq_expr(cert.d_jj)} {_ratq_expr(cert.p_i)} {_ratq_expr(cert.p_j)}\n"
        f"      {_ratq_expr(cert.b_ij)} {_ratq_expr(cert.kappa)} = true := by\n"
        "  decide\n"
    )


def emit_werner_lean_cert(cert: WernerNPTCert, theorem_name: str = "emitted_en2a_cert") -> str:
    return (
        "import EntangleCert\n\n"
        "open EntangleCert RatQ NPTBoundEnt\n\n"
        f"theorem {theorem_name} :\n"
        f"    verifyWernerNPT {cert.d} {_ratq_expr(cert.alpha)} {_ratq_expr(cert.beta)} = true := by\n"
        "  decide\n"
    )


def emit_sync_npa_lean_cert(cert: SyncNPACert, theorem_name: str = "emitted_en4_cert") -> str:
    return (
        "import EntangleCert\n\n"
        "open EntangleCert RatQ SyncNPA\n\n"
        f"theorem {theorem_name} :\n"
        "    verifySyncNPA {\n"
        f"      e00 := {_ratq_expr(cert.e00)}, e01 := {_ratq_expr(cert.e01)},\n"
        f"      e10 := {_ratq_expr(cert.e10)}, e11 := {_ratq_expr(cert.e11)},\n"
        f"      omega := {_ratq_expr(cert.omega)}, theta := {_ratq_expr(cert.theta)}\n"
        "    } = true := by\n"
        "  decide\n"
    )


def emit_gksl_lean_cert(cert: GKSLKossakowskiCert, theorem_name: str = "emitted_en5b_cert") -> str:
    return (
        "import EntangleCert\n\n"
        "open EntangleCert RatQ NonMarkovGKSL\n\n"
        f"theorem {theorem_name} :\n"
        "    verifyNonMarkovGKSL {\n"
        f"      g1 := {_ratq_expr(cert.g1)}, gp := {_ratq_expr(cert.gp)}, gphi := {_ratq_expr(cert.gphi)},\n"
        f"      lamMin := {_ratq_expr(cert.lam_min)}, lamMax := {_ratq_expr(cert.lam_max)}\n"
        "    } = true := by\n"
        "  decide\n"
    )
