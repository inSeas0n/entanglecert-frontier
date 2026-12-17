"""Unified compositional 5-pillar verifier, golden-vector 3-way parity auditor,
and fail-closed artifact digest validator.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from entanglecert.extend_cost import verify_extend_cost_scalar
from entanglecert.ir import (
    CertReceipt,
    SchemaValidationError,
    check_safe_int_cliff,
    validate_schema_dict,
)
from entanglecert.nonmarkov_gksl import verify_nonmarkov_witness_2mode, verify_qubit_kossakowski
from entanglecert.npt_bound_ent import verify_two_qubit_ppt, verify_werner_npt
from entanglecert.oracle import evaluate_golden_vector_operationally
from entanglecert.sync_npa import verify_sync_npa
from entanglecert.toroidal_ppt2 import verify_toroidal_ppt2_pair


def verify_pipeline_dict(payload: dict[str, Any]) -> CertReceipt:
    """Fail-closed compositional 5-pillar pipeline verifier matching `verifyEntanglePipeline`."""
    try:
        validate_schema_dict(
            payload,
            required_keys=(
                "ad_ij",
                "a_ii",
                "a_jj",
                "d_ii",
                "d_jj",
                "p_i",
                "p_j",
                "b_ij",
                "kappa",
                "werner_d",
                "werner_alpha",
                "werner_beta",
                "q2_p0",
                "q2_p1",
                "q2_p2",
                "q2_p3",
                "q2_c",
                "tr_cur",
                "tr_next",
                "bell_fidelity",
                "e00",
                "e01",
                "e10",
                "e11",
                "omega",
                "theta",
                "g1",
                "gp",
                "gphi",
                "lam_min",
                "lam_max",
            ),
            context="EntanglePipeline",
        )
        check_safe_int_cliff(int(payload["werner_d"]), field_name="werner_d")
        r1 = verify_toroidal_ppt2_pair(
            payload["ad_ij"],
            payload["a_ii"],
            payload["a_jj"],
            payload["d_ii"],
            payload["d_jj"],
            payload["p_i"],
            payload["p_j"],
            payload["b_ij"],
            payload["kappa"],
        )
        r2a = verify_werner_npt(
            int(payload["werner_d"]), payload["werner_alpha"], payload["werner_beta"]
        )
        r2b = verify_two_qubit_ppt(
            payload["q2_p0"], payload["q2_p1"], payload["q2_p2"], payload["q2_p3"], payload["q2_c"]
        )
        r3 = verify_extend_cost_scalar(
            payload["tr_cur"], payload["tr_next"], payload["bell_fidelity"]
        )
        r4 = verify_sync_npa(
            payload["e00"],
            payload["e01"],
            payload["e10"],
            payload["e11"],
            payload["omega"],
            payload["theta"],
        )
        r5 = verify_qubit_kossakowski(
            payload["g1"], payload["gp"], payload["gphi"], payload["lam_min"], payload["lam_max"]
        )
    except (SchemaValidationError, ValueError, TypeError) as exc:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="PIPELINE",
            valid=False,
            reason=f"sha256_or_strict_schema_breach: {exc}",
            inputs={},
            outputs={},
        ).with_digest()

    subs = {"EN1": r1, "EN2a": r2a, "EN2b": r2b, "EN3": r3, "EN4": r4, "EN5b": r5}
    failed = {k: v.reason for k, v in subs.items() if not v.valid}
    ok = len(failed) == 0
    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="PIPELINE",
        valid=ok,
        reason="ok" if ok else f"pipeline_failed: {failed}",
        inputs={"pillars": "EN1,EN2a,EN2b,EN3,EN4,EN5b"},
        outputs={"pipeline_valid": "true" if ok else "false"},
        witness={k: v.valid for k, v in subs.items()},
    ).with_digest()


def evaluate_golden_vector_python(vec: dict[str, Any]) -> tuple[bool, dict[str, str]]:
    """Evaluate a single `golden_vectors.json` record through the exact-Q pillar certifiers."""
    pillar = str(vec["pillar"])
    inp = vec["inputs"]
    if pillar in {"EN1a", "EN1b"}:
        r = verify_toroidal_ppt2_pair(
            inp["ad_ij"],
            inp["a_ii"],
            inp["a_jj"],
            inp["d_ii"],
            inp["d_jj"],
            inp["p_i"],
            inp["p_j"],
            inp["b_ij"],
            inp["kappa"],
        )
        return r.valid, dict(r.outputs)
    if pillar == "EN2a":
        r = verify_werner_npt(int(inp["d"]), inp["alpha"], inp["beta"])
        return r.valid, dict(r.outputs)
    if pillar == "EN2b":
        r = verify_two_qubit_ppt(inp["p0"], inp["p1"], inp["p2"], inp["p3"], inp["c"])
        return r.valid, dict(r.outputs)
    if pillar in {"EN3a", "EN3b"}:
        r = verify_extend_cost_scalar(inp["tr_cur"], inp["tr_next"], inp["bell_fidelity"])
        return r.valid, dict(r.outputs)
    if pillar in {"EN4a", "EN4b"}:
        r = verify_sync_npa(
            inp["e00"], inp["e01"], inp["e10"], inp["e11"], inp["omega"], inp["theta"]
        )
        return r.valid, dict(r.outputs)
    if pillar == "EN5a":
        r = verify_nonmarkov_witness_2mode(
            inp["c0"], inp["c1"], inp["w0"], inp["w1"], inp["lam_min"], inp["lam_max"]
        )
        return r.valid, dict(r.outputs)
    if pillar == "EN5b":
        r = verify_qubit_kossakowski(
            inp["g1"],
            inp["gp"],
            inp["gphi"],
            inp["lam_min"],
            inp["lam_max"],
            inp["x1"],
            inp["y1"],
            inp["x2"],
            inp["y2"],
            inp["x3"],
            inp["y3"],
        )
        return r.valid, dict(r.outputs)
    if pillar == "PIPELINE":
        canonical = {
            "ad_ij": inp["en1_ad_ij"],
            "a_ii": "2/5",
            "a_jj": "2/5",
            "d_ii": "2/5",
            "d_jj": "2/5",
            "p_i": "2/5",
            "p_j": "2/5",
            "b_ij": "2/5",
            "kappa": inp["en1_kappa"],
            "werner_d": int(inp["en2_d"]),
            "werner_alpha": inp["en2_alpha"],
            "werner_beta": inp["en2_beta"],
            "q2_p0": "1/4",
            "q2_p1": "1/4",
            "q2_p2": "1/4",
            "q2_p3": "1/4",
            "q2_c": "1/4",
            "tr_cur": "1",
            "tr_next": "1",
            "bell_fidelity": inp["en3_bell_fidelity"],
            "e00": inp["en4_e00"],
            "e01": inp["en4_e00"],
            "e10": inp["en4_e00"],
            "e11": f"-{inp['en4_e00']}",
            "omega": inp["en4_omega"],
            "theta": inp["en4_theta"],
            "g1": inp["en5_g1"],
            "gp": inp["en5_gp"],
            "gphi": inp["en5_gphi"],
            "lam_min": "0",
            "lam_max": "1",
        }
        r = verify_pipeline_dict(canonical)
        return r.valid, dict(r.outputs)
    raise SchemaValidationError(f"unknown golden vector pillar {pillar!r}")


def verify_golden_vectors_file(
    json_path: Path,
    sha_path: Path | None = None,
) -> dict[str, Any]:
    """Verify `artifacts/golden_vectors.json` SHA-256 digest and 3-way bit-exact parity
    (Lean `EmitGoldenVectors.lean` <-> Python exact-Q certifiers <-> Live Operational Oracle).
    """
    raw = json_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    sha_file = sha_path if sha_path is not None else Path(str(json_path) + ".sha256")
    expected_sha: str | None = None
    digest_ok = True
    if sha_file.is_file():
        line = sha_file.read_text(encoding="utf-8").strip()
        expected_sha = line.split()[0].lower() if line else ""
        digest_ok = actual_sha == expected_sha
    else:
        digest_ok = False

    if not digest_ok:
        return {
            "ok": False,
            "reason": f"sha256_or_strict_schema_breach: actual={actual_sha}, expected={expected_sha}",
            "actual_sha256": actual_sha,
            "expected_sha256": expected_sha,
            "vector_count": 0,
            "matched_3way": 0,
        }

    data = json.loads(raw.decode("utf-8"))
    validate_schema_dict(
        data,
        required_keys=("schema", "toolchain", "vector_count", "vectors"),
        context="golden_vectors.json",
    )
    if data["schema"] != "entanglecert-golden-vectors-v1":
        raise SchemaValidationError(f"unexpected golden vector schema {data['schema']!r}")
    vectors = data["vectors"]
    if len(vectors) != data["vector_count"] or len(vectors) < 40:
        raise SchemaValidationError("golden vector count mismatch or < 40")

    mismatches: list[dict[str, Any]] = []
    for vec in vectors:
        validate_schema_dict(
            vec,
            required_keys=(
                "id",
                "pillar",
                "kind",
                "description",
                "expected_valid",
                "lean_verdict",
                "inputs",
                "outputs",
            ),
            context=f"golden_vector[{vec.get('id', '?')}]",
        )
        lean_v = bool(vec["lean_verdict"])
        lean_out = dict(vec["outputs"])
        py_v, py_out = evaluate_golden_vector_python(vec)
        ora_v, ora_out = evaluate_golden_vector_operationally(vec)
        if not (
            lean_v == py_v == ora_v == bool(vec["expected_valid"]) and lean_out == py_out == ora_out
        ):
            mismatches.append(
                {
                    "id": vec["id"],
                    "lean": (lean_v, lean_out),
                    "python": (py_v, py_out),
                    "oracle": (ora_v, ora_out),
                }
            )

    return {
        "ok": len(mismatches) == 0,
        "reason": "ok" if not mismatches else f"3way_parity_mismatch: {len(mismatches)} vectors",
        "actual_sha256": actual_sha,
        "expected_sha256": expected_sha,
        "vector_count": len(vectors),
        "matched_3way": len(vectors) - len(mismatches),
        "mismatches": mismatches,
    }
