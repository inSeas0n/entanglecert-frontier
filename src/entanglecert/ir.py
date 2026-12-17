"""Exact-Q EntangleIR dataclasses, strict schema validation, and SHA-256 certificate receipts.

Zero floating-point arithmetic inside the trusted verification core.
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

MAX_SAFE_JS_INT = (1 << 53) - 1


class SchemaValidationError(ValueError):
    """Raised fail-closed on malformed payloads, unknown keys, floats, or digest mismatches."""


def parse_exact_rat(val: Any, *, field_name: str = "value", allow_float: bool = False) -> Fraction:
    """Parse an exact rational strictly without silent float-tolerance drift."""
    if isinstance(val, bool):
        raise SchemaValidationError(f"{field_name}: boolean is not a valid rational")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise SchemaValidationError(f"{field_name}: non-finite float ({val}) rejected")
        if not allow_float:
            raise SchemaValidationError(
                f"{field_name}: raw float rejected in strict exact-Q kernel; supply int, Fraction, or string"
            )
        return Fraction(val)
    if isinstance(val, str):
        s = val.strip()
        if not s or s.lower() in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity"}:
            raise SchemaValidationError(f"{field_name}: invalid rational string {val!r}")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise SchemaValidationError(f"{field_name}: cannot parse rational {val!r}") from exc
    raise SchemaValidationError(f"{field_name}: unsupported type {type(val).__name__}")


def check_safe_int_cliff(n: int, *, field_name: str = "int") -> int:
    """Reject integers exceeding IEEE-754 exact safe integer cliff when JSON-bridged."""
    if isinstance(n, bool) or not isinstance(n, int):
        raise SchemaValidationError(f"{field_name}: expected int")
    if abs(n) > MAX_SAFE_JS_INT:
        raise SchemaValidationError(
            f"{field_name}: integer {n} exceeds 2^53 - 1 JSON/IEEE-754 safe integer cliff"
        )
    return n


def validate_schema_dict(
    payload: Any,
    required_keys: tuple[str, ...] | frozenset[str],
    optional_keys: tuple[str, ...] | frozenset[str] = (),
    *,
    context: str = "payload",
) -> dict[str, Any]:
    """Fail-closed strict dictionary schema validator rejecting unknown or missing keys."""
    if not isinstance(payload, dict):
        raise SchemaValidationError(f"{context}: expected dict, got {type(payload).__name__}")
    req = set(required_keys)
    allowed = req | set(optional_keys)
    keys = set(payload.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise SchemaValidationError(f"{context}: unknown schema keys rejected: {unknown}")
    missing = sorted(req - keys)
    if missing:
        raise SchemaValidationError(f"{context}: missing required schema keys: {missing}")
    return payload


def frac_to_str(q: Fraction) -> str:
    """Canonical reduced rational string matching Lean `RatQ.toFracString`."""
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def canonical_json(obj: Any) -> str:
    """Canonical LF-normalized deterministic JSON representation."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_canonical(obj: Any) -> str:
    """Compute SHA-256 hex digest of canonical JSON encoding."""
    return hashlib.sha256(canonical_json(obj).encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class CertReceipt:
    """Immutable proof-carrying certificate receipt with canonical SHA-256 digest."""

    schema: str
    pillar: str
    valid: bool
    reason: str
    inputs: dict[str, str]
    outputs: dict[str, str]
    witness: dict[str, Any] = field(default_factory=dict)
    digest_sha256: str = ""

    def body_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "pillar": self.pillar,
            "valid": self.valid,
            "reason": self.reason,
            "inputs": self.inputs,
            "outputs": self.outputs,
            "witness": self.witness,
        }

    def with_digest(self) -> CertReceipt:
        digest = sha256_canonical(self.body_dict())
        return CertReceipt(
            schema=self.schema,
            pillar=self.pillar,
            valid=self.valid,
            reason=self.reason,
            inputs=self.inputs,
            outputs=self.outputs,
            witness=self.witness,
            digest_sha256=digest,
        )

    def to_dict(self) -> dict[str, Any]:
        out = self.body_dict()
        out["digest_sha256"] = self.digest_sha256 or sha256_canonical(out)
        return out


def verify_receipt_envelope(data: dict[str, Any]) -> tuple[bool, str]:
    """Fail-closed verifier for a serialized `CertReceipt` envelope."""
    try:
        validate_schema_dict(
            data,
            required_keys=(
                "schema",
                "pillar",
                "valid",
                "reason",
                "inputs",
                "outputs",
                "witness",
                "digest_sha256",
            ),
            context="CertReceipt",
        )
    except SchemaValidationError as exc:
        return False, f"sha256_or_strict_schema_breach: {exc}"
    if data["schema"] != "entanglecert-receipt-v1":
        return False, f"sha256_or_strict_schema_breach: unsupported schema {data['schema']!r}"
    if not isinstance(data["valid"], bool):
        return False, "sha256_or_strict_schema_breach: valid must be bool"
    expected_body = {
        k: data[k] for k in ("schema", "pillar", "valid", "reason", "inputs", "outputs", "witness")
    }
    expected_digest = sha256_canonical(expected_body)
    if data["digest_sha256"] != expected_digest:
        return False, "sha256_or_strict_schema_breach: digest mismatch"
    return True, "ok"


@dataclass(frozen=True)
class ToroidalPPT2Cert:
    ad_ij: Fraction
    a_ii: Fraction
    a_jj: Fraction
    d_ii: Fraction
    d_jj: Fraction
    p_i: Fraction
    p_j: Fraction
    b_ij: Fraction
    kappa: Fraction


@dataclass(frozen=True)
class WernerNPTCert:
    d: int
    alpha: Fraction
    beta: Fraction


@dataclass(frozen=True)
class TwoQubitPPTCert:
    p0: Fraction
    p1: Fraction
    p2: Fraction
    p3: Fraction
    c: Fraction


@dataclass(frozen=True)
class ExtendCostCert:
    tr_cur: Fraction
    tr_next: Fraction
    bell_fidelity: Fraction


@dataclass(frozen=True)
class SyncNPACert:
    e00: Fraction
    e01: Fraction
    e10: Fraction
    e11: Fraction
    omega: Fraction
    theta: Fraction


@dataclass(frozen=True)
class NonMarkovWitnessCert:
    c0: Fraction
    c1: Fraction
    w0: Fraction
    w1: Fraction
    lam_min: Fraction
    lam_max: Fraction


@dataclass(frozen=True)
class GKSLKossakowskiCert:
    g1: Fraction
    gp: Fraction
    gphi: Fraction
    lam_min: Fraction
    lam_max: Fraction
