"""`entanglecert` CLI entrypoint for golden-vector verification, Channel-1 audit, and Lean emission."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from entanglecert import __version__
from entanglecert.ir import WernerNPTCert
from entanglecert.lean_emitter import emit_werner_lean_cert
from entanglecert.local_anchor_audit import run_channel1_mirage_audit
from entanglecert.npt_bound_ent import werner_theorem2_witness
from entanglecert.verify import verify_golden_vectors_file


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="entanglecert",
        description="EntangleCert v1.0.0 — Proof-Carrying Quantum Entanglement & GKSL Certifier (0 B GPU)",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("info", help="Print package version and pillar summary")

    p_gv = sub.add_parser(
        "verify-golden", help="Verify artifacts/golden_vectors.json SHA-256 and 3-way parity"
    )
    p_gv.add_argument(
        "--path",
        type=Path,
        default=Path("artifacts/golden_vectors.json"),
        help="Path to golden_vectors.json",
    )

    sub.add_parser(
        "audit-mirage",
        help="Run strictly read-only Channel-1 mirage.py _probe_psd_ppt boundary audit",
    )

    p_emit = sub.add_parser(
        "emit-werner-lean", help="Emit standalone Lean 4.37.0 Werner NPT certificate"
    )
    p_emit.add_argument("--dim", type=int, default=8, help="Local dimension d >= 3")

    args = parser.parse_args(argv)

    if args.cmd == "info":
        print(
            json.dumps(
                {
                    "package": "entanglecert",
                    "version": __version__,
                    "pillars": [
                        "EN1_ToroidalPPT2",
                        "EN2_NPTBoundEnt",
                        "EN3_ExtendCost",
                        "EN4_SyncNPA",
                        "EN5_NonMarkovGKSL",
                    ],
                    "gpu_required": False,
                },
                indent=2,
            )
        )
        return 0

    if args.cmd == "verify-golden":
        res = verify_golden_vectors_file(args.path)
        print(json.dumps(res, indent=2))
        return 0 if res["ok"] else 1

    if args.cmd == "audit-mirage":
        res = run_channel1_mirage_audit()
        print(json.dumps(res, indent=2))
        return (
            0
            if res["readonly_integrity_verified"] and res["entanglecert_exact_q_false_passes"] == 0
            else 1
        )

    if args.cmd == "emit-werner-lean":
        alpha, beta = werner_theorem2_witness(args.dim)
        print(emit_werner_lean_cert(WernerNPTCert(d=args.dim, alpha=alpha, beta=beta)))
        return 0

    return 2


if __name__ == "__main__":
    sys.exit(main())
