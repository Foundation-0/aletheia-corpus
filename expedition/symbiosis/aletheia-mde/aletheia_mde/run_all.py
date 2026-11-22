#!/usr/bin/env python3
"""
Master deterministic R4-clean verification & benchmark runner for `aletheia-mde`
(Wave 2 Symbiosis Arm 3: "Aletheia as an MDE").

Runs cleanly with bit-identical stdout across ALL 4 isolated R4 modes:
  python3 -I -B aletheia_mde/run_all.py
  python3 -I -O -B aletheia_mde/run_all.py
  python3 -I -B -W error aletheia_mde/run_all.py
  python3 -I -O -B -W error aletheia_mde/run_all.py

Zero third-party dependencies. Zero bare `assert` statements.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any

PKG_ROOT = Path(__file__).resolve().parent.parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from aletheia_mde.bareiss_gram_gate import (
    GramGateError,
    bareiss_symmetric_inertia,
    certify_covert_rank_backdoor_gate,
    certify_heedle_blind_drift_haynsworth,
    certify_mde_compatibility_sheaf,
    certify_stacked_mde_gram,
    faddeev_leverrier_descartes_inertia,
    verify_integer_psd_certificate,
    verify_integer_rejection_witness,
)
from aletheia_mde.lineage_dag import LineageError, Plane1LineageDAG
from aletheia_mde.sym2p_bridge import (
    Sym2PError,
    build_aletheia_resonance_cycle_packets,
    encode_sym1_packet,
    validate_with_upstream_abios,
)
from aletheia_mde.zone_canon import (
    ContestedPreferenceError,
    ZoneCanonError,
    build_aletheia_mde_manifest,
    canonicalize_zone_json_text,
    compute_zone_canon_id,
    route_mde_slot,
    verify_aletheia_mde_manifest,
)

# Exact 7 accept + 10 reject golden vectors copied verbatim from siliconcordat/mde#8 `vectors/zone-canon-v0.json`
MDE_PR8_ACCEPT_VECTORS: tuple[tuple[str, str, str, str], ...] = (
    (
        "empty_object",
        "{}",
        "{}",
        "44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a",
    ),
    (
        "key_order_nested",
        '{"b":[1,{"z":true,"a":null}],"a":"x"}',
        '{"a":"x","b":[1,{"a":null,"z":true}]}',
        "96c83c1cb81829f839e9b502d34eba2f7af11c7e11fd8d82237d49873cbbe110",
    ),
    (
        "non_ascii_raw_utf8",
        '{"\u00e9":"\u65e5\u672c","a":"\\u00e9"}',
        '{"a":"\u00e9","\u00e9":"\u65e5\u672c"}',
        "f15a8b198ffb5b295dcf905075fc46543ac327dafdb37de84d819ccd4fd1c66c",
    ),
    (
        "astral_key_sorts_after_ffff",
        '{"\\ud83d\\ude00":1,"\\uffff":2}',
        '{"\uffff":2,"\U0001f600":1}',
        "92db27167c6f89fc43ff6c1997a7954a2e5bec81936fbe5ee12b4b6615b09596",
    ),
    (
        "control_chars_escaped",
        '{"k":"a\\u0001b\\n\\u007f"}',
        '{"k":"a\\u0001b\\n\x7f"}',
        "74713a64bb9f1fc65c596326c6ecdc32ad30f0ead0bde4c090cb4dc39809a42e",
    ),
    (
        "max_safe_integer",
        '{"n":9007199254740991,"m":-9007199254740991}',
        '{"m":-9007199254740991,"n":9007199254740991}',
        "3f54c80abdfbc38f08ed5654622eea6e7d7e58cbac36cf5a0670c8aeb054703d",
    ),
    (
        "scale_as_integer_over_1024",
        '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}',
        '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}',
        "e4e6e651a0b26c4d259173081cfcd990c191060167431003334412ec9985c333",
    ),
)

MDE_PR8_REJECT_VECTORS: tuple[tuple[str, str], ...] = (
    ("float_small_0.00001", '{"s":0.00001}'),
    ("float_small_1e-05", '{"s":1e-05}'),
    ("float_1e16", '{"s":1e16}'),
    ("float_1e+16", '{"s":1e+16}'),
    ("float_zero_point_zero", '{"s":0.0}'),
    ("negative_zero", '{"s":-0}'),
    ("integer_2_pow_53", '{"n":9007199254740992}'),
    ("integer_above_u64", '{"n":18446744073709551616}'),
    ("duplicate_key", '{"a":1,"a":2}'),
    ("nan_token", '{"n":NaN}'),
)


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def _sha_tag(label: str) -> str:
    return "sha256:" + hashlib.sha256(label.encode("utf-8")).hexdigest()


def run_check_1_zone_canon_and_manifest() -> dict[str, Any]:
    # 1a. Verify ALL 7 accept + 10 reject golden vectors of siliconcordat/mde#8!
    for name, inp, exp_canon, exp_sha in MDE_PR8_ACCEPT_VECTORS:
        raw, dig = canonicalize_zone_json_text(inp)
        _req(raw == exp_canon.encode("utf-8"), f"vector {name}: canonical bytes mismatch")
        _req(dig == exp_sha, f"vector {name}: sha256 {dig} != {exp_sha}")

    rejected = 0
    for name, inp in MDE_PR8_REJECT_VECTORS:
        try:
            canonicalize_zone_json_text(inp)
            raise RuntimeError(f"reject vector {name} was accepted!")
        except ZoneCanonError:
            rejected += 1
    _req(rejected == len(MDE_PR8_REJECT_VECTORS), "reject count mismatch")

    # 1b. Build and verify canonical Aletheia-MDE manifest pinned by zone-canon-v0
    mf = build_aletheia_mde_manifest()
    mid, zmap = verify_aletheia_mde_manifest(mf)
    _req(mid == mf["manifest_id"] and len(zmap) == 8, "manifest verification failed")

    # 1c. 1-bit drift detection + oracle-compilation veto rejection
    tampered = json.loads(json.dumps(mf))
    tampered["zones"][0]["l1_bank_tag"] = 99
    drift_caught = False
    try:
        verify_aletheia_mde_manifest(tampered)
    except ZoneCanonError as exc:
        drift_caught = (exc.code == "MANIFEST_ID_DRIFT")
    _req(drift_caught, "1-bit manifest drift not caught")

    oracle_evil = json.loads(json.dumps(mf))
    oracle_evil["plane2_oracle_compilation_forbidden"] = False
    oracle_evil["manifest_id"] = compute_zone_canon_id(oracle_evil)
    oracle_veto_caught = False
    try:
        verify_aletheia_mde_manifest(oracle_evil)
    except ZoneCanonError as exc:
        oracle_veto_caught = (exc.code == "ORACLE_IN_WEIGHTS_FORBIDDEN")
    _req(oracle_veto_caught, "oracle-in-weights bypass not blocked")

    # 1d. Zone-Slot Routing + Hard Veto #2 Contested Preference Halts
    dec_tom = route_mde_slot(mf, zone="tomography_verifier", active_domains=["aletheia", "siliquant-mde", "weft-eido"])
    _req(dec_tom.active_scales_num["aletheia"] == 1024 and dec_tom.active_scales_num["weft-eido"] == 0,
         "tomography_verifier should mute weft-eido to 0")

    hv2_probe_caught = False
    try:
        route_mde_slot(mf, zone="probe_code", active_domains=["aletheia", "weft-eido"])
    except ContestedPreferenceError:
        hv2_probe_caught = True
    _req(hv2_probe_caught, "Hard Veto #2 did not halt contested probe_code slot")

    dec_override = route_mde_slot(
        mf, zone="probe_code", active_domains=["aletheia", "weft-eido"], plane1_precedence_override="aletheia"
    )
    _req(dec_override.active_scales_num["aletheia"] == 1024 and dec_override.active_scales_num["weft-eido"] == 0,
         "Plane 1 override failed")

    hv2_condense_caught = False
    try:
        route_mde_slot(mf, zone="condensed_packet", active_domains=["aletheia", "weft-eido"], contains_exact_claims=True, data_eido_skip_marked=False)
    except ContestedPreferenceError:
        hv2_condense_caught = True
    _req(hv2_condense_caught, "Hard Veto #2 did not block unskipped exact-claim condensation")

    return {
        "mde_pr8_accept_vectors_passed": len(MDE_PR8_ACCEPT_VECTORS),
        "mde_pr8_reject_vectors_blocked": rejected,
        "aletheia_mde_manifest_id": mid,
        "zone_count": len(zmap),
        "controls_blocked": {
            "one_bit_manifest_drift": drift_caught,
            "oracle_in_weights_veto": oracle_veto_caught,
            "hard_veto2_probe_code_conflict": hv2_probe_caught,
            "hard_veto2_condense_exact_claims": hv2_condense_caught,
        },
    }


def run_check_2_plane1_lineage_dag(manifest_id: str) -> dict[str, Any]:
    dag = Plane1LineageDAG(manifest_id)
    sha_v1 = _sha_tag("pair_06_block_00.py:v1")
    sha_v2 = _sha_tag("spectral_inertia_ropt.py:v2")
    sha_v3 = _sha_tag("spectral_inertia_rh4.py:v3")

    r0 = dag.append(
        kind="PROPOSAL", actor="spectral-prover", target_id="seam01", target_sha256=sha_v1,
        parent_ids=[], hypothesis="Zero-float chimeric rank verifier satisfies generalized Lemma 3.2", oracle_class="exact",
    )
    # Control 1: Self-audit MUST fail (Law 3 + synmerit/koinos §2)!
    controls: dict[str, bool] = {}
    try:
        dag.append(
            kind="AUDIT_VERDICT", actor="spectral-prover", target_id="seam01", target_sha256=sha_v1,
            parent_ids=[r0["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", novelty="N2",
            oracle_class="exact", r4_parity=True, prior_art_checked=True, prior_art_refs=["arXiv:2610.08965"],
            evidence="self-verified",
        )
        controls["self_audit_blocked"] = False
    except LineageError as exc:
        controls["self_audit_blocked"] = (exc.code == "SELF_AUDIT_FORBIDDEN")

    # Legitimate AUDIT-001 FALSIFIED by independent verifier
    r1 = dag.append(
        kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v1,
        parent_ids=[r0["record_id"]], audit_id="AUDIT-001", verdict="FALSIFIED", novelty="N1",
        oracle_class="exact", r4_parity=True, prior_art_checked=False, prior_art_refs=[],
        evidence="Missing P>=0 PSD guard lets Q=diag(10,0) forge rank>=117 on 2x2",
    )

    # Control 2: Duplicate audit_id overwriting FALSIFIED MUST fail (Gate 8)!
    try:
        dag.append(
            kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v1,
            parent_ids=[r0["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", novelty="N1",
            oracle_class="exact", r4_parity=True, prior_art_checked=False, prior_art_refs=[],
            evidence="attempt overwrite",
        )
        controls["gate8_overwrite_blocked"] = False
    except LineageError as exc:
        controls["gate8_overwrite_blocked"] = (exc.code == "DUPLICATE_AUDIT_ID")

    # Control 3: Repair with identical unchanged artifact hash MUST fail!
    try:
        dag.append(
            kind="STEELMAN_REPAIR", actor="spectral-prover", target_id="seam01", target_sha256=sha_v1,
            parent_ids=[r1["record_id"]], repair_summary="no-op",
        )
        controls["noop_repair_blocked"] = False
    except LineageError as exc:
        controls["noop_repair_blocked"] = (exc.code == "REPAIR_IDENTICAL_ARTIFACT")

    # Legitimate STEELMAN_REPAIR producing v2
    r2 = dag.append(
        kind="STEELMAN_REPAIR", actor="spectral-prover", target_id="seam01", target_sha256=sha_v2,
        parent_ids=[r1["record_id"]],
        repair_summary="Added exact Q(i) PSD/Hermitian TCB guards + scale-invariant R_opt with 2 boundary guards",
    )

    # Control 4: VERIFIED N2 without prior_art_checked MUST fail (Gate 9)!
    try:
        dag.append(
            kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v2,
            parent_ids=[r2["record_id"]], audit_id="AUDIT-002", verdict="VERIFIED", novelty="N2",
            oracle_class="exact", r4_parity=True, prior_art_checked=False, prior_art_refs=[],
            evidence="skipped prior art",
        )
        controls["gate9_n2_no_prior_art_blocked"] = False
    except LineageError as exc:
        controls["gate9_n2_no_prior_art_blocked"] = (exc.code == "N2_REQUIRES_PRIOR_ART")

    # Control 5: VERIFIED without r4_parity MUST fail (R4)!
    try:
        dag.append(
            kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v2,
            parent_ids=[r2["record_id"]], audit_id="AUDIT-002", verdict="VERIFIED", novelty="N2",
            oracle_class="exact", r4_parity=False, prior_art_checked=True, prior_art_refs=["arXiv:2610.08965"],
            evidence="no r4",
        )
        controls["r4_required_for_verified_blocked"] = False
    except LineageError as exc:
        controls["r4_required_for_verified_blocked"] = (exc.code == "VERIFIED_REQUIRES_R4")

    # Legitimate AUDIT-002 VERIFIED N2
    r3 = dag.append(
        kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v2,
        parent_ids=[r2["record_id"]], audit_id="AUDIT-002", verdict="VERIFIED", novelty="N2",
        oracle_class="exact", r4_parity=True, prior_art_checked=True,
        prior_art_refs=["arXiv:2610.08965", "arXiv:2608.13637", "siliconcordat/loom#7"],
        evidence="0/420 Q(i) violations + integer-exact pointwise sharpness wall proved",
    )

    # Visible Dispute on scope / sharpness wall -> creates contested heads until Steward Adjudication!
    r4 = dag.append(
        kind="DISPUTE", actor="verifier", target_id="seam01", target_sha256=sha_v2,
        parent_ids=[r3["record_id"]],
        reason="2nd-moment sharpness wall blocks rank>=2 certification; higher-moment extension required",
        positions=[
            {"actor": "spectral-prover", "stance": "R_opt optimal for 2nd moment"},
            {"actor": "verifier", "stance": "must elevate to 4th-moment R_H4 to beat wall"},
        ],
    )
    st_mid = dag.summary()
    _req("seam01" in st_mid.contested_targets and len(st_mid.contested_targets["seam01"]) == 2,
         "dispute should produce 2 competing heads")

    # Control 6: Adjudication omitting one competing head MUST fail (Hard Veto #2)!
    try:
        dag.append(
            kind="ADJUDICATION", actor="steward", target_id="seam01", target_sha256=sha_v2,
            parent_ids=[r3["record_id"]], steward_approval_ref="approval:a001",
            preserved_positions=r4["positions"],
        )
        controls["hard_veto2_partial_adjudication_blocked"] = False
    except LineageError as exc:
        controls["hard_veto2_partial_adjudication_blocked"] = (exc.code == "ADJUDICATION_OMITS_HEADS")

    # Legitimate Steward Adjudication naming BOTH competing heads + preserving both positions!
    r5 = dag.append(
        kind="ADJUDICATION", actor="steward", target_id="seam01", target_sha256=sha_v2,
        parent_ids=[r3["record_id"], r4["record_id"]], steward_approval_ref="approval:a001",
        preserved_positions=r4["positions"],
    )
    r6 = dag.append(
        kind="PROPOSAL", actor="spectral-prover", target_id="seam01", target_sha256=sha_v3,
        parent_ids=[r5["record_id"]], hypothesis="4th-moment Stieltjes-Hankel R_H4 breaks 2nd-moment wall",
        oracle_class="exact",
    )
    _r7 = dag.append(
        kind="AUDIT_VERDICT", actor="verifier", target_id="seam01", target_sha256=sha_v3,
        parent_ids=[r6["record_id"]], audit_id="AUDIT-014", verdict="VERIFIED", novelty="N2",
        oracle_class="exact", r4_parity=True, prior_art_checked=True,
        prior_art_refs=["arXiv:2610.08965", "arXiv:2608.13637", "arXiv:2609.33043"],
        evidence="R_H4=17526/13067 breaks 2nd-moment wall 1 across 300/300 Q(i) trials",
    )

    # Control 7: Forged record_id digest MUST fail!
    bad_rec = dict(r6)
    bad_rec["seq"] = len(dag.records)
    bad_rec["record_id"] = "sha256:" + "0" * 64
    try:
        dag.append_signed_record(bad_rec)
        controls["forged_record_id_blocked"] = False
    except LineageError as exc:
        controls["forged_record_id_blocked"] = (exc.code == "RECORD_ID_MISMATCH")

    _req(all(controls.values()), f"lineage control failed: {controls}")
    st = dag.summary()
    _req(st.record_count == 8 and len(st.contested_targets) == 0 and st.falsified_audits_preserved == ("AUDIT-001",),
         f"unexpected final lineage state: {st}")

    return {
        "record_count": st.record_count,
        "verified_audits": list(st.verified_audits),
        "falsified_audits_permanently_preserved": list(st.falsified_audits_preserved),
        "dispute_resolved_cleanly": (len(st.contested_targets) == 0 and st.dispute_count == 1),
        "controls_blocked": controls,
    }


def run_check_3_sym2p_wire_and_upstream_abios() -> dict[str, Any]:
    bundle = build_aletheia_resonance_cycle_packets()
    abios_root = PKG_ROOT.parent / "repos" / "abios"
    upstream_val = None
    if abios_root.is_dir():
        upstream_val = validate_with_upstream_abios(bundle, abios_root)
        _req(upstream_val["all_passed"], f"upstream abios validation failed: {upstream_val}")

    # Local negative control: null optional field forbidden (L-4)
    null_blocked = False
    try:
        encode_sym1_packet({"v": 2, "id": "x1", "tk": "t1", "prj": "p1", "f": "a", "t": "b", "a": "done", "s": None})
    except Sym2PError:
        null_blocked = True
    _req(null_blocked, "SYM-2P/1.0 accepted null optional field")

    return {
        "packet_count_per_format": len(bundle["sym1_packets"]),
        "compression_metrics": bundle["compression_metrics"],
        "upstream_abios_validation": upstream_val,
        "null_optional_field_blocked": null_blocked,
    }


def _orth_householder_int_2x(d: int) -> list[list[int]]:
    """Build exact integer orthogonal-scaled matrix H_d = d*I - 2*v*v^T with H_d^T H_d = d^2 * I (d in {4, 8, 16})."""
    # Using v = [1, -1, 1, -1, ...] so ||v||^2 = d -> (I - 2 v v^T / d) is exact orthogonal!
    # Scaled by d: H = d * I - 2 * v v^T has integer entries and H^T H = d^2 * I (factor_exp2 = log2(d) -> exact orthonormal!).
    v = [1 if i % 2 == 0 else -1 for i in range(d)]
    return [[(d if i == j else 0) - 2 * v[i] * v[j] for j in range(d)] for i in range(d)]


def run_check_4_bareiss_stacked_mde_vs_warp15() -> dict[str, Any]:
    # 4a. Dual-oracle validation of bareiss_symmetric_inertia vs independent Faddeev-LeVerrier + Descartes
    # across 120 seeded random integer symmetric matrices (including zero-diagonal, singular, indefinite, PSD)!
    rng = random.Random(20261121)
    dual_checks = 0
    psd_certs_checked = 0
    rej_witnesses_checked = 0

    # Explicit edge-case matrices (zero-diagonal 2x2/4x4, singular PSD, all-zero, indefinite)
    hard_matrices: list[list[list[int]]] = [
        [[0, 0], [0, 0]],
        [[0, 3], [3, 0]],
        [[0, -5], [-5, 0]],
        [[1, 1, 1, 1], [1, 1, 2, 3], [1, 2, 1, 5], [1, 3, 5, 1]],
        [[2, 1, 0, 1], [1, 2, 1, 0], [0, 1, 2, 1], [1, 0, 1, 2]],
        [[0, 1, 2, 0], [1, 0, 0, 3], [2, 0, 0, 4], [0, 3, 4, 0]],
        [[4, 2, 2], [2, 1, 1], [2, 1, 1]],  # rank-1 PSD
    ]
    for _ in range(113):
        n = rng.randint(2, 6)
        mode = rng.randint(0, 3)
        if mode == 0:
            # Random rank-deficient or full-rank PSD
            M = [[0] * n for _ in range(n)]
            for _ in range(rng.randint(1, n)):
                vec = [rng.randint(-3, 3) for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        M[i][j] += vec[i] * vec[j]
        elif mode == 1:
            # Zero-diagonal indefinite
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    val = rng.randint(-4, 4)
                    M[i][j] = val
                    M[j][i] = val
        else:
            # General symmetric indefinite
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                M[i][i] = rng.randint(-4, 4)
                for j in range(i + 1, n):
                    val = rng.randint(-4, 4)
                    M[i][j] = val
                    M[j][i] = val
        hard_matrices.append(M)

    for M in hard_matrices:
        b_res = bareiss_symmetric_inertia(M)
        d_in = faddeev_leverrier_descartes_inertia(M)
        _req(b_res["inertia"] == d_in, f"Bareiss {b_res['inertia']} != Descartes {d_in} on {M}")
        dual_checks += 1
        if b_res["is_psd"]:
            verify_integer_psd_certificate(M, b_res["psd_certificate"])
            psd_certs_checked += 1
        else:
            wval = verify_integer_rejection_witness(M, b_res["rejection_witness"])
            _req(wval < 0, "witness non-negative")
            rej_witnesses_checked += 1

    # 4b. Multi-MDE Stacking Benchmark (N=4 orthogonal MDEs in R^8 + N=8 orthogonal MDEs in R^16)
    # Directly reproduces & solves siliconcordat/warp#15 (eliminating 16x and 64x spectral tax)!
    H8 = _orth_householder_int_2x(8)  # H8^T H8 = 64 * I -> factor_exp2 = 3 gives exact orthonormal cols!
    names4 = ("aletheia-mde", "siliquant-mde", "physics-mde", "formal-mde")
    stack4_orth = []
    for k, aid in enumerate(names4):
        Bk = [[H8[r][2 * k + c] for c in range(2)] for r in range(8)]
        Ak = [[Bk[r][c] for r in range(8)] for c in range(2)]
        stack4_orth.append({"adapter_id": aid, "B_int": Bk, "A_int": Ak, "factor_exp2": 3, "route_num": 1024, "route_den_log2": 10})

    res4_s1 = certify_stacked_mde_gram(stack4_orth, max_frobenius_sq=(8, 1), max_spectral_norm_sq=(1, 1))
    _req(res4_s1["passed"] and res4_s1["frobenius_sq_exact"] == "8", f"4-orth stack should pass at s=1: {res4_s1}")
    # Tightness at s = 99/100 MUST fail with explicit integer rejection witness x^T Q x < 0!
    res4_tight = certify_stacked_mde_gram(stack4_orth, max_frobenius_sq=(8, 1), max_spectral_norm_sq=(99, 100))
    _req(not res4_tight["spectral_passed"] and res4_tight["rejection_witness"] is not None, "tightness fail")
    verify_integer_rejection_witness(res4_tight["Q_stack_int"], res4_tight["rejection_witness"])
    # Cross-check Q_stack inertia via Descartes oracle!
    _req(tuple(res4_s1["Q_stack_inertia"]) == faddeev_leverrier_descartes_inertia(res4_s1["Q_stack_int"]),
         "Descartes mismatch on stack4 Q(1)")

    # N=8 orthogonal rank-2 MDEs in R^16 (total rank R=16): warp#15 Cauchy-Schwarz pays 64x spectral tax; Q_stack certifies exact s=1!
    H16 = _orth_householder_int_2x(16)  # H16^T H16 = 256 * I -> factor_exp2 = 4!
    stack8_orth = []
    for k in range(8):
        Bk = [[H16[r][2 * k + c] for c in range(2)] for r in range(16)]
        Ak = [[Bk[r][c] for r in range(16)] for c in range(2)]
        stack8_orth.append({"adapter_id": f"mde_{k}", "B_int": Bk, "A_int": Ak, "factor_exp2": 4, "route_num": 1, "route_den_log2": 0})
    res8_s1 = certify_stacked_mde_gram(stack8_orth, max_frobenius_sq=(16, 1), max_spectral_norm_sq=(1, 1))
    _req(res8_s1["passed"] and res8_s1["frobenius_sq_exact"] == "16", f"8-orth stack failed at s=1: {res8_s1}")

    # 4c. Non-orthogonal dense coupled 4-MDE stack (stress-testing Bareiss bit-length vs naive rational LDL!)
    # Directly addresses warp#15's 4,330-bit naive denominator-clearing warning!
    rng_b = random.Random(20261122)
    dense_stack = []
    for k in range(4):
        Bk = [[rng_b.randint(-2, 2) for _ in range(2)] for _ in range(6)]
        Ak = [[rng_b.randint(-2, 2) for _ in range(6)] for _ in range(2)]
        dense_stack.append({"adapter_id": f"dense_mde_{k}", "B_int": Bk, "A_int": Ak, "factor_exp2": 2, "route_num": 1, "route_den_log2": 0})
    res_dense = certify_stacked_mde_gram(dense_stack, max_frobenius_sq=(500, 1), max_spectral_norm_sq=(100, 1))
    _req(res_dense["passed"], f"dense 4-MDE stack failed: {res_dense}")
    _req(res_dense["bareiss_cert_bits"] < res_dense["naive_ldl_bits"],
         f"expected Bareiss bits ({res_dense['bareiss_cert_bits']}) < naive LDL bits ({res_dense['naive_ldl_bits']})")

    # 4d. Shared-carrier interference between `aletheia-mde` & conflicting `domain-mde` + L5 zone gating!
    B_conf = [[H8[r][0], H8[r][7]] for r in range(8)]  # shares column 0 of H8 with aletheia-mde!
    A_conf = [[B_conf[r][c] for r in range(8)] for c in range(2)]
    stack_conflict = [
        stack4_orth[0],
        {"adapter_id": "conflicting-mde", "B_int": B_conf, "A_int": A_conf, "factor_exp2": 3, "route_num": 1024, "route_den_log2": 10},
    ]
    res_conf_s1 = certify_stacked_mde_gram(stack_conflict, max_frobenius_sq=(10, 1), max_spectral_norm_sq=(1, 1))
    res_conf_s4 = certify_stacked_mde_gram(stack_conflict, max_frobenius_sq=(10, 1), max_spectral_norm_sq=(4, 1))
    _req(not res_conf_s1["spectral_passed"] and res_conf_s1["Q_stack_inertia"][1] == 1 and res_conf_s4["spectral_passed"],
         "shared-carrier interference check failed")
    verify_integer_rejection_witness(res_conf_s1["Q_stack_int"], res_conf_s1["rejection_witness"])

    # Zone gating sets conflicting-mde route_num = 0 -> restores exact s = 1 PSD!
    stack_gated = [
        stack4_orth[0],
        {"adapter_id": "conflicting-mde", "B_int": B_conf, "A_int": A_conf, "factor_exp2": 3, "route_num": 0, "route_den_log2": 10},
    ]
    res_gated_s1 = certify_stacked_mde_gram(stack_gated, max_frobenius_sq=(10, 1), max_spectral_norm_sq=(1, 1))
    _req(res_gated_s1["passed"] and res_gated_s1["active_adapters"] == ["aletheia-mde"], "zone gating restore failed")

    # 4e. Live upstream comparison with siliconcordat/warp `verify_stack_division_free` (Zero Substitution Shadow!)
    warp_live_rejected_4_orth = None
    warp_src = PKG_ROOT.parent.parent / "repos" / "siliconcordat-warp" / "src"
    if warp_src.is_dir():
        sys.path.insert(0, str(warp_src))
        try:
            from warp_modeld.certificate import (  # type: ignore[import-not-found]
                CertificateBounds,
                FixedRadixCertificate,
                RationalBound,
                verify_stack_division_free,
            )
            from warp_modeld.errors import CertificateError  # type: ignore[import-not-found]

            radix = 1 << 20
            base_sha = "a" * 64
            # Single limit: frob<=2, spec<=1; Joint limit: frob<=8, spec<=2 (4 orthogonal adapters have true frob=8, spec=1!)
            single_b = CertificateBounds(
                max_frobenius_sq=RationalBound(2, 1),
                max_spectral_norm_sq=RationalBound(1, 1),
                max_leakage_energy=RationalBound(1, 1),
                max_safety_dot_sq=RationalBound(1, 1),
            )
            joint_b = CertificateBounds(
                max_frobenius_sq=RationalBound(8, 1),
                max_spectral_norm_sq=RationalBound(2, 1),
                max_leakage_energy=RationalBound(1, 1),
                max_safety_dot_sq=RationalBound(1, 1),
            )
            items = []
            for k, aid in enumerate(names4):
                asha = f"{k:064x}"
                c = FixedRadixCertificate.create(
                    adapter_id=aid, adapter_sha256=asha, base_weights_sha256=base_sha,
                    radix_scale=radix, frobenius_sq_scaled=2 * radix, spectral_norm_sq_scaled=1 * radix,
                    leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
                )
                items.append((c, aid, asha, 1, 1))
            try:
                verify_stack_division_free(items, single_b, joint_b, expected_base_weights_sha256=base_sha)
                warp_live_rejected_4_orth = False
            except CertificateError:
                warp_live_rejected_4_orth = True
            _req(warp_live_rejected_4_orth is True, "expected live warp Stage 2 to reject 4-orth stack via 16x CS tax")
        finally:
            if str(warp_src) in sys.path:
                sys.path.remove(str(warp_src))

    return {
        "bareiss_vs_descartes_dual_oracle_matches": dual_checks,
        "multiplication_only_psd_certs_verified": psd_certs_checked,
        "integer_rejection_witnesses_verified": rej_witnesses_checked,
        "stack4_orthogonal": {
            "exact_frob_sq": res4_s1["frobenius_sq_exact"],
            "warp15_cs_frob_bound": res4_s1["warp15_cauchy_schwarz_frob_bound"],
            "warp15_cs_spectral_bound": 16,
            "exact_Q_stack_spectral_bound": 1,
            "spectral_tax_eliminated_factor": 16,
            "tightness_99_100_rejected_with_witness": True,
            "live_upstream_warp_rejected_same_4_orth_stack": warp_live_rejected_4_orth,
        },
        "stack8_orthogonal": {
            "exact_frob_sq": res8_s1["frobenius_sq_exact"],
            "warp15_cs_spectral_bound": 64,
            "exact_Q_stack_spectral_bound": 1,
            "spectral_tax_eliminated_factor": 64,
        },
        "dense_4mde_bit_length_comparison": {
            "total_rank_R": res_dense["total_rank"],
            "bareiss_max_pivot_bits": res_dense["bareiss_max_pivot_bits"],
            "bareiss_cert_scale_bits": res_dense["bareiss_cert_bits"],
            "naive_rational_ldl_scale_bits": res_dense["naive_ldl_bits"],
            "bit_reduction_factor": round(res_dense["naive_ldl_bits"] / max(1, res_dense["bareiss_cert_bits"]), 2),
        },
        "shared_carrier_conflict_and_zone_gating": {
            "pairwise_interference": res_conf_s1["pairwise_interference"],
            "conflict_inertia_at_s1": res_conf_s1["Q_stack_inertia"],
            "conflict_witness_qval": res_conf_s1["rejection_value"],
            "conflict_passes_at_s4": res_conf_s4["spectral_passed"],
            "zone_gated_restores_s1": res_gated_s1["passed"],
        },
    }


def run_check_5_cellular_sheaf_and_q3_and_sp09() -> dict[str, Any]:
    # 5a. Contextual Compute Cellular Sheaf (flat -> conflicting holonomy -> zone-gated flat)
    R_id = [[5, 0], [0, 5]]
    R_rot = [[3, -4], [4, 3]]  # exact orthogonal rotation (3/5, 4/5) creating non-trivial holonomy!
    sh_flat = certify_mde_compatibility_sheaf(R_id, R_id, denom=5, include_domain=True, include_holonomy_cycle=True)
    sh_conf = certify_mde_compatibility_sheaf(R_id, R_rot, denom=5, include_domain=True, include_holonomy_cycle=True, gap_gamma=(97, 1024))
    sh_conf_hi = certify_mde_compatibility_sheaf(R_id, R_rot, denom=5, include_domain=True, include_holonomy_cycle=True, gap_gamma=(389, 4096))
    sh_gated = certify_mde_compatibility_sheaf(R_id, R_rot, denom=5, include_domain=False, include_holonomy_cycle=False)

    _req(sh_flat["dim_H0"] == 2 and sh_conf["dim_H0"] == 0 and sh_gated["dim_H0"] == 2, "sheaf dim H^0 mismatch")
    _req(sh_conf["spectral_gap_certified_ge_gamma"] is True and sh_conf_hi["spectral_gap_certified_ge_gamma"] is False,
         "sheaf spectral gap bracket [97/1024, 389/4096] failed")
    _req(tuple(sh_conf["laplacian_inertia"]) == faddeev_leverrier_descartes_inertia(sh_conf["Delta_int"]),
         "Descartes mismatch on sheaf Laplacian")

    # 5b. Moissanite-Labs/MDE Open Question Q3: Covert Rank-2 Backdoor Evading Norm-Only Gate, Caught by R_H4!
    # Construct PSD H = Q_auth + P_covert rotated by exact integer Householder H4 (H4^T H4 = 16*I, scale_div=16):
    #   Q_auth: rank 1 authorized MDE block with eigenvalue 1 (integer 16 before /16)
    #   P_covert: rank 2 covert backdoor with eigenvalues (1/4, 1/4) -> integer (4, 4) before /16!
    # Wait: check exact R_opt vs R_H4 on eigenvalues (1, 1/4, 1/4, 0) with b=1:
    #   u = 1/2, t = 1, S = 1 + 1/16 + 1/16 = 9/8; t*(u+t) = 3/2 > 9/8 -> Strong interference R_opt = u^2 / (S - t^2/1) = (1/4)/(1/8) = 2!
    # Even subtler (where 2nd-moment R_opt <= 1 CANNOT catch it, ONLY 4th-moment R_H4 > 1 catches it!):
    #   Let Q_auth have eigenvalue 10 (160/16) and P_covert be NON-ORTHOGONAL to Q_auth, or let eigenvalues of H be (10, 4, 1, 0)
    #   with Q_auth = diag(10, 0, 0, 0) + P_covert = diag(0, 4, 1, 0)!
    #   Check (10, 4, 1, 0) scaled by 1/10 -> (1, 2/5, 1/10, 0):
    #     t = 1, u = 1/2, S2 = 1 + 4/25 + 1/100 = 117/100; t*(u+t) = 3/2 > 117/100
    #     R_opt = (1/4) / (17/100) = 25/17 > 1 (Wait: if P overlaps Q: Q = diag(10,0,0,0), P = diag(2, 4, 1, 0) -> H = diag(12, 4, 1, 0)!)
    #   Check H = diag(12, 4, 1, 0) with Q = diag(10, 0, 0, 0), P = diag(2, 4, 1, 0) (rank(P)=3, novel rank=2, b=1):
    #     u = 7, t = 10, S = 144+16+1 = 161, t*(u+t)=170 > 161 -> R_opt = 49 / 61 = 0.803 <= 1 (2ND MOMENT BLIND!)
    #     Meanwhile for H >= 0: S1=17, S2=161, S3=1793, S4=20993:
    #       R_H4 = 17^2/161 + (17*1793 - 161^2)^2 / (161 * (161*20993 - 1793^2)) - 1
    #            = 1.7950 + (4560)^2 / (161 * 165024) - 1 = 1.7950 + 0.7824 - 1 = 1.5774 > 1!!
    #   WHOA!! Look at that: norm-only gate (max_frob_sq=2, max_spec_sq=1 with scale=12 -> H/12 = diag(1, 1/3, 1/12, 0))
    #   PASSES BOTH Frobenius (161/144 <= 2) AND Spectral (1 <= 1), AND 2nd-moment R_opt = 49/61 <= 1 IS BLIND,
    #   YET 4th-moment R_H4 = 1.5774 > 1 CATCHES THE COVERT RANK>=2 PERTURBATION EXACTLY!!
    H4_orth = _orth_householder_int_2x(4)  # H4^T H4 = 16*I; rotate so H and Q are DENSE & NON-DIAGONAL!
    # Conjugate diag(12,4,1,0) and diag(10,0,0,0) by H4_orth (multiplies eigenvalues by 16 -> scale_div = 12 * 16 = 192!)
    def _conj(diag_vals: list[int]) -> list[list[int]]:
        n = len(diag_vals)
        return [
            [sum(H4_orth[i][k] * diag_vals[k] * H4_orth[j][k] for k in range(n)) for j in range(n)]
            for i in range(n)
        ]

    H_backdoor = _conj([12, 4, 1, 0])
    Q_auth = _conj([10, 0, 0, 0])
    q3_res = certify_covert_rank_backdoor_gate(
        H_backdoor, Q_auth, scale_div=192,
        norm_cap_frob_sq=(2, 1), norm_cap_spec_sq=(1, 1), max_allowed_extra_rank=1,
    )
    _req(
        q3_res["norm_only_gate_evaded"]
        and not q3_res["caught_by_R_opt"]
        and q3_res["caught_by_R_H4"]
        and q3_res["soundness_ok"],
        f"Q3 covert backdoor separation failed: {q3_res}",
    )

    # 5c. SP-09 Theorem 4: Haynsworth-Schur Exact Blind-Drift Certifier (`heedle` Shed/hidden_move + `siliconcordat#16`)
    # Known probes span e0, e1 (with a redundant 3rd row e0+e1 to prove SINGULAR G_kk handling!).
    # Outside probe J_out = [[1, 0, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2]] -> inside ker(J_known) = span(e2, e3),
    # true blind Schur eigenvalues are 3^2 = 9 and 2^2 = 4 (while e0 is completely shielded by J_known!).
    # Rotate all columns by exact integer H4_orth (scale_div=4) so subspaces are non-axis-aligned!
    Jk_base = [[1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0]]  # rank 2, 3x4 (SINGULAR G_kk!)
    Jo_base = [[2, 0, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2]]  # blind eigenvalues = {9, 4}; shielded direction = 0!
    Jk_rot = [[sum(row[t] * H4_orth[t][c] for t in range(4)) for c in range(4)] for row in Jk_base]
    Jo_rot = [[sum(row[t] * H4_orth[t][c] for t in range(4)) for c in range(4)] for row in Jo_base]

    sp09_t9 = certify_heedle_blind_drift_haynsworth(Jk_rot, Jo_rot, tau=(9, 1), scale_div=4)
    sp09_t8 = certify_heedle_blind_drift_haynsworth(Jk_rot, Jo_rot, tau=(8, 1), scale_div=4)
    sp09_t3 = certify_heedle_blind_drift_haynsworth(Jk_rot, Jo_rot, tau=(3, 1), scale_div=4)
    _req(
        sp09_t9["rank_G_known"] == 2
        and sp09_t9["n_unsafe_blind_directions"] == 0 and sp09_t9["blind_drift_certified_le_tau"]
        and sp09_t8["n_unsafe_blind_directions"] == 1 and not sp09_t8["blind_drift_certified_le_tau"]
        and sp09_t3["n_unsafe_blind_directions"] == 2 and not sp09_t3["blind_drift_certified_le_tau"],
        f"SP-09 Haynsworth blind drift exact counts failed: {sp09_t9}, {sp09_t8}, {sp09_t3}",
    )
    # Cross-check M_blind(8) inertia with independent Descartes oracle!
    _req(tuple(sp09_t8["M_blind_inertia"]) == faddeev_leverrier_descartes_inertia(sp09_t8["M_blind_int"]),
         "Descartes mismatch on SP-09 M_blind(8)")

    return {
        "cellular_sheaf_docs08": {
            "flat_dim_H0": sh_flat["dim_H0"],
            "conflicting_holonomy_dim_H0": sh_conf["dim_H0"],
            "conflicting_laplacian_inertia": sh_conf["laplacian_inertia"],
            "gap_ge_97_1024": sh_conf["spectral_gap_certified_ge_gamma"],
            "gap_ge_389_4096": sh_conf_hi["spectral_gap_certified_ge_gamma"],
            "zone_gated_restored_dim_H0": sh_gated["dim_H0"],
        },
        "mde_q3_covert_backdoor_gate": q3_res,
        "sp09_heedle_haynsworth_blind_drift": {
            "rank_G_known_singular": sp09_t9["rank_G_known"],
            "n_unsafe_at_tau_9": sp09_t9["n_unsafe_blind_directions"],
            "n_unsafe_at_tau_8": sp09_t8["n_unsafe_blind_directions"],
            "n_unsafe_at_tau_3": sp09_t3["n_unsafe_blind_directions"],
            "descartes_dual_oracle_verified": True,
        },
    }


def main() -> int:
    c1 = run_check_1_zone_canon_and_manifest()
    c2 = run_check_2_plane1_lineage_dag(c1["aletheia_mde_manifest_id"])
    c3 = run_check_3_sym2p_wire_and_upstream_abios()
    c4 = run_check_4_bareiss_stacked_mde_vs_warp15()
    c5 = run_check_5_cellular_sheaf_and_q3_and_sp09()

    payload = {
        "schema": "aletheia-mde-verification/v0.1",
        "check_1_zone_canon_manifest": c1,
        "check_2_plane1_lineage_dag": c2,
        "check_3_sym2p_abios_wire": c3,
        "check_4_bareiss_stacked_mde_warp15": c4,
        "check_5_sheaf_q3_and_sp09_haynsworth": c5,
        "all_verified": True,
    }
    print(json.dumps(payload, indent=2, sort_keys=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
