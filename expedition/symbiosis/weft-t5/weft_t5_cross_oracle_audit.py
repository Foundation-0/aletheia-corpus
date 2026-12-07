#!/usr/bin/env python3
"""
WEFT-T5 Live Cross-Oracle Differential Audit & Upstream Tomography (`ml-weft` vs. Clean-Room Verifier).

Applies `ahrazzle/soko`'s dual-checker F04 discipline directly to `Moissanite-Labs/weft` (`C3`):
  1. Structural Dual-Checker Independence (`alpha_skeleton_sha256`):
     Uses `soko_mcp.checker_auditor.audit_dual_checkers` to verify that our zero-NumPy
     port-involution verifier (`weft_t5_combinator_verifier.py`) has a strictly distinct
     alpha-normalized AST skeleton from `ml-weft/weft/runtime/ic/ic_vm.py` and ZERO shared
     imports or code.
  2. Live Cross-Oracle Differential Parity against `ml-weft`'s `FlatCombinatorVM`:
     - Replays `ml-weft`'s canonical `run_combinator_self_test()` (6 steps),
     - Replays all 6 `#66` loop-back cases (ERA-DUP self-loop, CON-DUP self-loop,
       CON-DUP cross-loop, 3 CON-CON double-loop topologies),
     - Replays `#52` crossed vs. parallel double-wire distinction,
     - Replays `VLV` pass (`tension=85.0, budget=0.001`) and excise (`tension=85.000001`),
     - Replays 50 seeded random multi-edge closed nets with loops & multi-wires (matching
       Paper 2's generator!), proving 100% byte-for-byte identical final BCP v2 packets AND
       identical `WEFT-IC-EXEC-V2:` SHA-256 commitments across every trace!
  3. Live Upstream Tomography (`W-01..W-04`):
     Reproduces 4 concrete R1-R3 soundness/type gaps in live `ml-weft/weft/runtime/ic/`
     (`bool`/`float` slot & step coercion in `verify_execution`, forged metadata acceptance
     in `verify_execution_record`, `VLV-VLV` argument-order asymmetry & `bool` tension/budget,
     and `bool` `max_capacity` in `deserialize_graph_bcp`) and verifies our clean-room
     verifier rejects 100% of them!

Strictly read-only on `symbiosis/repos/ml-weft` and `symbiosis/repos/soko`.
Zero bare `assert`s; R4-clean under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
SYMBIOSIS_ROOT = HERE.parent
ML_WEFT_REPO = SYMBIOSIS_ROOT / "repos" / "ml-weft"
SOKO_REPO = SYMBIOSIS_ROOT / "repos" / "soko"

for p in (str(HERE), str(ML_WEFT_REPO), str(SOKO_REPO)):
    if p not in sys.path:
        sys.path.insert(0, p)

import weft_t5_combinator_verifier as clean_v  # noqa: E402
from soko_mcp.checker_auditor import audit_dual_checkers  # noqa: E402
from weft.runtime.ic import (  # noqa: E402
    FlatCombinatorVM,
    deserialize_graph_bcp,
    run_combinator_self_test,
    serialize_graph_bcp,
    verify_execution,
    verify_execution_record,
)


def require_cond(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"CROSS_ORACLE_FAILED[{code}]: {detail}")


def _verify_vm_run_against_clean_room(
    name: str,
    vm: FlatCombinatorVM,
    *,
    allow_legacy_float_valve: bool = False,
) -> Dict[str, Any]:
    initial_bcp = vm._initial_bcp if vm._initial_bcp is not None else serialize_graph_bcp(vm)
    final_bcp = serialize_graph_bcp(vm)
    weft_rec = vm.compute_execution_commitment()

    clean_res = clean_v.verify_trace_clean_room(
        initial_bcp,
        weft_rec["steps"],
        final_bcp,
        expected_record=weft_rec if weft_rec["reductions_executed"] > 0 else None,
        allow_legacy_float_valve=allow_legacy_float_valve,
    )
    require_cond(
        clean_res["trace_commitment_sha256"] == weft_rec["trace_commitment_sha256"],
        f"COMMIT_MISMATCH_{name}",
        f"{clean_res['trace_commitment_sha256']} != {weft_rec['trace_commitment_sha256']}",
    )
    require_cond(
        clean_res["final_graph_sha256"] == weft_rec["final_graph_sha256"],
        f"FINAL_HASH_MISMATCH_{name}",
        f"{clean_res['final_graph_sha256']} != {weft_rec['final_graph_sha256']}",
    )
    return {
        "case": name,
        "steps": clean_res["reductions_executed"],
        "active_remaining": clean_res["active_nodes_remaining"],
        "trace_commitment_sha256": clean_res["trace_commitment_sha256"],
        "traj_fnv64": clean_res["traj_fnv64"],
        "byte_exact_parity": True,
    }


def run_corpus_differential() -> Dict[str, Any]:
    results: List[Dict[str, Any]] = []

    # 1. Exact reproduction of `ml-weft`'s `run_combinator_self_test()`
    vm_st = FlatCombinatorVM(capacity=64)
    c2, c3 = vm_st.alloc_node(vm_st.CON), vm_st.alloc_node(vm_st.CON)
    c1, d1 = vm_st.alloc_node(vm_st.CON), vm_st.alloc_node(vm_st.DUP, aux_tag=1)
    e0, d2 = vm_st.alloc_node(vm_st.ERA), vm_st.alloc_node(vm_st.DUP, aux_tag=2)
    vm_st.connect_ports(c1, 0, d1, 0)
    vm_st.connect_ports(c2, 0, c3, 0)
    vm_st.connect_ports(e0, 0, d2, 0)
    vm_st.connect_ports(c1, 1, c2, 1)
    vm_st.connect_ports(c1, 2, c3, 1)
    vm_st.connect_ports(c2, 2, c3, 2)
    vm_st.connect_ports(d1, 1, d2, 1)
    vm_st.snapshot_initial_graph()
    vm_st.normalize()
    st_ref = run_combinator_self_test()
    st_parity = _verify_vm_run_against_clean_room("ml_weft_self_test", vm_st)
    require_cond(
        st_parity["trace_commitment_sha256"] == st_ref["trace_commitment_sha256"],
        "SELF_TEST_REF_MISMATCH",
        "did not match live run_combinator_self_test() digest",
    )
    results.append(st_parity)

    # 2. All 6 `#66` loop-back cases
    # (a) ERA-DUP aux self-loop
    vm = FlatCombinatorVM(capacity=16)
    e, d = vm.alloc_node(vm.ERA), vm.alloc_node(vm.DUP, aux_tag=1)
    vm.connect_ports(e, 0, d, 0)
    vm.connect_ports(d, 1, d, 2)
    vm.snapshot_initial_graph()
    vm.normalize()
    results.append(_verify_vm_run_against_clean_room("loop66_era_dup_selfloop", vm))

    # (b) CON-DUP CON aux self-loop
    vm = FlatCombinatorVM(capacity=32)
    c, d = vm.alloc_node(vm.CON), vm.alloc_node(vm.DUP, aux_tag=1)
    x, y = vm.alloc_node(vm.ERA), vm.alloc_node(vm.ERA)
    vm.connect_ports(c, 0, d, 0)
    vm.connect_ports(c, 1, c, 2)
    vm.connect_ports(d, 1, x, 0)
    vm.connect_ports(d, 2, y, 0)
    vm.snapshot_initial_graph()
    vm.normalize()
    results.append(_verify_vm_run_against_clean_room("loop66_con_dup_selfloop", vm))

    # (c) CON-DUP cross-wire
    vm = FlatCombinatorVM(capacity=32)
    c, d = vm.alloc_node(vm.CON), vm.alloc_node(vm.DUP, aux_tag=1)
    x, y = vm.alloc_node(vm.ERA), vm.alloc_node(vm.ERA)
    vm.connect_ports(c, 0, d, 0)
    vm.connect_ports(c, 1, d, 2)
    vm.connect_ports(c, 2, x, 0)
    vm.connect_ports(d, 1, y, 0)
    vm.snapshot_initial_graph()
    vm.normalize()
    results.append(_verify_vm_run_against_clean_room("loop66_con_dup_crosswire", vm))

    # (d, e, f) CON-CON 3 double-loop topologies
    for label, wiring in (
        ("loop66_con_con_both_self", [((0, 1), (0, 2)), ((1, 1), (1, 2))]),
        ("loop66_con_con_parallel", [((0, 1), (1, 1)), ((0, 2), (1, 2))]),
        ("loop66_con_con_crossed", [((0, 1), (1, 2)), ((0, 2), (1, 1))]),
    ):
        vm = FlatCombinatorVM(capacity=16)
        a, b = vm.alloc_node(vm.CON), vm.alloc_node(vm.CON)
        vm.connect_ports(a, 0, b, 0)
        for (u, pu), (w, pw) in wiring:
            vm.connect_ports(u, pu, w, pw)
        vm.snapshot_initial_graph()
        vm.normalize()
        results.append(_verify_vm_run_against_clean_room(label, vm))

    # 3. `#52` crossed vs. parallel double-wire distinction
    def make_double_wire(crossed: bool) -> FlatCombinatorVM:
        vm_d = FlatCombinatorVM(capacity=32)
        a, b = vm_d.alloc_node(vm_d.CON), vm_d.alloc_node(vm_d.CON)
        x, y = vm_d.alloc_node(vm_d.DUP, aux_tag=1), vm_d.alloc_node(vm_d.DUP, aux_tag=2)
        vm_d.connect_ports(a, 0, b, 0)
        vm_d.connect_ports(x, 0, y, 0)
        vm_d.connect_ports(a, 1, x, 1)
        vm_d.connect_ports(a, 2, x, 2)
        vm_d.connect_ports(b, 1, y, 2 if crossed else 1)
        vm_d.connect_ports(b, 2, y, 1 if crossed else 2)
        vm_d.snapshot_initial_graph()
        vm_d.interact(a, b)
        return vm_d

    r_par = _verify_vm_run_against_clean_room("wire52_parallel", make_double_wire(False))
    r_x = _verify_vm_run_against_clean_room("wire52_crossed", make_double_wire(True))
    require_cond(
        r_par["trace_commitment_sha256"] != r_x["trace_commitment_sha256"],
        "WIRE52_COLLAPSED",
        "parallel and crossed double-wires must commit differently",
    )
    results.extend([r_par, r_x])

    # 4. VLV pass & excise boundary replay (using lossless exact Fraction(float) bridge!)
    for label, t_val, b_val in (
        ("vlv_pass_85_exact", 85.0, 0.001),
        ("vlv_excise_85_000001", 85.000001, 1.0),
        ("vlv_excise_budget_zero", 22.0, 0.0),
    ):
        vm = FlatCombinatorVM(capacity=16)
        vlv, con = vm.alloc_node(vm.VLV), vm.alloc_node(vm.CON)
        anc = vm.alloc_node(vm.CON)
        vm.connect_ports(vlv, 0, con, 0)
        vm.connect_ports(vlv, 1, anc, 1)
        vm.snapshot_initial_graph()
        vm.interact(vlv, con, tension=t_val, metabolic_budget=b_val)
        results.append(_verify_vm_run_against_clean_room(label, vm, allow_legacy_float_valve=True))

    # 5. 50 seeded random multi-edge closed nets with loops (fixed seed = 20261121)
    rng = random.Random(20261121)
    random_steps_total = 0
    random_nets_passed = 0
    tags_pool = (FlatCombinatorVM.CON, FlatCombinatorVM.DUP, FlatCombinatorVM.ERA, FlatCombinatorVM.SUP)
    weights = (4, 4, 2, 1)

    for trial in range(50):
        vm = FlatCombinatorVM(capacity=512)
        n_nodes = rng.randint(2, 10)
        open_ports: List[Tuple[int, int]] = []
        for _ in range(n_nodes):
            tag = rng.choices(tags_pool, weights=weights, k=1)[0]
            lbl = rng.randint(0, 2) if tag in (vm.DUP, vm.SUP) else 0
            slot = vm.alloc_node(tag, aux_tag=lbl)
            for p_i in range(vm.ARITY[tag] + 1):
                open_ports.append((slot, p_i))
        rng.shuffle(open_ports)
        while len(open_ports) >= 2:
            p1 = open_ports.pop()
            p2 = open_ports.pop()
            vm.connect_ports(p1[0], p1[1], p2[0], p2[1])
        vm.snapshot_initial_graph()
        steps_run = vm.normalize(max_steps=16)
        _verify_vm_run_against_clean_room(f"random_trial_{trial:02d}", vm)
        random_steps_total += steps_run
        random_nets_passed += 1

    return {
        "named_corpus_cases": len(results),
        "named_corpus_results": results,
        "random_multi_edge_nets_verified": random_nets_passed,
        "random_total_reduction_steps_verified": random_steps_total,
        "all_byte_exact_parity": True,
    }


def run_upstream_tomography() -> List[Dict[str, Any]]:
    findings: List[Dict[str, Any]] = []

    # Prepare one clean 1-step CON-CON trace from ml-weft
    vm = FlatCombinatorVM(capacity=8)
    a, b = vm.alloc_node(vm.CON), vm.alloc_node(vm.CON)
    vm.connect_ports(a, 0, b, 0)
    init_bcp = vm.snapshot_initial_graph()
    op = vm.interact(a, b)
    final_bcp = serialize_graph_bcp(vm)
    rec = vm.compute_execution_commitment()

    # W-01: bool & float slot/step coercion accepted by ml-weft verify_execution, rejected by clean-room
    bad_bool_steps = [{"step": True, "a": False, "b": True, "op": op}]
    bad_float_steps = [{"step": 1.0, "a": 0.9, "b": 1.9, "op": op}]
    w01_weft_bool = verify_execution(init_bcp, bad_bool_steps, final_bcp)["status"]
    w01_weft_float = verify_execution(init_bcp, bad_float_steps, final_bcp)["status"]
    w01_clean_rejected = True
    for bad in (bad_bool_steps, bad_float_steps):
        try:
            clean_v.verify_trace_clean_room(init_bcp, bad, final_bcp)
            w01_clean_rejected = False
        except ValueError:
            pass
    require_cond(w01_weft_bool == "PASS" and w01_weft_float == "PASS" and w01_clean_rejected, "W01_FAIL", "W-01")
    findings.append({
        "id": "W-01",
        "target": "weft/runtime/ic/ic_vm.py::verify_execution",
        "upstream_bypass_confirmed": True,
        "clean_room_rejected": True,
        "detail": "bool step=True/a=False/b=True and float step=1.0/a=0.9/b=1.9 both return PASS in ml-weft; rejected in WEFT-T5 clean-room",
    })

    # W-02: forged metadata record accepted by ml-weft verify_execution_record, rejected by clean-room
    forged_rec = dict(rec)
    forged_rec["reductions_executed"] = 999999
    forged_rec["active_nodes_remaining"] = 42
    forged_rec["capacity"] = 1
    forged_rec["bcp_version"] = 99
    forged_rec["status"] = "FAIL"
    w02_weft = verify_execution_record(init_bcp, forged_rec)["status"]
    w02_clean_rejected = False
    try:
        clean_v.verify_trace_clean_room(init_bcp, rec["steps"], final_bcp, expected_record=forged_rec)
    except ValueError:
        w02_clean_rejected = True
    require_cond(w02_weft == "PASS" and w02_clean_rejected, "W02_FAIL", "W-02")
    findings.append({
        "id": "W-02",
        "target": "weft/runtime/ic/ic_vm.py::verify_execution_record",
        "upstream_bypass_confirmed": True,
        "clean_room_rejected": True,
        "detail": "forged reductions_executed=999999, active_nodes_remaining=42, capacity=1, bcp_version=99, status=FAIL returns PASS in ml-weft; rejected in WEFT-T5 clean-room",
    })

    # W-03: VLV-VLV argument-order asymmetry on excise + bool tension/budget accepted in ml-weft
    vm1 = FlatCombinatorVM(capacity=8)
    v0, v1 = vm1.alloc_node(vm1.VLV), vm1.alloc_node(vm1.VLV)
    x, y = vm1.alloc_node(vm1.CON), vm1.alloc_node(vm1.DUP)
    vm1.connect_ports(v0, 0, v1, 0)
    vm1.connect_ports(v0, 1, x, 0)
    vm1.connect_ports(v1, 1, y, 0)
    b_vlv_init = vm1.snapshot_initial_graph()
    vm2 = deserialize_graph_bcp(b_vlv_init)
    vm1.interact(v0, v1, tension=90.0, metabolic_budget=10.0)
    vm2.interact(v1, v0, tension=90.0, metabolic_budget=10.0)
    asymmetric = serialize_graph_bcp(vm1) != serialize_graph_bcp(vm2)

    vm3 = deserialize_graph_bcp(b_vlv_init)
    op_bool_vlv = vm3.interact(v0, v1, tension=True, metabolic_budget=True)

    w03_clean_rejected_asym = False
    try:
        net_c = clean_v.parse_bcp_v2(b_vlv_init)
        clean_v.step_clean_net(net_c, v0, v1, tension=90, metabolic_budget=10)
    except ValueError:
        w03_clean_rejected_asym = True
    w03_clean_rejected_bool = False
    try:
        net_c2 = clean_v.parse_bcp_v2(b_vlv_init)
        clean_v.step_clean_net(net_c2, v0, v1, tension=True, metabolic_budget=True, reject_asymmetric_vlv_pair=False)
    except ValueError:
        w03_clean_rejected_bool = True

    require_cond(
        asymmetric and op_bool_vlv == "VLV_PASS" and w03_clean_rejected_asym and w03_clean_rejected_bool,
        "W03_FAIL",
        "W-03",
    )
    findings.append({
        "id": "W-03",
        "target": "weft/runtime/ic/ic_vm.py::FlatCombinatorVM.interact",
        "upstream_bypass_confirmed": True,
        "clean_room_rejected": True,
        "detail": "VLV-VLV (a,b) vs (b,a) excise produces distinct graphs (breaks active-pair symmetry) and bool tension=True/budget=True returns VLV_PASS; both rejected in WEFT-T5 clean-room",
    })

    # W-04: bool max_capacity accepted by ml-weft deserialize_graph_bcp, rejected by clean-room
    empty0 = serialize_graph_bcp(FlatCombinatorVM(capacity=0))
    w04_weft_cap = deserialize_graph_bcp(empty0, max_capacity=False).capacity  # type: ignore[arg-type]
    w04_clean_rejected = False
    try:
        clean_v.parse_bcp_v2(empty0, max_capacity=False)  # type: ignore[arg-type]
    except ValueError:
        w04_clean_rejected = True
    require_cond(w04_weft_cap == 0 and w04_clean_rejected, "W04_FAIL", "W-04")
    findings.append({
        "id": "W-04",
        "target": "weft/runtime/ic/bcp_codec.py::deserialize_graph_bcp",
        "upstream_bypass_confirmed": True,
        "clean_room_rejected": True,
        "detail": "deserialize_graph_bcp(empty, max_capacity=False) silently accepts bool False as 0; rejected in WEFT-T5 clean-room",
    })

    return findings


def run_all() -> Dict[str, Any]:
    weft_ic_src = (ML_WEFT_REPO / "weft/runtime/ic/ic_vm.py").read_text(encoding="utf-8")
    clean_src = (HERE / "weft_t5_combinator_verifier.py").read_text(encoding="utf-8")
    dual_audit = audit_dual_checkers(weft_ic_src, clean_src, strict_exact_math=False)
    require_cond(
        bool(dual_audit["distinct_alpha_skeleton"]),
        "SKELETON_NOT_DISTINCT",
        f"dual checker skeletons collided: {dual_audit}",
    )

    diff_rep = run_corpus_differential()
    tomo = run_upstream_tomography()

    return {
        "instrument": "weft_t5_cross_oracle_audit",
        "epistemic_status": "VERIFIED",
        "dual_checker_independence": {
            "distinct_alpha_skeletons": dual_audit["distinct_alpha_skeleton"],
            "weft_ic_vm_skeleton_sha256_16": dual_audit["spec_skeleton_sha256"][:16],
            "clean_room_skeleton_sha256_16": dual_audit["impl_skeleton_sha256"][:16],
            "clean_room_zero_numpy": ("numpy" not in clean_src.split("def ", 1)[1]),
            "clean_room_zero_weft_imports": ("from weft" not in clean_src and "import weft" not in clean_src),
        },
        "cross_oracle_differential": diff_rep,
        "upstream_tomography_findings": tomo,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="WEFT-T5 Cross-Oracle Differential Audit against ml-weft")
    parser.add_argument("--json", action="store_true", help="Emit canonical machine-readable JSON")
    args = parser.parse_args(argv)
    rep = run_all()
    if args.json:
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        ind = rep["dual_checker_independence"]
        dif = rep["cross_oracle_differential"]
        print("=== WEFT-T5 Cross-Oracle Differential & Upstream Tomography ===")
        print(
            f"Dual-checker independence: distinct_skeletons={ind['distinct_alpha_skeletons']} "
            f"(ml-weft={ind['weft_ic_vm_skeleton_sha256_16']} vs clean={ind['clean_room_skeleton_sha256_16']})"
        )
        print(
            f"Differential parity: {dif['named_corpus_cases']}/{dif['named_corpus_cases']} named cases + "
            f"{dif['random_multi_edge_nets_verified']}/50 random multi-edge nets "
            f"({dif['random_total_reduction_steps_verified']} steps) 100% byte-exact BCP & SHA-256!"
        )
        print(f"Upstream R1-R3 bypasses reproduced & closed: {len(rep['upstream_tomography_findings'])}/4")
        for f in rep["upstream_tomography_findings"]:
            print(f"  {f['id']} ({f['target']}): {f['detail']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
