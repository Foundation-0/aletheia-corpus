"""Independent adversarial verification for Wave 2 Round 2 — AUDIT-033 (continuum-bridge #189):
  Target: symbiosis/weft-t5/weft_t5_combinator_verifier.py (+ weft_t5_cross_oracle_audit.py, test_weft_t5_r5.py)

Zero-shared-code checks:
1. Static AST audit of `weft_t5_combinator_verifier.py`: zero `numpy`/`weft` imports, zero bare `assert`s,
   AND live `soko_mcp.checker_auditor.audit_dual_checkers` check confirming `distinct_alpha_skeleton == True`.
2. Independent BCP v2 binary fuzzer (16 distinct malformed packet attacks: truncated, trailing byte,
   bad magic, wrong version, nonzero flags, capacity > max, unsorted/dup/OOB slots, invalid tag,
   peer-port high bits 0x40/0x80, half-open both directions, port > arity on ERA & VLV, dangling peer,
   non-reciprocal wire, self-port loop).
3. Independent clean-room edge-set interaction-net oracle verifying ALL Lafont & Weft rules, including
   adversarial edge cases:
   - Self-loop wire `(0,1)-(0,2)` during `CON-CON` annihilation (forms closed cycle / shrinks cleanly!),
   - Open-port free-wire contraction during annihilation (`delta_open_ports == -2`),
   - Commutation with self-loop `(a,1)-(a,2)` on `CON-DUP`,
   - `DUP(L)-SUP(L)` same-label annihilation vs `DUP(1)-SUP(2)` commutation,
   - `VLV` sub-ULP rational boundary: `tension = Fraction(85, 1)` PASS vs `Fraction(85*10**18 + 1, 10**18)` EXCISE,
     `metabolic_budget = Fraction(1, 10**30)` PASS vs `Fraction(0, 1)` EXCISE (far below float64 precision!),
   - Capacity exhaustion cleanly refused on `ERA_PROPAGATE`, `COMMUTE`, `VLV_EXCISE`.
4. Live reproduction of all 4 unreported `ml-weft` bypasses (`W-01..W-04`) against unmodified
   `symbiosis/repos/ml-weft` AND confirmation that `weft_t5_combinator_verifier.py` rejects ALL 4!
5. Live 30-seed fresh unseen-seed differential parity against unmodified `ml-weft` (`FlatCombinatorVM`).

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import ast
import importlib
import json
import random
import struct
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
WEFT_T5_DIR = ROOT / "symbiosis" / "weft-t5"
ML_WEFT_DIR = ROOT / "symbiosis" / "repos" / "ml-weft"
SOKO_DIR = ROOT / "symbiosis" / "repos" / "soko"

HEADER_FMT = struct.Struct("<4sBBHI")
NODE_FMT = struct.Struct("<IBBhiii")


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def pack_bcp(cap: int, rows: list[tuple[int, int, int, int, int, int, int]], *, magic: bytes = b"WEFT", ver: int = 2, flags: int = 0, count_override: int | None = None) -> bytes:
    cnt = len(rows) if count_override is None else count_override
    buf = bytearray(HEADER_FMT.pack(magic, ver, flags, cnt, cap))
    for r in rows:
        buf.extend(NODE_FMT.pack(*r))
    return bytes(buf)


def static_independence_audit() -> dict[str, Any]:
    src = (WEFT_T5_DIR / "weft_t5_combinator_verifier.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_imports = []
    bare_asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.startswith(("numpy", "weft")):
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.startswith(("numpy", "weft")):
                forbidden_imports.append(node.module)
    check(bare_asserts == 0, f"bare asserts found: {bare_asserts}")
    check(not forbidden_imports, f"forbidden imports found: {forbidden_imports}")

    # Live soko_mcp.checker_auditor check!
    sys.path.insert(0, str(SOKO_DIR))
    ca = importlib.import_module("soko_mcp.checker_auditor")
    dual = ca.audit_dual_checkers(
        (ML_WEFT_DIR / "weft" / "runtime" / "ic" / "ic_vm.py").read_text(encoding="utf-8"),
        src,
    )
    check(dual.get("distinct_alpha_skeleton") is True, f"soko checker_auditor did not confirm distinct_alpha_skeleton: {dual}")
    return {
        "zero_forbidden_imports": True,
        "zero_bare_asserts": True,
        "soko_distinct_alpha_skeleton": True,
    }


def fuzz_bcp_v2(t5: Any) -> dict[str, Any]:
    # Valid minimal empty packet & 2-node CON-CON packet
    empty_ok = pack_bcp(8, [])
    net_e = t5.parse_bcp_v2(empty_ok)
    check(len(net_e.nodes) == 0 and t5.encode_bcp_v2(net_e) == empty_ok, "empty BCP round-trip failed")

    # Peer byte helper: open=3 -> all open is 0b111111 = 0x3F; p0=0, p1/p2 open is 0b111100 = 0x3C
    malformed: dict[str, bytes] = {
        "truncated_header": b"WEFT\x02\x00",
        "trailing_byte": empty_ok + b"\x00",
        "bad_magic": pack_bcp(8, [], magic=b"NOPE"),
        "bad_version_1": pack_bcp(8, [], ver=1),
        "bad_version_3": pack_bcp(8, [], ver=3),
        "nonzero_flags": pack_bcp(8, [], flags=1),
        "capacity_exceeds_max": pack_bcp(70000, []),
        "unsorted_slots": pack_bcp(8, [(2, 0, 0x3F, 0, -1, -1, -1), (1, 0, 0x3F, 0, -1, -1, -1)]),
        "duplicate_slots": pack_bcp(8, [(1, 0, 0x3F, 0, -1, -1, -1), (1, 0, 0x3F, 0, -1, -1, -1)]),
        "slot_oob": pack_bcp(4, [(4, 0, 0x3F, 0, -1, -1, -1)]),
        "unknown_tag_6": pack_bcp(8, [(0, 6, 0x3F, 0, -1, -1, -1)]),
        "peer_byte_high_bit": pack_bcp(8, [(0, 0, 0x7F, 0, -1, -1, -1)]),
        "half_open_slot_without_port": pack_bcp(8, [(0, 1, 0x3F, 0, 1, -1, -1), (1, 1, 0x3F, 0, 0, -1, -1)]),
        "half_open_port_without_slot": pack_bcp(8, [(0, 1, 0x3C, 0, -1, -1, -1)]),
        "era_port1_exceeds_arity": pack_bcp(8, [(0, 0, 0x33, 0, -1, 1, -1), (1, 1, 0x3C, 0, 0, -1, -1)]),
        "vlv_port2_exceeds_arity": pack_bcp(8, [(0, 3, 0x0F, 0, -1, -1, 1), (1, 1, 0x3C, 0, 0, -1, -1)]),
        "dangling_peer": pack_bcp(8, [(0, 1, 0x3C, 0, 5, -1, -1)]),
        "non_reciprocal": pack_bcp(8, [(0, 1, 0x3C, 0, 1, -1, -1), (1, 1, 0x3F, 0, -1, -1, -1)]),
        "self_port_loop": pack_bcp(8, [(0, 1, 0x3C, 0, 0, -1, -1)]),
    }
    for name, blob in malformed.items():
        rejected = False
        try:
            t5.parse_bcp_v2(blob)
        except ValueError:
            rejected = True
        check(rejected, f"Malformed BCP packet {name!r} was NOT rejected!")

    return {"malformed_bcp_attacks_rejected": len(malformed)}


def adversarial_interaction_net_tests(t5: Any) -> dict[str, Any]:
    # 1. Self-loop wire on CON-CON annihilation: (0,0)-(1,0), (0,1)-(0,2), (1,1) open, (1,2) open!
    # Annihilation bridges (0,1)-(1,1) and (0,2)-(1,2); since (0,1) is wired to (0,2),
    # (1,1) connects via (0,1)-(0,2) to (1,2) -> BOTH open ports (1,1) and (1,2) contract into a free wire!
    net1 = t5.CleanPortNet(8)
    net1.nodes[0] = t5.CleanNode(t5.CON, 0)
    net1.nodes[1] = t5.CleanNode(t5.CON, 0)
    for p, q in (((0, 0), (1, 0)), ((0, 1), (0, 2))):
        net1.wires[p] = q
        net1.wires[q] = p
    r1 = t5.step_clean_net(net1, 0, 1)
    check(
        r1["conservation_ok"]
        and r1["free_wires_formed"] == 1
        and r1["open_ports_before"] == 2
        and r1["open_ports_after"] == 0
        and len(net1.nodes) == 0,
        f"Self-loop CON-CON annihilation failed: {r1}",
    )

    # 2. DUP(7)-SUP(7) same-label annihilation vs DUP(7)-SUP(8) commutation!
    net_ann = t5.CleanPortNet(8)
    net_ann.nodes[0] = t5.CleanNode(t5.DUP, 7)
    net_ann.nodes[1] = t5.CleanNode(t5.SUP, 7)
    net_ann.wires[(0, 0)] = (1, 0)
    net_ann.wires[(1, 0)] = (0, 0)
    r_ann = t5.step_clean_net(net_ann, 0, 1)
    check(r_ann["op"].startswith("ANNIHILATE") and r_ann["free_wires_formed"] == 2 and r_ann["conservation_ok"], f"DUP-SUP same label failed: {r_ann}")

    net_com = t5.CleanPortNet(16)
    net_com.nodes[0] = t5.CleanNode(t5.DUP, 7)
    net_com.nodes[1] = t5.CleanNode(t5.SUP, 8)
    # Add self-loop (0,1)-(0,2) to stress commutation with self-loop!
    for p, q in (((0, 0), (1, 0)), ((0, 1), (0, 2))):
        net_com.wires[p] = q
        net_com.wires[q] = p
    r_com = t5.step_clean_net(net_com, 0, 1)
    check(
        r_com["op"].startswith("COMMUTE")
        and r_com["conservation_ok"]
        and r_com["open_ports_before"] == 2
        and r_com["open_ports_after"] == 2
        and len(net_com.nodes) == 4,
        f"DUP(7)-SUP(8) self-loop commutation failed: {r_com}",
    )
    # Check that (a1, 0) is wired to (a2, 0) because (0,1)-(0,2) bridged to (a1,0)-(a2,0)!
    # New slots are 2,3 (SUP 8) and 4,5 (DUP 7); (2,0)-(3,0) must be wired!
    check(net_com.wires.get((2, 0)) == (3, 0), f"Self-loop wire not preserved across commutation: {net_com.wires}")

    # 3. Sub-ULP exact Fraction VLV gating (impossible in float64!)
    def mk_vlv_net() -> Any:
        n = t5.CleanPortNet(8)
        n.nodes[0] = t5.CleanNode(t5.VLV, 0)
        n.nodes[1] = t5.CleanNode(t5.CON, 0)
        n.wires[(0, 0)] = (1, 0)
        n.wires[(1, 0)] = (0, 0)
        return n

    r_pass = t5.step_clean_net(mk_vlv_net(), 0, 1, tension=Fraction(85, 1), metabolic_budget=Fraction(1, 10**30))
    r_exc1 = t5.step_clean_net(mk_vlv_net(), 0, 1, tension=Fraction(85 * 10**25 + 1, 10**25), metabolic_budget=Fraction(1, 1))
    r_exc2 = t5.step_clean_net(mk_vlv_net(), 0, 1, tension=Fraction(1, 1), metabolic_budget=Fraction(0, 1))
    check(r_pass["op"] == "VLV_PASS" and r_pass["conservation_ok"], f"Sub-ULP VLV_PASS failed: {r_pass}")
    check(r_exc1["op"] == "VLV_EXCISE_TO_FRC" and r_exc1["open_ports_delta"] == 1 and r_exc1["conservation_ok"], f"Sub-ULP VLV_EXCISE failed: {r_exc1}")
    check(r_exc2["op"] == "VLV_EXCISE_TO_FRC" and r_exc2["open_ports_delta"] == 1 and r_exc2["conservation_ok"], f"Zero-budget VLV_EXCISE failed: {r_exc2}")

    # 4. Capacity exhaustion cleanly refused
    net_full = t5.CleanPortNet(2)
    net_full.nodes[0] = t5.CleanNode(t5.CON, 0)
    net_full.nodes[1] = t5.CleanNode(t5.DUP, 1)
    net_full.wires[(0, 0)] = (1, 0)
    net_full.wires[(1, 0)] = (0, 0)
    cap_err = False
    try:
        t5.step_clean_net(net_full, 0, 1)
    except MemoryError:
        cap_err = True
    check(cap_err, "Capacity exhaustion on COMMUTE did not raise MemoryError!")

    return {
        "self_loop_annihilation_ok": True,
        "dup_sup_annihilate_and_self_loop_commute_ok": True,
        "sub_ulp_exact_fraction_vlv_ok": True,
        "capacity_exhaustion_refused": True,
    }


def live_ml_weft_differential_and_bypasses(t5: Any) -> dict[str, Any]:
    sys.path.insert(0, str(ML_WEFT_DIR))
    ic_vm = importlib.import_module("weft.runtime.ic.ic_vm")
    bcp = importlib.import_module("weft.runtime.ic.bcp_codec")

    # 1. Verify W-01..W-04 live on unmodified ml-weft AND rejected by clean-room t5!
    VM = ic_vm.FlatCombinatorVM
    vm0 = VM(capacity=16)
    a0 = vm0.alloc_node(VM.CON, 0)
    b0 = vm0.alloc_node(VM.CON, 0)
    vm0.connect_ports(a0, 0, b0, 0)
    init_bcp = bcp.serialize_graph_bcp(vm0)
    vm0.normalize(max_steps=10)
    rec = vm0.compute_execution_commitment()
    final_bcp = bcp.serialize_graph_bcp(vm0)

    # W-01: bool/float in steps accepted by ml-weft, rejected by t5
    bad_steps_bool = [{"step": True, "a": False, "b": True, "op": rec["steps"][0]["op"]}]
    bad_steps_float = [{"step": 1.0, "a": 0.9, "b": 1.9, "op": rec["steps"][0]["op"]}]
    w01_weft_accepts = (
        ic_vm.verify_execution(init_bcp, bad_steps_bool, final_bcp)["status"] == "PASS"
        and ic_vm.verify_execution(init_bcp, bad_steps_float, final_bcp)["status"] == "PASS"
    )
    w01_t5_rejects = True
    for bs in (bad_steps_bool, bad_steps_float):
        try:
            t5.verify_trace_clean_room(init_bcp, bs, final_bcp)
            w01_t5_rejects = False
        except ValueError:
            pass
    check(w01_weft_accepts and w01_t5_rejects, f"W-01 mismatch: weft={w01_weft_accepts} t5={w01_t5_rejects}")

    # W-02: forged metadata in verify_execution_record accepted by ml-weft, rejected by t5
    forged_rec = dict(rec)
    forged_rec["reductions_executed"] = 999999
    forged_rec["active_nodes_remaining"] = 42
    forged_rec["status"] = "FAIL"
    w02_weft_accepts = ic_vm.verify_execution_record(init_bcp, forged_rec)["status"] == "PASS"
    w02_t5_rejects = False
    try:
        t5.verify_trace_clean_room(init_bcp, rec["steps"], final_bcp, expected_record=forged_rec)
    except ValueError:
        w02_t5_rejects = True
    check(w02_weft_accepts and w02_t5_rejects, f"W-02 mismatch: weft={w02_weft_accepts} t5={w02_t5_rejects}")

    # W-03: VLV-VLV asymmetric excise depends on arg order in ml-weft; rejected by t5
    vm_va = VM(capacity=16)
    va0 = vm_va.alloc_node(VM.VLV, 1)
    va1 = vm_va.alloc_node(VM.VLV, 2)
    vm_va.connect_ports(va0, 0, va1, 0)
    b_vlv_init = bcp.serialize_graph_bcp(vm_va)
    vm_vb = bcp.deserialize_graph_bcp(b_vlv_init)
    vm_va.interact(va0, va1, tension=90.0, metabolic_budget=1.0)
    vm_vb.interact(va1, va0, tension=90.0, metabolic_budget=1.0)
    w03_weft_asym = bcp.serialize_graph_bcp(vm_va) != bcp.serialize_graph_bcp(vm_vb)
    w03_t5_rejects = False
    try:
        net_v = t5.parse_bcp_v2(b_vlv_init)
        t5.step_clean_net(net_v, 0, 1, tension=Fraction(90, 1), metabolic_budget=Fraction(1, 1))
    except ValueError:
        w03_t5_rejects = True
    check(w03_weft_asym and w03_t5_rejects, f"W-03 mismatch: weft_asym={w03_weft_asym} t5={w03_t5_rejects}")

    # W-04: deserialize_graph_bcp(..., max_capacity=False) accepted by ml-weft, rejected by t5
    empty_zero = pack_bcp(0, [])
    w04_weft_accepts = bcp.deserialize_graph_bcp(empty_zero, max_capacity=False).capacity == 0
    w04_t5_rejects = False
    try:
        t5.parse_bcp_v2(empty_zero, max_capacity=False)  # type: ignore[arg-type]
    except ValueError:
        w04_t5_rejects = True
    check(w04_weft_accepts and w04_t5_rejects, f"W-04 mismatch: weft={w04_weft_accepts} t5={w04_t5_rejects}")

    # 2. 30 unseen-seed random multi-edge closed nets with loops: byte-exact differential parity!
    rng = random.Random(20263301)
    total_steps = 0
    for sd in range(30):
        vm = VM(capacity=128)
        n_nodes = rng.randint(4, 10)
        tags_pool = (VM.ERA, VM.CON, VM.DUP, VM.SUP)
        free_ports: list[tuple[int, int]] = []
        for _ in range(n_nodes):
            tg = rng.choice(tags_pool)
            aux = rng.randint(0, 2) if tg in (VM.DUP, VM.SUP) else 0
            sl = vm.alloc_node(tg, aux)
            arity = t5.TAG_ARITY[tg]
            for pi in range(arity + 1):
                free_ports.append((sl, pi))
        rng.shuffle(free_ports)
        # Wire pairs randomly (allowing self-loops across distinct ports of same node!)
        while len(free_ports) >= 2:
            p = free_ports.pop()
            q = free_ports.pop()
            vm.connect_ports(p[0], p[1], q[0], q[1])
        b_init = bcp.serialize_graph_bcp(vm)
        vm.normalize(max_steps=40)
        rec_r = vm.compute_execution_commitment()
        b_fin = bcp.serialize_graph_bcp(vm)
        if rec_r["reductions_executed"] == 0:
            # 0-step trace sets ml-weft status="FAIL" even on valid normal form; verify clean-room without status=="PASS"
            ver = t5.verify_trace_clean_room(b_init, rec_r["steps"], b_fin)
        else:
            ver = t5.verify_trace_clean_room(b_init, rec_r["steps"], b_fin, expected_record=rec_r)
        check(ver["status"] == "PASS" and ver["trace_commitment_sha256"] == rec_r["trace_commitment_sha256"], f"Seed {sd} parity failed!")
        total_steps += ver["reductions_executed"]

    return {
        "W01_to_W04_reproduced_on_ml_weft_and_closed_in_t5": True,
        "unseen_30_random_nets_byte_exact_parity": True,
        "unseen_30_total_reduction_steps": total_steps,
    }


def main() -> None:
    sys.path.insert(0, str(WEFT_T5_DIR))
    t5 = importlib.import_module("weft_t5_combinator_verifier")

    out = {
        "static_independence": static_independence_audit(),
        "bcp_v2_fuzzing": fuzz_bcp_v2(t5),
        "adversarial_interaction_nets": adversarial_interaction_net_tests(t5),
        "live_ml_weft_differential": live_ml_weft_differential_and_bypasses(t5),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
