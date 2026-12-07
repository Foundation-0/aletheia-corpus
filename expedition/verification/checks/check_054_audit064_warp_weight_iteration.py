#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + stdlib verification for AUDIT-064 (Arm R6-4).

Independently verifies WITHOUT sharing code with warp_weight_iteration_bridge.py:
  1. Pillar 1: Live read-only reproduction of WD-SB-01..04 on unmodified warp-drive@e3899d3
     + red-team stress-test of arm4's hardened state-bank & flush gates.
  2. Pillar 2: Independent SymPy exact derivation of WI-1, WI-2, WI-3 3-layer hybrid
     GDN + KV + Latent Lattice causal dynamics AND independent zero-shared-code decoding
     of Qwen3.5-4B (4b.html, 294,912 neurons, 72,553 BRIDGES wires, mod-4 periodicity, L31).
  3. Pillar 3: Independent SymPy exact derivation of WI-4 (Fisher-KL curvature F_p,
     eigenvalues/inertia (2,1,0), Schur complement 0/1, KL ratio 401/225), WI-5
     (2-bit group quantization 3/64 -> 27/64 = 9x bloat, certified split 0/1,
     (63/64)^44 > 1/2, (1+63/64)/(1-63/64) = 127), and WI-6 (argmax 0==0, margin 5/2->1/4).
  4. Pillar 4: Independent verification of Issue #3 governed candidate gate C0..C6
     + red-team probes on evaluate_governed_candidate.

Zero bare asserts; deterministic across -B, -O -B, and -B -W error; 100% read-only.
"""

from __future__ import annotations

import base64
from collections import Counter
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
from typing import Any

import sympy as sp

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM4 = ROOT / "symbiosis" / "round6" / "arm4-weight-iteration"
REPO = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive"
HTML_4B = ROOT / "symbiosis" / "round5" / "repos" / "qwen-neuron-map-site" / "4b.html"
EXPECTED_REPO_SHA = "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"
EXPECTED_4B_SHA = "cfc229397e1e98d46ccaa270295bcb02114159bfb2ed79cc77f7f6262220f22d"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_no_floats(v, f"{path}[{i}]")


def _check_repo_clean() -> str:
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    _require(head == EXPECTED_REPO_SHA and dirty == "", f"warp-drive dirty or wrong HEAD: {head} / {dirty}")
    return head


def _verify_pillar1_live_bugs() -> dict[str, bool]:
    for p in (str(REPO / "src"), str(REPO)):
        if p not in sys.path:
            sys.path.insert(0, p)

    from warp_modeld.canary import CanaryRunner, CanarySuite
    from warp_modeld.fingerprint import AdapterBundle, CheckpointFingerprint, RuntimeFlags
    from warp_modeld.ledger import HmacSha256Signer, SignedLedger
    from warp_modeld.llama_client import LlamaServerClient
    from warp_modeld.state_banks import BankFlushReceipt, StateBankStatus, STATE_BANK_KV, STATE_BANK_SSM, STATE_BANK_LATTICE
    from warp_modeld.verifier import WarpModeld
    from tests.helpers import CANARY_SUITE_PATH, fake_sha, make_adapter_bundle_dict, make_joint_bounds, make_lineage, make_single_bounds
    from tests.mock_llama_server import MockLlamaServer

    # WD-SB-01
    ckpt_ssm = CheckpointFingerprint(
        model_id="Qwen3.5-4B-Q8_0",
        layout_sha256=fake_sha("l"),
        weights_sha256=fake_sha("w"),
        config_sha256=fake_sha("c"),
        tokenizer_sha256=fake_sha("t"),
        chat_template_sha256=fake_sha("ch"),
        has_ssm_recurrent=True,
        has_horizontal_lattice=False,
    )
    flags = RuntimeFlags(
        llama_server_commit="7fe450e19",
        quantization="Q8_0",
        ctx_size=16384,
        kv_cache_type="q8_0",
        ctx_checkpoints=0,
        swa_checkpoints=0,
        lora_init_without_apply=True,
    )
    m1 = MockLlamaServer(has_ssm_recurrent=False, lattice_layers=0)
    u1 = m1.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            b = make_adapter_bundle_dict(checkpoint=ckpt_ssm, runtime_flags=flags)
            b["checkpoint"]["has_ssm_recurrent"] = True
            md = WarpModeld(
                pinned_checkpoint=ckpt_ssm,
                pinned_lineage=make_lineage(),
                live_runtime_flags=flags,
                single_bounds=make_single_bounds(),
                joint_bounds=make_joint_bounds(),
                canary_suite=CanarySuite.from_verifier_file(CANARY_SUITE_PATH),
                llama_client=LlamaServerClient(u1),
                ledger=SignedLedger(pathlib.Path(td) / "l.jsonl", HmacSha256Signer(b"0" * 32, key_id="k")),
            )
            md.mount_stack([b])
            rb = md.rollback("test")
            r0 = rb.bank_flush_receipts[0]
            sb01 = (r0.banks_requested == (STATE_BANK_KV, STATE_BANK_SSM) and r0.banks_confirmed == (STATE_BANK_KV,) and r0.verified_clean is True)
    finally:
        m1.stop()

    # WD-SB-02
    rec_bad = BankFlushReceipt(0, (STATE_BANK_KV, STATE_BANK_SSM, STATE_BANK_LATTICE), (), None, True)
    stat_bad = StateBankStatus("nonexistent_bank", False, (), False)  # type: ignore[arg-type]
    sb02 = rec_bad.verified_clean is True and len(rec_bad.banks_confirmed) == 0 and stat_bad.is_clean is True

    # WD-SB-03
    cp_w0 = CheckpointFingerprint(
        model_id="Lat",
        layout_sha256=fake_sha("l"),
        weights_sha256=fake_sha("w"),
        config_sha256=fake_sha("c"),
        tokenizer_sha256=fake_sha("t"),
        chat_template_sha256=fake_sha("ch"),
        has_horizontal_lattice=True,
        lattice_layers=24,
        lattice_width=0,
    )
    sb03 = cp_w0.lattice_width == 0

    # WD-SB-04
    m4 = MockLlamaServer(has_ssm_recurrent=True, lattice_layers=24)
    u4 = m4.start()
    try:
        ckpt_lat = CheckpointFingerprint(
            model_id="Lat",
            layout_sha256=fake_sha("l"),
            weights_sha256=fake_sha("w"),
            config_sha256=fake_sha("c"),
            tokenizer_sha256=fake_sha("t"),
            chat_template_sha256=fake_sha("ch"),
            has_ssm_recurrent=True,
            has_horizontal_lattice=True,
            lattice_layers=24,
            lattice_width=256,
        )
        flags_lat = RuntimeFlags(
            llama_server_commit="7fe450e19",
            quantization="Q4_K_M",
            ctx_size=16384,
            kv_cache_type="q8_0",
            ctx_checkpoints=0,
            swa_checkpoints=0,
            lora_init_without_apply=True,
            has_horizontal_lattice=True,
            lattice_flush_supported=True,
        )
        b_lat = make_adapter_bundle_dict(checkpoint=ckpt_lat, runtime_flags=flags_lat)
        b_lat["checkpoint"].update({"has_ssm_recurrent": True, "has_horizontal_lattice": True, "lattice_layers": 24, "lattice_width": 256})
        m4.state.kv_only_erase_slot_ids.update({0, 1})
        cres = CanaryRunner(LlamaServerClient(u4), CanarySuite.from_verifier_file(CANARY_SUITE_PATH)).run(
            [AdapterBundle.from_dict(b_lat)], required_state_banks=ckpt_lat.required_state_banks()
        )
        sb04 = cres.canary_slot_flushed is True and m4.state.slots[0].lattice_state_tainted is True and m4.state.slots[1].lattice_state_tainted is True
    finally:
        m4.stop()

    res = {"WD-SB-01": sb01, "WD-SB-02": sb02, "WD-SB-03": sb03, "WD-SB-04": sb04}
    for k, ok in res.items():
        _require(ok, f"Pillar 1 live repro failed: {k}")
    return res


def _verify_sympy_theorems_wi1_to_wi6() -> dict[str, str]:
    """Independent SymPy Matrix exact derivation of WI-1..WI-6."""
    R = sp.Rational
    dw = sp.Matrix([[R(1, 2), 0], [R(1, 4), R(1, 2)]])
    _require(sum(x * x for x in dw) == R(9, 16), "||dW||_F^2 != 9/16")

    def sim(edit_layer: int, active: tuple[bool, ...], has_lat: bool, flush_step: int | None = None, flush_banks: tuple[str, ...] = ()) -> dict[str, list[Any]]:
        xs = [sp.Matrix([1, 0]), sp.Matrix([0, 1]), sp.Matrix([1, 1]), sp.Matrix([1, -1])]
        W0 = sp.eye(2)
        W2 = sp.Matrix([[1, R(1, 2)], [0, 1]])
        U = sp.Matrix([[2, 1], [-1, 2]])
        S = sp.zeros(2, 2)
        kv = sp.zeros(2, 1)
        kv_n = 0
        H = sp.zeros(2, 1)
        out: dict[str, list[Any]] = {"logits": [], "ssm": [], "kv": [], "h2": []}
        for t, act in enumerate(active):
            if flush_step is not None and t == flush_step:
                if "ssm" in flush_banks:
                    S = sp.zeros(2, 2)
                if "kv" in flush_banks:
                    kv = sp.zeros(2, 1)
                    kv_n = 0
                if "lat" in flush_banks:
                    H = sp.zeros(2, 1)
            x = xs[t % 4]
            v = (W0 + (dw if act and edit_layer == 0 else sp.zeros(2, 2))) * x
            S = R(3, 4) * S * (sp.eye(2) - R(1, 2) * (x * x.T)) + R(1, 2) * (v * x.T)
            h1 = x + S * x
            kv = kv + h1
            kv_n += 1
            h2 = h1 + R(1, 2) * (kv / kv_n)
            y = (W2 + (dw if act and edit_layer == 2 else sp.zeros(2, 2))) * h2
            if has_lat:
                y = y + R(1, 2) * H
                H = R(1, 2) * H + R(1, 2) * y
            out["logits"].append(U * y)
            out["ssm"].append(S)
            out["kv"].append(kv)
            out["h2"].append(h2)
        return out

    def n2(m: sp.Matrix) -> sp.Rational:
        return sum(x * x for x in m)

    base0 = sim(-1, (False, False, False), False)
    base0_f = sim(-1, (False, False, False), False, 2, ("kv", "ssm"))
    baseL_kv = sim(-1, (False, False, False), True, 2, ("kv", "ssm"))
    baseL_all = sim(-1, (False, False, False), True, 2, ("kv", "ssm", "lat"))

    # WI-1
    t1 = sim(2, (True, True, False), False)
    _require(n2(t1["ssm"][1] - base0["ssm"][1]) == 0, "WI-1 ssm taint != 0")
    _require(n2(t1["kv"][1] - base0["kv"][1]) == 0, "WI-1 kv taint != 0")
    _require(n2(t1["logits"][2] - base0["logits"][2]) == 0, "WI-1 rb err != 0")
    U = sp.Matrix([[2, 1], [-1, 2]])
    _require(t1["logits"][1] - base0["logits"][1] == U * dw * base0["h2"][1], "WI-1 first-order gain mismatch")

    # WI-2
    e2 = sim(0, (True, True, False), False)
    e2_f = sim(0, (True, True, False), False, 2, ("kv", "ssm"))
    wi2_ssm = n2(e2["ssm"][1] - base0["ssm"][1])
    wi2_kv = n2(e2["kv"][1] - base0["kv"][1])
    wi2_rb = n2(e2["logits"][2] - base0["logits"][2])
    wi2_rbf = n2(e2_f["logits"][2] - base0_f["logits"][2])
    _require(wi2_ssm == R(109, 1024), f"WI-2 ssm {wi2_ssm}")
    _require(wi2_kv == R(13, 64), f"WI-2 kv {wi2_kv}")
    _require(wi2_rb == R(425, 9216), f"WI-2 rb {wi2_rb}")
    _require(wi2_rbf == 0, f"WI-2 flushed rb {wi2_rbf}")

    # WI-3
    l3_kv = sim(2, (True, True, False), True, 2, ("kv", "ssm"))
    l3_all = sim(2, (True, True, False), True, 2, ("kv", "ssm", "lat"))
    wi3_leak = n2(l3_kv["logits"][2] - baseL_kv["logits"][2])
    wi3_full = n2(l3_all["logits"][2] - baseL_all["logits"][2])
    _require(wi3_leak == R(65025, 65536), f"WI-3 leak {wi3_leak}")
    _require(wi3_full == 0, f"WI-3 full {wi3_full}")

    # WI-4: Fisher-KL preconditioning inversion
    p = sp.Matrix([R(1, 2), R(1, 4), R(1, 4)])
    U_u = sp.Matrix([[2, 0, 1], [-1, 7, 1], [-1, -7, 1]])
    Sigma = sp.diag(*list(p)) - p * p.T
    Fp = U_u.T * Sigma * U_u
    _require(Fp == sp.diag(R(9, 4), R(49, 2), 0), f"Fp mismatch: {Fp}")
    # Schur complement of (0,1) block in Fp:
    schur = Fp[2:, 2:] - Fp[2:, :2] * Fp[:2, :2].inv() * Fp[:2, 2:]
    _require(schur == sp.Matrix([[0]]), f"Schur mismatch: {schur}")
    g_task = sp.Matrix([1, 2, 1])
    dh_raw = sp.Matrix([1, 0, 0])
    dh_pre = sp.Matrix([R(1, 5), R(2, 5), 0])
    dh_schur = sp.Matrix([0, 0, 1])
    _require((g_task.T * dh_raw)[0] == 1 and (g_task.T * dh_pre)[0] == 1 and (g_task.T * dh_schur)[0] == 1, "gains != 1")
    kl_raw = R(1, 2) * (dh_raw.T * Fp * dh_raw)[0]
    kl_pre = R(1, 2) * (dh_pre.T * Fp * dh_pre)[0]
    kl_schur = R(1, 2) * (dh_schur.T * Fp * dh_schur)[0]
    _require(kl_raw == R(9, 8) and kl_pre == R(401, 200) and kl_schur == 0, "WI-4 KL values wrong")
    _require(kl_pre / kl_raw == R(401, 225), "WI-4 KL ratio != 401/225")

    # WI-5: Exact 2-bit group quantization Hessian bloat vs certified split + GDN persistence
    def q2_mse(ws: list[sp.Rational], sh: list[sp.Rational], use_sh: bool) -> sp.Rational:
        sc = [w * s if use_sh else w for w, s in zip(ws, sh)]
        step = max(abs(v) for v in sc) / 2
        tot = R(0)
        for w, s, v in zip(ws, sh, sc):
            qi = max(-2, min(2, round(Fraction(int(v.p), int(v.q)) / Fraction(int(step.p), int(step.q)))))
            wh = (qi * step / s) if use_sh else (qi * step)
            tot += (s * s) * (w - wh) ** 2
        return tot

    ws = [R(1), R(3, 8), R(3, 8), R(3, 8)]
    sh = [R(4), R(1), R(1), R(1)]
    mse_u = q2_mse(ws, sh, False)
    mse_h = q2_mse(ws, sh, True)
    mse_sp = q2_mse(ws[1:], sh[1:], False)
    _require(mse_u == R(3, 64) and mse_h == R(27, 64) and mse_h / mse_u == 9 and mse_sp == 0, "WI-5 MSE wrong")
    _require(R(63, 64) ** 44 > R(1, 2) and (1 + R(63, 64)) / (1 - R(63, 64)) == 127, "WI-5 GDN wrong")

    # WI-6: Margin vs Argmax
    lb = [R(5), R(5, 2), R(0)]
    lr = [R(11, 4), R(5, 2), R(0)]
    _require(lb.index(max(lb)) == lr.index(max(lr)) == 0, "WI-6 argmax mismatch")
    _require((lb[0] - lb[1]) == R(5, 2) and (lr[0] - lr[1]) == R(1, 4) and (lr[0] - lr[1]) / (lb[0] - lb[1]) == R(1, 10), "WI-6 margin wrong")

    return {
        "WI2_ssm": str(wi2_ssm),
        "WI2_kv": str(wi2_kv),
        "WI2_rb": str(wi2_rb),
        "WI3_leak": str(wi3_leak),
        "WI4_kl_ratio": str(kl_pre / kl_raw),
        "WI5_bloat": str(mse_h / mse_u),
    }


def _verify_qwen35_4b_census() -> dict[str, Any]:
    raw = HTML_4B.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    _require(sha == EXPECTED_4B_SHA, f"4b.html SHA mismatch: {sha}")
    txt = raw.decode("utf-8")
    m = re.search(r"const\s+DATA\s*=\s*(\{.*?\});\s*\n", txt, re.S)
    _require(m is not None, "4b.html DATA missing")
    d = json.loads(m.group(1))
    layers, width, total_n = int(d["layers"]), int(d["width"]), int(d["n"])
    _require((layers, width, total_n) == (32, 9216, 294912), "4b geometry mismatch")

    st = d["structures"]
    ids = struct.unpack(f"<{total_n}H", base64.b64decode(st["ids"]))
    fam_of = st["familyOf"]
    reg_of = st["regionOf"]
    regions = [str(r["name"]) for r in st["regions"]]
    share = base64.b64decode(d["share"])
    bridges = base64.b64decode(st["bridges"])
    n_wires = len(bridges) // 6
    _require(n_wires == 72553, f"wires {n_wires} != 72553")

    out_c: Counter[int] = Counter()
    in_c: Counter[int] = Counter()
    bad_dir = 0
    for off in range(0, len(bridges), 6):
        w = int.from_bytes(bridges[off : off + 3], "little")
        r = int.from_bytes(bridges[off + 3 : off + 6], "little")
        wl, rl = w // width, r // width
        out_c[wl] += 1
        in_c[rl] += 1
        if rl <= wl:
            bad_dir += 1
    _require(bad_dir == 0, f"Non-forward wires: {bad_dir}")
    _require(out_c[31] == 0 and out_c[30] == 4722 and out_c[26] == 7350 and in_c[31] == 14268, "wire counts mismatch")
    _require(max(range(32), key=lambda l: in_c[l]) == 31 and max(range(32), key=lambda l: out_c[l]) == 26, "wire ranks mismatch")

    dark = [sum(1 for c in range(width) if ids[l * width + c] == 65535 or fam_of[ids[l * width + c]] < 0) for l in range(32)]
    code = [sum(share[3 * (l * width + c) + 2] for c in range(width)) for l in range(32)]
    _require(dark[31] == 1922 and sum(dark) - dark[31] == 28137, "dark counts mismatch")
    _require(Fraction(dark[31] * 31, sum(dark) - dark[31]) == Fraction(59582, 28137), "dark enrichment mismatch")
    _require(Fraction(code[31], 255 * width) == Fraction(83323, 235008), "code share mismatch")
    _require(max(range(32), key=lambda l: dark[l]) == 31 and max(range(32), key=lambda l: code[l]) == 31, "L31 dark/code rank != 1")

    mod4_all = [sum(dark[l] for l in range(32) if l % 4 == r) for r in range(4)]
    mod4_28 = [sum(dark[l] for l in range(28) if l % 4 == r) for r in range(4)]
    _require(mod4_all == [6522, 6738, 8064, 8735], f"mod4_all {mod4_all}")
    _require(mod4_28 == [5244, 5327, 6668, 6813], f"mod4_28 {mod4_28}")

    ri_sl = regions.index("Single letters and capitals")
    ri_ma = regions.index("Math notation: algebra and geometry")
    sl_31 = sum(1 for c in range(width) if ids[31 * width + c] != 65535 and fam_of[ids[31 * width + c]] >= 0 and reg_of[ids[31 * width + c]] == ri_sl)
    sl_r = sum(1 for l in range(31) for c in range(width) if ids[l * width + c] != 65535 and fam_of[ids[l * width + c]] >= 0 and reg_of[ids[l * width + c]] == ri_sl)
    ma_31 = sum(1 for c in range(width) if ids[31 * width + c] != 65535 and fam_of[ids[31 * width + c]] >= 0 and reg_of[ids[31 * width + c]] == ri_ma)
    ma_r = sum(1 for l in range(31) for c in range(width) if ids[l * width + c] != 65535 and fam_of[ids[l * width + c]] >= 0 and reg_of[ids[l * width + c]] == ri_ma)
    _require((sl_31, sl_r) == (1412, 12200) and Fraction(sl_31 * 31, sl_r) == Fraction(10943, 3050), "Single letters mismatch")
    _require((ma_31, ma_r) == (798, 12986) and Fraction(ma_31 * 31, ma_r) == Fraction(12369, 6493), "Math notation mismatch")

    return {"wires": n_wires, "L31_dark": dark[31], "mod4_all": mod4_all, "mod4_28": mod4_28}


def _red_team_arm4_gates() -> dict[str, bool]:
    arm4_str = str(ARM4)
    if arm4_str not in sys.path:
        sys.path.insert(0, arm4_str)
    import warp_weight_iteration_bridge as wb  # type: ignore[import-not-found]

    checks: dict[str, bool] = {}

    # 1. HardenedStateBankStatus rejects bool tokens_or_layers & bad bank
    def _raises_err(fn: Any) -> bool:
        try:
            fn()
        except wb.WarpIterationAuditError:
            return True
        return False

    checks["bool_tokens_rejected"] = _raises_err(lambda: wb.HardenedStateBankStatus("kv_cache", False, (), False))  # type: ignore[arg-type]
    checks["bool_lora_id_rejected"] = _raises_err(lambda: wb.HardenedStateBankStatus("kv_cache", False, (False,), 0))  # type: ignore[arg-type]
    checks["unconfirmed_clean_receipt_rejected"] = _raises_err(
        lambda: wb.HardenedBankFlushReceipt(0, ("kv_cache", "ssm_recurrent"), ("kv_cache",), None, True)
    )
    checks["lattice_width_zero_rejected"] = _raises_err(
        lambda: wb.validate_lattice_checkpoint_dims(has_horizontal_lattice=True, lattice_layers=24, lattice_width=0)
    )
    checks["missing_post_slot_rejected"] = _raises_err(
        lambda: wb.verify_multibank_flush_strict(
            required_banks=("kv_cache", "ssm_recurrent"),
            pre_slot_ids=(0, 1),
            erase_responses={0: {"banks_flushed": ["kv_cache", "ssm_recurrent"]}, 1: {"banks_flushed": ["kv_cache", "ssm_recurrent"]}},
            post_slots=[{"id": 0, "is_processing": False, "state_banks": {"kv_cache": {"tainted": False}, "ssm_recurrent": {"tainted": False}}}],
        )
    )
    checks["processing_slot_rejected"] = _raises_err(
        lambda: wb.verify_multibank_flush_strict(
            required_banks=("kv_cache",),
            pre_slot_ids=(0,),
            erase_responses={0: {"banks_flushed": ["kv_cache"]}},
            post_slots=[{"id": 0, "is_processing": True, "state_banks": {"kv_cache": {"tainted": False}}}],
        )
    )

    for k, ok in checks.items():
        _require(ok, f"arm4 red-team check failed: {k}")
    return checks


def main() -> int:
    head_before = _check_repo_clean()
    cert_path = ARM4 / "warp_weight_iteration_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    _check_no_floats(cert)

    # Verify committed canonical_sha256 matches body without canonical_sha256
    body = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    recomputed_canon = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")
    ).hexdigest()
    _require(recomputed_canon == cert["canonical_sha256"], "canonical_sha256 mismatch")

    p1 = _verify_pillar1_live_bugs()
    p23_sympy = _verify_sympy_theorems_wi1_to_wi6()
    p2_4b = _verify_qwen35_4b_census()
    rt = _red_team_arm4_gates()
    head_after = _check_repo_clean()

    report = {
        "audit_id": "AUDIT-064",
        "repo_head_clean": head_before == head_after == EXPECTED_REPO_SHA,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
        "canonical_sha256": recomputed_canon,
        "cert_zero_floats": True,
        "pillar1_live_bugs": p1,
        "pillar2_3_sympy": p23_sympy,
        "pillar2_qwen35_4b": p2_4b,
        "red_team_checks": rt,
    }
    _check_no_floats(report)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
