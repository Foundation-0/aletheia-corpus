#!/usr/bin/env python3
"""Independent zero-shared-code verification & red-team audit for AUDIT-065 (Arm R6-5).

Independently verifies:
  1. All 10 pinned local checkouts (HEAD SHAs, clean dirty=0, 0-byte 45-file diff
     between Moissanite-Labs/warp-drive and siliconcordat/warp, exact 3-file blob
     SHA parity of PR #1 study vs siliconcordat/warp#17, Issue #2 weft disambiguation).
  2. Real siliconcordat/mde/schemas/zone-manifest.v0.1.json canonical ID & bank tags.
  3. Live reproductions of ALL 8 findings WD-X01..WD-X08 directly against unmodified
     warp-drive, siliconcordat/weft, siliconcordat/exo, siliconcordat/mde, and blueprints.
  4. Zero floats in weft_cross_audit_certificate.json & adversarial stress-testing of
     arm5's hardened validators in weft_cross_audit_gate.py.

Zero bare asserts; deterministic across -B, -O -B, and -B -W error; 100% read-only.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import hmac
import json
import pathlib
import subprocess
import sys
import tempfile
from typing import Any

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM5 = ROOT / "symbiosis" / "round6" / "arm5-weft-cross-audit"

REPOS = {
    "warp_drive_main": (ROOT / "symbiosis/round6/repos/warp-drive", "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"),
    "warp_drive_pr1": (ROOT / "symbiosis/round6/repos/warp-drive-pr1", "8d9f81557059631dfbb71eebf61988dfde5ef70a"),
    "siliconcordat_warp": (ROOT / "repos/siliconcordat-warp", "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"),
    "siliconcordat_weft": (ROOT / "repos/siliconcordat-weft", "5d7eac03696c2ff07ec70308b23b86a1d4088c1e"),
    "siliconcordat_mde": (ROOT / "repos/siliconcordat-mde", "52ce0178854a67490eb718544961ba6cff710f22"),
    "siliconcordat_exo": (ROOT / "repos/siliconcordat-exo", "cb78b860d22504d88bfbe23a2196d1cbbba0e52d"),
    "moissanite_weft": (ROOT / "symbiosis/repos/ml-weft", "c08b9695d9930f637b8a6fdc00af5809fb883995"),
    "moissanite_weft_loom": (ROOT / "symbiosis/repos/weft-loom", "4b6b714500e377db5442036364c861a11d14caec"),
    "moissanite_scry": (ROOT / "symbiosis/repos/scry", "026b78e1cddd7c7220cc03835fcf1da2d96513aa"),
    "moissanite_tokenpage": (ROOT / "symbiosis/repos/tokenpage", "81c752406e170e34fc99302538c738a3af88093a"),
}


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


def _tree_sha(root: pathlib.Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for p in sorted(root.rglob("*")):
        if ".git" in p.parts or "__pycache__" in p.parts or not p.is_file():
            continue
        out[p.relative_to(root).as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out


def _check_10_repos() -> dict[str, Any]:
    shas: dict[str, str] = {}
    for label, (path, expected_sha) in REPOS.items():
        head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(["git", "-C", str(path), "status", "--porcelain"], text=True).strip()
        _require(head == expected_sha, f"{label} HEAD {head} != {expected_sha}")
        _require(dirty == "", f"{label} dirty: {dirty}")
        shas[label] = head

    wd_tree = _tree_sha(REPOS["warp_drive_main"][0])
    sw_tree = _tree_sha(REPOS["siliconcordat_warp"][0])
    _require(len(wd_tree) == 45 and wd_tree == sw_tree, "warp-drive != siliconcordat/warp 45-file parity")

    pr1_root = REPOS["warp_drive_pr1"][0] / "studies/expedition-bareiss-gram-cert"
    pr1_hashes = {
        f: hashlib.sha256((pr1_root / f).read_bytes()).hexdigest()
        for f in ("README.md", "bareiss_gram_gate.py", "run_bareiss_warp_study.py")
    }
    _require(
        pr1_hashes == {
            "README.md": "5599a8a6a73d1faf1a6de03db455ab114cad6c3d4ee6e7da8138ef53889ee73a",
            "bareiss_gram_gate.py": "5f5e6bc030230a7c6e9163144d0a52643c725c272e8957405c7bd37b09cbb4ea",
            "run_bareiss_warp_study.py": "6e8b010553fd7a9e14d996ec0691d5a5ebfb4fe2ba8a0dacdc6e6fe8fad7317b",
        },
        f"PR #1 hashes mismatch: {pr1_hashes}",
    )

    # Check Issue #2 weft disambiguation
    _require((REPOS["siliconcordat_weft"][0] / "src/weft/binding.py").is_file(), "sc weft binding missing")
    _require(not (REPOS["moissanite_weft"][0] / "src/weft/binding.py").exists(), "ml weft unexpectedly has src/weft/binding.py")
    _require((REPOS["moissanite_weft"][0] / "weft/runtime/ic/ic_vm.py").is_file(), "ml weft ic_vm missing")

    return {"repos_clean_and_pinned": len(shas), "warp_drive_files": len(wd_tree)}


def _live_reproduce_wd_x01_to_x08() -> dict[str, bool]:
    wd = REPOS["warp_drive_main"][0]
    exo = REPOS["siliconcordat_exo"][0]
    mde = REPOS["siliconcordat_mde"][0]
    weft = REPOS["siliconcordat_weft"][0]

    for p in (str(wd / "src"), str(wd), str(exo / "src"), str(weft / "src")):
        if p not in sys.path:
            sys.path.insert(0, p)

    from warp_modeld.canary import CanarySuite
    from warp_modeld.certificate import FixedRadixCertificate
    from warp_modeld.fingerprint import (
        AdapterBundle,
        CheckpointFingerprint,
        RuntimeFlags,
        compute_zone_manifest_id,
        verify_stage1,
        verify_zone_manifest_dict,
    )
    from warp_modeld.ledger import HmacSha256Signer, LedgerVerifier, SignedLedger
    from warp_modeld.llama_client import LlamaServerClient, LlamaSlotInfo
    from warp_modeld.state_banks import STATE_BANK_KV, StateBankStatus
    from warp_modeld.verifier import WarpModeld
    from warp_modeld.errors import CheckpointMismatchError, ZoneManifestDriftError
    from tests.helpers import (
        CANARY_SUITE_PATH,
        fake_sha,
        make_adapter_bundle_dict,
        make_joint_bounds,
        make_lineage,
        make_runtime_flags,
        make_single_bounds,
    )
    from tests.mock_llama_server import MockLlamaServer
    from exo.router import verify_zone_manifest as exo_verify_zm, ZoneManifestError  # type: ignore[import-not-found]
    from exo.bridge import translate_weft_checkpoint_to_warp  # type: ignore[import-not-found]

    out: dict[str, bool] = {}

    # Real MDE zone-manifest verification bit-for-bit in warp-drive & exo
    mde_zm = json.loads((mde / "schemas/zone-manifest.v0.1.json").read_text(encoding="utf-8"))
    wd_mid, wd_tags = verify_zone_manifest_dict(mde_zm)
    exo_mid, exo_prec, _ = exo_verify_zm(mde_zm)
    _require(
        wd_mid == exo_mid == "sha256:4e00656cb47fce97f687ae638afba22c569b9680b3780eeb2e5ea71a62c55eca"
        and wd_tags == {"formal_proof": 3, "condensed_json": 4, "ui_module": 2, "code": 1, "prose": 0}
        and exo_prec == ("formal_proof", "condensed_json", "ui_module", "code", "prose"),
        "Real MDE zone-manifest cross-repo verification failed",
    )

    # WD-X01: SSM-only hybrid rollback signs verified_clean=True with banks_confirmed=[] when backend omits banks_flushed/state_banks
    class _LegacyOmitClient(LlamaServerClient):
        def erase_slot(self, slot_id: int, *, banks: Any = None) -> dict[str, Any]:
            super().erase_slot(slot_id, banks=None)
            return {"ok": True}  # omits banks_flushed

        def list_slots(self) -> list[LlamaSlotInfo]:
            return [LlamaSlotInfo(id=0, is_processing=False, n_decoded=0, state_banks={})]

    mock = MockLlamaServer()
    url = mock.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            ckpt_ssm = CheckpointFingerprint(
                model_id="Qwen3.5-4B",
                layout_sha256=fake_sha("l"),
                weights_sha256=fake_sha("w"),
                config_sha256=fake_sha("c"),
                tokenizer_sha256=fake_sha("t"),
                chat_template_sha256=fake_sha("ch"),
                has_ssm_recurrent=True,
                has_horizontal_lattice=False,
            )
            signer = HmacSha256Signer(b"check053-ssm-key-32-bytes-000001", key_id="c53")
            md = WarpModeld(
                pinned_checkpoint=ckpt_ssm,
                pinned_lineage=make_lineage(),
                live_runtime_flags=make_runtime_flags(),
                single_bounds=make_single_bounds(),
                joint_bounds=make_joint_bounds(),
                canary_suite=CanarySuite.from_verifier_file(CANARY_SUITE_PATH),
                llama_client=_LegacyOmitClient(url),
                ledger=SignedLedger(pathlib.Path(td) / "l.jsonl", signer),
            )
            b = make_adapter_bundle_dict(checkpoint=ckpt_ssm)
            b["checkpoint"]["has_ssm_recurrent"] = True
            res = md.mount_stack([b])
            br = res.bank_flush_receipts[0]
            out["WD-X01_ssm_empty_confirmed_signed_clean"] = (
                br.banks_requested == ("kv_cache", "ssm_recurrent")
                and br.banks_confirmed == ()
                and br.verified_clean is True
            )
    finally:
        mock.stop()

    # WD-X02: (a) class1 empty plane1_hashes accepted, (b) mutating generation_config.json & special_tokens_map.json
    # yields identical CheckpointFingerprint.canonical_digest() in warp-drive AND exo, (c) omitted runtime_flags_sha256 skipped
    wc = {
        "radix_scale_exp2": 24,
        "frobenius_sq_scaled": 1 << 24,
        "spectral_norm_sq_scaled": 1 << 22,
        "leakage_energy_scaled": 1 << 14,
        "max_safety_dot_sq_scaled": 1 << 10,
        "projector_epoch": 1,
        "factor_digest": fake_sha("fac"),
        "quant_dtype": "bf16",
    }
    wc_sha = hashlib.sha256(json.dumps(wc, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()
    wm1 = {
        "schema": "weft-binding/v0.1",
        "adapter_class": "class1_rederivable",
        "derivation_recipe": {"compiler": "betaedit"},
        "plane1_hashes": {},  # empty -> Hard Veto 1 violation!
        "layout_sha256": fake_sha("lay"),
        "checkpoint_fingerprint": fake_sha("wts"),
        "config_hashes": {"config.json": fake_sha("cfg"), "generation_config.json": fake_sha("gen1")},
        "tokenizer_hashes": {"tokenizer.json": fake_sha("tok"), "special_tokens_map.json": fake_sha("sp1"), "chat_template.jinja": fake_sha("ct")},
        "runtime_flags": {"ctx_size": 4096},  # runtime_flags_sha256 omitted!
        "factor_digest": fake_sha("fac"),
        "certificate_sha256": wc_sha,
    }
    wm2 = copy.deepcopy(wm1)
    wm2["config_hashes"]["generation_config.json"] = fake_sha("gen2_MUTATED")
    wm2["tokenizer_hashes"]["special_tokens_map.json"] = fake_sha("sp2_MUTATED")

    ab1 = AdapterBundle.from_weft_binding(
        wm1, wc, adapter_id="a", domain="corpus", llama_adapter_id=0,
        adapter_sha256=fake_sha("a"), model_id="M", source_lineage=make_lineage(),
        runtime_flags_sha256=fake_sha("host_flags"),
    )
    ab2 = AdapterBundle.from_weft_binding(
        wm2, wc, adapter_id="a", domain="corpus", llama_adapter_id=0,
        adapter_sha256=fake_sha("a"), model_id="M", source_lineage=make_lineage(),
        runtime_flags_sha256=fake_sha("host_flags"),
    )
    exo_cp1 = translate_weft_checkpoint_to_warp(wm1, model_id="M")
    exo_cp2 = translate_weft_checkpoint_to_warp(wm2, model_id="M")
    out["WD-X02_weft_binding_3way_drift"] = (
        ab1.checkpoint.canonical_digest() == ab2.checkpoint.canonical_digest()
        and exo_cp1 == exo_cp2
    )

    # WD-X03: from_weft_binding drops has_ssm_recurrent/has_horizontal_lattice -> rejected on hybrid SSM host
    pinned_ssm = CheckpointFingerprint(
        model_id="M",
        layout_sha256=ab1.checkpoint.layout_sha256,
        weights_sha256=ab1.checkpoint.weights_sha256,
        config_sha256=ab1.checkpoint.config_sha256,
        tokenizer_sha256=ab1.checkpoint.tokenizer_sha256,
        chat_template_sha256=ab1.checkpoint.chat_template_sha256,
        safetensors_provenance_sha256=ab1.checkpoint.safetensors_provenance_sha256,
        has_ssm_recurrent=True,
    )
    x03_rejected = False
    try:
        verify_stage1(ab1, pinned_ssm, make_lineage(), make_runtime_flags())
    except CheckpointMismatchError:
        x03_rejected = True
    out["WD-X03_from_weft_binding_blocked_on_ssm_host"] = (
        ab1.checkpoint.has_ssm_recurrent is False and x03_rejected
    )

    # WD-X04: 3-way zone-manifest asymmetry (exo accepts tag=300 & dup 0,0 while warp-drive rejects;
    # warp-drive accepts precedence_order=[] & zone="bogus_zone" while exo rejects)
    zm_u8 = copy.deepcopy(mde_zm)
    zm_u8["zones"][0]["l1_bank_tag"] = 300
    zm_u8["manifest_id"] = compute_zone_manifest_id(zm_u8)
    exo_u8_ok = True
    try:
        exo_verify_zm(zm_u8)
    except ZoneManifestError:
        exo_u8_ok = False
    wd_u8_rej = False
    try:
        verify_zone_manifest_dict(zm_u8)
    except ZoneManifestDriftError:
        wd_u8_rej = True

    zm_dup_tag = copy.deepcopy(mde_zm)
    zm_dup_tag["zones"][0]["l1_bank_tag"] = 0
    zm_dup_tag["manifest_id"] = compute_zone_manifest_id(zm_dup_tag)
    exo_dup_ok = True
    try:
        exo_verify_zm(zm_dup_tag)
    except ZoneManifestError:
        exo_dup_ok = False
    wd_dup_rej = False
    try:
        verify_zone_manifest_dict(zm_dup_tag)
    except ZoneManifestDriftError:
        wd_dup_rej = True

    zm_bogus = copy.deepcopy(mde_zm)
    zm_bogus["precedence_order"] = []
    zm_bogus["zones"][0]["zone"] = "bogus_zone"
    zm_bogus["manifest_id"] = compute_zone_manifest_id(zm_bogus)
    wd_bogus_ok = True
    try:
        verify_zone_manifest_dict(zm_bogus)
    except ZoneManifestDriftError:
        wd_bogus_ok = False
    exo_bogus_rej = False
    try:
        exo_verify_zm(zm_bogus)
    except ZoneManifestError:
        exo_bogus_rej = True

    out["WD-X04_zone_manifest_3way_asymmetry"] = (
        exo_u8_ok and wd_u8_rej and exo_dup_ok and wd_dup_rej and wd_bogus_ok and exo_bogus_rej
    )

    # WD-X05: LedgerVerifier.verify_file accepts shadowed duplicate "signature" key & lacks secret redaction
    with tempfile.TemporaryDirectory() as td:
        lp = pathlib.Path(td) / "l.jsonl"
        signer = HmacSha256Signer(b"check053-ledger-key-32-bytes-001", key_id="k1")
        led = SignedLedger(lp, signer)
        secret_tok = "ghp_" + "Z" * 24
        led.append("mount", checkpoint_fingerprint_sha256="1" * 64, runtime_flags_sha256="2" * 64, slot_manifest_digest="3" * 64, reason=secret_tok)
        raw = lp.read_text(encoding="utf-8")
        unredacted = secret_tok in raw
        smuggled = raw.replace('"signature":', '"signature":"FORGED_SHADOW","signature":', 1)
        lp.write_text(smuggled, encoding="utf-8")
        recs = LedgerVerifier.verify_file(lp, signer)
        out["WD-X05_ledger_dup_sig_and_no_redaction"] = unredacted and len(recs) == 1

    # WD-X06 & WD-X07 & WD-X08: Exact file/line verification
    rec_sh = (wd / "blueprints/recovery/warp-recovery.sh").read_text(encoding="utf-8")
    mk_conf = (wd / "blueprints/mkosi/mkosi.conf").read_text(encoding="utf-8")
    arch_md = (wd / "ARCHITECTURE.md").read_text(encoding="utf-8")
    harden_sh = (wd / "blueprints/mkosi/harden-image-modes.sh").read_text(encoding="utf-8")
    postinst = (wd / "blueprints/mkosi/mkosi.postinst").read_text(encoding="utf-8")
    modeld_svc = (wd / "blueprints/systemd/warp-modeld.service").read_text(encoding="utf-8")
    helpers_py = (wd / "tests/helpers.py").read_text(encoding="utf-8")

    out["WD-X06_uki_rollback_disconnect"] = (
        "rootflags=subvol=@,compress=zstd:3" in mk_conf
        and 'cp --preserve=timestamps "${ACTIVE_UKI}" "${archived_uki}"' in rec_sh
        and 'bootctl set-oneshot "warp-rollback-${ckpt_id}.efi"' in rec_sh
        and "ukify" not in rec_sh
        and "`@snapshots`" not in arch_md
    )
    anc_part = harden_sh.split("for tree in", 1)[0]
    out["WD-X07_mkosi_systemd_drift"] = (
        "/etc/warp\n" not in anc_part
        and "/etc/warp \\" not in anc_part
        and "Group=warp-rpc" in modeld_svc
        and "StateDirectory=warp-ledger" in modeld_svc
        and "SupplementaryGroups=" not in modeld_svc
        and "chown root:warp-modeld /etc/warp/keys" in postinst
        and "chown warp-modeld:warp-modeld /var/lib/warp-ledger" in postinst
        and "mkosi.extra" not in mk_conf
    )
    t4_asserts = [
        n.lineno for n in ast.walk(ast.parse((wd / "tests/test_stage4_rollback_ledger.py").read_text(encoding="utf-8")))
        if isinstance(n, ast.Assert)
    ]
    tl_asserts = [
        n.lineno for n in ast.walk(ast.parse((wd / "tests/test_live_llama_smoke.py").read_text(encoding="utf-8")))
        if isinstance(n, ast.Assert)
    ]
    out["WD-X08_test_asserts_and_helpers"] = (
        sorted(t4_asserts) == [112, 122]
        and sorted(tl_asserts) == [140]
        and "has_ssm_recurrent" not in helpers_py
    )

    for k, ok in out.items():
        _require(ok, f"Live repro failed: {k}")
    return out


def _red_team_arm5_gates() -> dict[str, Any]:
    """Adversarially probe arm5's weft_cross_audit_gate.py hardened validators."""
    arm5_str = str(ARM5)
    if arm5_str not in sys.path:
        sys.path.insert(0, arm5_str)
    import weft_cross_audit_gate as wca  # type: ignore[import-not-found]

    # 1. Verify NaN is rejected in verify_signed_ledger_line_strict
    key = b"0123456789abcdef0123456789abcdef"
    body = {
        "seq": 1, "timestamp_utc": "2026-11-21T00:00:00Z", "event": "mount",
        "prev_receipt_sha256": wca.GENESIS_HASH, "checkpoint_fingerprint_sha256": "1" * 64,
        "runtime_flags_sha256": "2" * 64, "slot_manifest_digest": "3" * 64,
        "adapters": [], "stage_failed": None, "error_code": None, "reason": "ok",
        "slots_flushed": [0], "details": {},
    }
    r_sha = wca.canonical_sha256_ascii(body)
    sig = hmac.new(key, f"{r_sha}:hmac-sha256:k1".encode("ascii"), hashlib.sha256).hexdigest()
    rec = dict(body, receipt_sha256=r_sha, sig_alg="hmac-sha256", key_id="k1", signature=sig)
    line_extra = json.dumps(dict(rec, extra_evil=1), sort_keys=True, separators=(",", ":"))
    line_nan = json.dumps(rec, sort_keys=True, separators=(",", ":")).replace('"details":{}', '"details":{"x":NaN}')

    extra_rejected = False
    try:
        wca.verify_signed_ledger_line_strict(line_extra, expected_seq=1, expected_prev_sha256=wca.GENESIS_HASH, secret_key=key, expected_key_id="k1")
    except ValueError:
        extra_rejected = True

    nan_rejected = False
    try:
        wca.verify_signed_ledger_line_strict(line_nan, expected_seq=1, expected_prev_sha256=wca.GENESIS_HASH, secret_key=key, expected_key_id="k1")
    except ValueError:
        nan_rejected = True

    # 2. Verify float in scale rejected in verify_zone_manifest_unified
    zm, _ = wca._make_sample_mde_manifest()
    zm_flt = copy.deepcopy(zm)
    zm_flt["zones"][0]["default_l2_scales"]["corpus"] = 0.5
    zm_flt["manifest_id"] = wca.compute_zone_manifest_id_clean(zm_flt)
    flt_rejected = False
    try:
        wca.verify_zone_manifest_unified(zm_flt)
    except TypeError:
        flt_rejected = True

    # 3. Verify empty required_banks and partial SSM flush rejected in verify_multibank_flush_receipt_strict
    empty_req_rej = False
    try:
        wca.verify_multibank_flush_receipt_strict((), {}, {})
    except ValueError:
        empty_req_rej = True

    partial_ssm_rej = False
    try:
        wca.verify_multibank_flush_receipt_strict(
            ("kv_cache", "ssm_recurrent"),
            {"banks_flushed": ["kv_cache"]},
            {"state_banks": {"kv_cache": {"tainted": False}, "ssm_recurrent": {"tainted": False}}},
        )
    except ValueError:
        partial_ssm_rej = True

    _require(extra_rejected and nan_rejected and flt_rejected and empty_req_rej and partial_ssm_rej, "arm5 red-team gate check failed")
    return {
        "ledger_extra_key_rejected": extra_rejected,
        "ledger_nan_rejected": nan_rejected,
        "zone_manifest_float_scale_rejected": flt_rejected,
        "multibank_empty_req_rejected": empty_req_rej,
        "multibank_partial_ssm_rejected": partial_ssm_rej,
    }


def main() -> int:
    cert_path = ARM5 / "weft_cross_audit_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    _check_no_floats(cert)

    repo_check = _check_10_repos()
    repros = _live_reproduce_wd_x01_to_x08()
    red_team = _red_team_arm5_gates()
    # Re-verify all 10 repos are STILL 100% clean after all imports!
    repo_check_after = _check_10_repos()

    report = {
        "audit_id": "AUDIT-065",
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
        "cert_zero_floats": True,
        "repos_before": repo_check,
        "repos_after": repo_check_after,
        "findings_live_reproduced": len(repros),
        "repros": repros,
        "red_team_checks": red_team,
    }
    _check_no_floats(report)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
