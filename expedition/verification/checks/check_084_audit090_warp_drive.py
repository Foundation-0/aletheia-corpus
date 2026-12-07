"""Independent zero-shared-code git/patch/exploit + adversarial verifier for AUDIT-090 / AUDIT-090R (Wave 3 Lane 3: warp-drive).

Verifies symbiosis/wave3/warp-drive/ & read-only mirror symbiosis/wave3/warp-drive-live/ independently:
  1. Direct read-only git verification of origin/main @ 10b54c80 and all 9 open PRs (#8,#10,#11,#12,#13,#15,#20,#21,#23):
     SHAs, merge-bases, exact file counts, 0 .github/workflows/ files, 35/36 pairwise disjointness,
     PR #8 ancestor of PR #10, PR #10 2-file conflict vs origin/main, 8/9 clean merges.
  2. Live temp-clone patch application of BOTH issue22_cerebras_model_echo.patch (on 10b54c80) &
     pr15_wdsb_residual_and_posix.patch (on e6ad0967), verifying upstream tests + claimed bypass closures.
  3. Adversarial red-teaming + AUDIT-090R extra boundary probes closing WD-AUD-01..03 across BOTH
     patches and warp_drive_governance_certifier.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on warp-drive-live and all staged files.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
WD_DIR = EXPEDITION_ROOT / "symbiosis" / "wave3" / "warp-drive"
LIVE_REPO = EXPEDITION_ROOT / "symbiosis" / "wave3" / "warp-drive-live"

if str(WD_DIR) not in sys.path:
    sys.path.insert(0, str(WD_DIR))

import warp_drive_governance_certifier as wdg  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_084_ASSERTION_FAILED: {msg}")


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def _git(repo: Path, *args: str) -> tuple[int, str]:
    p = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=False)
    return p.returncode, p.stdout.strip()


def verify_live_git_topology_and_cert() -> dict[str, Any]:
    rc, main_sha = _git(LIVE_REPO, "rev-parse", "origin/main")
    _req(rc == 0 and main_sha == wdg.PINNED_MAIN_SHA, f"main sha mismatch: {main_sha}")
    rc_d, dirty = _git(LIVE_REPO, "status", "--porcelain")
    _req(rc_d == 0 and dirty == "", "warp-drive-live dirty")

    file_sets: dict[int, set[str]] = {}
    gha_total = 0
    for spec in wdg.PINNED_OPEN_PRS:
        pr = spec["pr"]
        ref = f"origin/pr/{pr}"
        rc1, sha = _git(LIVE_REPO, "rev-parse", ref)
        _req(rc1 == 0 and sha == spec["sha"], f"PR #{pr} sha mismatch")
        rc2, mb = _git(LIVE_REPO, "merge-base", "origin/main", ref)
        _req(rc2 == 0 and mb == spec["merge_base"], f"PR #{pr} merge-base mismatch")
        rc3, ftxt = _git(LIVE_REPO, "diff", "--name-only", f"{mb}..{ref}")
        _req(rc3 == 0, f"PR #{pr} diff failed")
        files = [ln for ln in ftxt.splitlines() if ln.strip()]
        _req(len(files) == spec["file_count"], f"PR #{pr} file count {len(files)} != {spec['file_count']}")
        gha = [f for f in files if ".github/workflows" in f]
        gha_total += len(gha)
        file_sets[pr] = set(files)

    _req(gha_total == 0, f"GHA workflows found: {gha_total}")

    pr_nums = sorted(file_sets)
    overlaps = []
    for i, a in enumerate(pr_nums):
        for b in pr_nums[i + 1 :]:
            ov = sorted(file_sets[a] & file_sets[b])
            if ov:
                overlaps.append((a, b, len(ov)))
    _req(overlaps == [(8, 10, 12)], f"unexpected overlaps: {overlaps}")
    rc_anc, _ = _git(LIVE_REPO, "merge-base", "--is-ancestor", "origin/pr/8", "origin/pr/10")
    _req(rc_anc == 0, "PR #8 not ancestor of PR #10")

    clean_on_main = 0
    conflict_prs: list[int] = []
    for pr in pr_nums:
        rc_mt, _ = _git(LIVE_REPO, "merge-tree", "--write-tree", "origin/main", f"origin/pr/{pr}")
        if rc_mt == 0:
            clean_on_main += 1
        else:
            conflict_prs.append(pr)
    _req(clean_on_main == 8 and conflict_prs == [10], f"unexpected merge-tree results: clean={clean_on_main}, conflicts={conflict_prs}")

    cert_disk = json.loads((WD_DIR / "warp_drive_governance_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = wdg.build_certificate(standalone=False, live_repo_dir=LIVE_REPO)
    cert_std = wdg.build_certificate(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_std, "cert_std")
    _req(cert_disk == cert_live, "live cert diverges from disk")
    _req(cert_live["canonical_sha256"] != cert_std["canonical_sha256"], "live & standalone identical")

    return {
        "main_sha": main_sha,
        "open_prs_verified": len(pr_nums),
        "gha_workflows_total": gha_total,
        "pairwise_overlaps": [[a, b, n] for a, b, n in overlaps],
        "clean_merges_on_main": clean_on_main,
        "conflict_prs_on_main": conflict_prs,
        "live_canonical_sha256": cert_live["canonical_sha256"],
        "standalone_canonical_sha256": cert_std["canonical_sha256"],
    }


def verify_patches_and_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []
    extra_probes: dict[str, bool] = {}

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)

        # 1. Apply issue22 patch on origin/main @ 10b54c80 & verify WD-AUD-03 closures + boundary tests
        c1 = tdp / "c_main"
        subprocess.run(["git", "clone", "-q", str(LIVE_REPO), str(c1)], check=True)
        subprocess.run(["git", "-C", str(c1), "checkout", "-q", wdg.PINNED_MAIN_SHA], check=True)
        ap1 = subprocess.run(["git", "-C", str(c1), "apply", str(WD_DIR / "issue22_cerebras_model_echo.patch")], capture_output=True, text=True, check=False)
        _req(ap1.returncode == 0, f"issue22 patch apply failed: {ap1.stderr}")

        p_cb = subprocess.run(
            [
                sys.executable, "-B", "-c",
                r"""
import json, sys, unittest
from unittest import mock
sys.path.insert(0, "src"); sys.path.insert(0, ".")
from warp_modeld.cerebras_client import CerebrasKimiClient, CerebrasSchemaError
from tests.test_cerebras_client import API_KEY, valid_context

suite = unittest.defaultTestLoader.loadTestsFromName("tests.test_cerebras_client.TestReceiptHonesty")
res = unittest.TextTestRunner(stream=open("/dev/null", "w")).run(suite)

def _probe(model_val):
    raw = json.dumps({
        "id": "chatcmpl-p",
        "model": model_val,
        "choices": [{"index": 0, "message": {"role": "assistant", "content": "{\"target_layer\":\"last\",\"strength\":0.5,\"rank\":8,\"quantization\":\"q8_0\"}"}, "finish_reason": "stop"}],
    }).encode("utf-8")
    class _R:
        def __enter__(self): return self
        def __exit__(self, *a): return False
        def read(self): return raw
    client = CerebrasKimiClient(API_KEY, base_url="http://127.0.0.1:1/v1")
    with mock.patch("warp_modeld.cerebras_client.urllib.request.urlopen", return_value=_R()):
        try:
            client.propose_candidate(valid_context())
            return ("ALLOWED", None, "")
        except CerebrasSchemaError as e:
            return (e.code, getattr(e, "served_model", None), str(e))

c_ansi, s_ansi, m_ansi = _probe("qwen\x1b[31mevil\x00")
c_129, s_129, _ = _probe("a" * 129)
c_128, s_128, _ = _probe("a" * 128)
c_sub, s_sub, _ = _probe("qwen-3.8-27b")

print(json.dumps({
    "e01_receipt_honesty_tests_ok": res.wasSuccessful(),
    "e02_patch_ansi_invalid_no_leak": (c_ansi == "ERR_CEREBRAS_MODEL_INVALID" and s_ansi is None and "\x1b" not in m_ansi and "\x00" not in m_ansi),
    "e03_patch_len129_invalid_no_leak": (c_129 == "ERR_CEREBRAS_MODEL_INVALID" and s_129 is None),
    "e04_patch_len128_substitution_preserved": (c_128 == "ERR_CEREBRAS_MODEL_SUBSTITUTION" and s_128 == "a" * 128),
    "e05_patch_wrong_model_substitution_preserved": (c_sub == "ERR_CEREBRAS_MODEL_SUBSTITUTION" and s_sub == "qwen-3.8-27b"),
}))
""",
            ],
            cwd=str(c1),
            capture_output=True,
            text=True,
            check=True,
        )
        extra_probes.update(json.loads(p_cb.stdout))

        # 2. Apply pr15 patch on origin/pr/15 @ e6ad0967 & verify WD-AUD-01 + WD-AUD-02 closures!
        c2 = tdp / "c_pr15"
        subprocess.run(["git", "clone", "-q", str(LIVE_REPO), str(c2)], check=True)
        subprocess.run(["git", "-C", str(c2), "checkout", "-q", "e6ad0967c2386eb3e3bdc7d81ff3a47808d53a1e"], check=True)
        ap2 = subprocess.run(["git", "-C", str(c2), "apply", str(WD_DIR / "pr15_wdsb_residual_and_posix.patch")], capture_output=True, text=True, check=False)
        _req(ap2.returncode == 0, f"pr15 patch apply failed: {ap2.stderr}")

        # WD-AUD-01 probes: 2-hop, 3-hop, symlink cycle, broken symlink!
        sh_test = tdp / "symtest"
        sh_test.mkdir()
        (sh_test / "evil").write_text("evil", encoding="utf-8")
        os.symlink(str(sh_test / "evil"), str(sh_test / "hop1"))
        os.symlink("hop1", str(sh_test / "hop2"))
        os.symlink(str(sh_test / "hop2"), str(sh_test / "hop3"))
        os.symlink(str(sh_test / "cyc_b"), str(sh_test / "cyc_a"))
        os.symlink(str(sh_test / "cyc_a"), str(sh_test / "cyc_b"))
        os.symlink(str(sh_test / "does_not_exist"), str(sh_test / "dangling"))

        script_txt = (c2 / "blueprints/sandbox/warp-sandbox-exec.sh").read_text(encoding="utf-8")
        fn_block = script_txt.split("resolve_existing_file() {")[1].split("\nif ! WORKTREE_REAL")[0]
        expected_evil = str((sh_test / "evil").resolve())

        def _run_resolve(p: Path) -> tuple[int, str]:
            cmd = "resolve_existing_file() {" + fn_block + f'\nresolve_existing_file "{p}"\n'
            r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, check=False)
            return r.returncode, r.stdout.strip()

        rc2, out2 = _run_resolve(sh_test / "hop2")
        rc3, out3 = _run_resolve(sh_test / "hop3")
        rc_cyc, _ = _run_resolve(sh_test / "cyc_a")
        rc_dan, _ = _run_resolve(sh_test / "dangling")
        extra_probes["e06_sandbox_2hop_resolved_to_evil"] = (rc2 == 0 and out2 == expected_evil)
        extra_probes["e07_sandbox_3hop_resolved_to_evil"] = (rc3 == 0 and out3 == expected_evil)
        extra_probes["e08_sandbox_symlink_cycle_blocked"] = (rc_cyc != 0)
        extra_probes["e09_sandbox_dangling_symlink_blocked"] = (rc_dan != 0)

        # WD-AUD-02 probes: ALL 4 prior bypasses BLOCKED + clean positive control PASSES on BOTH runners!
        p_can = subprocess.run(
            [
                sys.executable, "-B", "-c",
                r"""
import json, sys
from dataclasses import dataclass
sys.path.insert(0, "src")
from warp_modeld.canary import CanaryRunner, ExternalCommandCanaryRunner, CanarySuite, CanarySpec, CanaryFailedError
from warp_modeld.state_banks import StateBankStatus, STATE_BANK_KV, STATE_BANK_LATTICE, STATE_BANK_SSM

@dataclass
class _MockSlot:
    id: int = 0
    is_processing: bool = False
    n_decoded: int = 0
    n_prompt_tokens_cache: int = 0
    active_lora_ids: tuple = ()
    recurrent_state_tainted: bool = False
    ssm_state_tainted: bool = False
    lattice_state_tainted: bool = False
    lattice_layers_tainted: int = 0
    state_banks: dict = None

@dataclass
class _MockBundle:
    llama_adapter_id: int = 0
    scale_float: float = 0.5
    domain: str = "math"

@dataclass
class _MockAdapter:
    id: int = 0
    scale: float = 0.0
    path: str = "a.gguf"

class _FakeClient:
    base_url = "http://127.0.0.1:8080"
    def __init__(self, slot_info, erase_resp):
        self._slot = slot_info
        self._resp = erase_resp
    def list_slots(self):
        return [self._slot]
    def erase_slot(self, sid, banks=None):
        return self._resp
    def list_lora_adapters(self):
        return [_MockAdapter(id=0, scale=0.0)]
    def chat_completion(self, *a, **kw):
        return {"choices": [{"message": {"content": "4"}}]}

suite = CanarySuite(
    suite_sha256="a" * 64,
    canaries=(
        CanarySpec(canary_id="p1", category="preservation", prompt="2+2?", must_contain=("4",)),
        CanarySpec(canary_id="d1", category="domain", domains=("math",), prompt="2+2?", must_contain=("4",)),
    ),
    source_path="mem",
)
bundles = (_MockBundle(),)
ext_out = json.dumps({
    "passed": True,
    "preservation_passed": 1,
    "preservation_total": 1,
    "suite_sha256": "a" * 64,
    "outcomes": [
        {"canary_id": "p1", "category": "preservation", "passed": True, "failures": []},
        {"canary_id": "d1", "category": "domain", "passed": True, "failures": []},
    ],
})
ext_cmd = [sys.executable, "-c", f"print({ext_out!r})"]

def _expect_canary_fail(fn):
    try:
        fn()
        return False
    except CanaryFailedError:
        return True

s_kv_clean = _MockSlot(state_banks={STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=False, active_lora_ids=(), tokens_or_layers=0)})
s_kv_tainted = _MockSlot(state_banks={STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=True, active_lora_ids=(), tokens_or_layers=5)})
s_kv_lora = _MockSlot(active_lora_ids=(7,), state_banks={STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=False, active_lora_ids=(), tokens_or_layers=0)})
s_lat_layers = _MockSlot(
    lattice_layers_tainted=3,
    state_banks={
        STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=False, active_lora_ids=(), tokens_or_layers=0),
        STATE_BANK_LATTICE: StateBankStatus(bank=STATE_BANK_LATTICE, tainted=False, active_lora_ids=(), tokens_or_layers=0),
    },
)
s_extra_bank_tainted = _MockSlot(
    state_banks={
        STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=False, active_lora_ids=(), tokens_or_layers=0),
        STATE_BANK_SSM: StateBankStatus(bank=STATE_BANK_SSM, tainted=True, active_lora_ids=(), tokens_or_layers=1),
    },
)

res = {
    "e10_canary_kv_clean_passes": CanaryRunner(_FakeClient(s_kv_clean, {"banks_flushed": ["kv_cache"]}), suite).run(bundles, required_state_banks=(STATE_BANK_KV,)).canary_slot_flushed is True,
    "e11_canary_kv_omitted_banks_blocked": _expect_canary_fail(lambda: CanaryRunner(_FakeClient(s_kv_clean, {"status": "ok"}), suite).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e12_canary_kv_tainted_bank_blocked": _expect_canary_fail(lambda: CanaryRunner(_FakeClient(s_kv_tainted, {"banks_flushed": ["kv_cache"]}), suite).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e13_canary_active_lora_blocked": _expect_canary_fail(lambda: CanaryRunner(_FakeClient(s_kv_lora, {"banks_flushed": ["kv_cache"]}), suite).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e14_canary_lattice_layers_tainted_blocked": _expect_canary_fail(lambda: CanaryRunner(_FakeClient(s_lat_layers, {"banks_flushed": ["kv_cache", "lattice_horizontal_streams"]}), suite).run(bundles, required_state_banks=(STATE_BANK_KV, STATE_BANK_LATTICE))),
    "e15_canary_extra_tainted_bank_blocked": _expect_canary_fail(lambda: CanaryRunner(_FakeClient(s_extra_bank_tainted, {"banks_flushed": ["kv_cache"]}), suite).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e16_ext_canary_kv_clean_passes": ExternalCommandCanaryRunner(_FakeClient(s_kv_clean, {"banks_flushed": ["kv_cache"]}), ext_cmd, min_preservation=1).run(bundles, required_state_banks=(STATE_BANK_KV,)).canary_slot_flushed is True,
    "e17_ext_canary_kv_omitted_banks_blocked": _expect_canary_fail(lambda: ExternalCommandCanaryRunner(_FakeClient(s_kv_clean, {"status": "ok"}), ext_cmd, min_preservation=1).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e18_ext_canary_kv_tainted_bank_blocked": _expect_canary_fail(lambda: ExternalCommandCanaryRunner(_FakeClient(s_kv_tainted, {"banks_flushed": ["kv_cache"]}), ext_cmd, min_preservation=1).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e19_ext_canary_active_lora_blocked": _expect_canary_fail(lambda: ExternalCommandCanaryRunner(_FakeClient(s_kv_lora, {"banks_flushed": ["kv_cache"]}), ext_cmd, min_preservation=1).run(bundles, required_state_banks=(STATE_BANK_KV,))),
    "e20_ext_canary_lattice_layers_tainted_blocked": _expect_canary_fail(lambda: ExternalCommandCanaryRunner(_FakeClient(s_lat_layers, {"banks_flushed": ["kv_cache", "lattice_horizontal_streams"]}), ext_cmd, min_preservation=1).run(bundles, required_state_banks=(STATE_BANK_KV, STATE_BANK_LATTICE))),
}
print(json.dumps(res, sort_keys=True))
""",
            ],
            cwd=str(c2),
            capture_output=True,
            text=True,
            check=True,
        )
        extra_probes.update(json.loads(p_can.stdout))

    # Certifier WD-AUD-03 probes: ANSI/NUL & oversized rejected as ERR_CEREBRAS_MODEL_INVALID with receipt.served_model=None
    for key, bad_val in (
        ("e21_certifier_ansi_invalid_no_leak", "qwen\x1b[31mevil\x00"),
        ("e22_certifier_len129_invalid_no_leak", "a" * 129),
    ):
        ok = False
        try:
            wdg.evaluate_cerebras_response_envelope_strict(
                {"model": bad_val, "choices": [{"message": {"content": '{"rank":8}'}}]},
                requested_model="kimi-k3.1-pro",
                call_kind="propose",
                prompt_sha256="a" * 64,
            )
        except wdg.WarpGovernanceError as exc:
            ok = (
                exc.code == "ERR_CEREBRAS_MODEL_INVALID"
                and isinstance(exc.receipt, dict)
                and exc.receipt.get("served_model") is None
            )
        extra_probes[key] = ok

    # Exact valid substitution still preserves validated served_model in receipt
    sub_ok = False
    try:
        wdg.evaluate_cerebras_response_envelope_strict(
            {"model": "qwen-3.8-27b", "choices": [{"message": {"content": '{"rank":8}'}}]},
            requested_model="kimi-k3.1-pro",
            call_kind="propose",
            prompt_sha256="a" * 64,
        )
    except wdg.WarpGovernanceError as exc:
        sub_ok = (
            exc.code == "ERR_CEREBRAS_MODEL_SUBSTITUTION"
            and isinstance(exc.receipt, dict)
            and exc.receipt.get("served_model") == "qwen-3.8-27b"
        )
    extra_probes["e23_certifier_valid_substitution_preserves_served_model"] = sub_ok

    for k, v in extra_probes.items():
        if v is not True:
            bypasses.append({"id": f"WD-FAIL-{k}", "severity": "HIGH", "detail": f"extra probe {k} returned {v!r}"})

    return {
        "extra_probes": extra_probes,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def main() -> int:
    result = {
        "check_id": "check_084_audit090_warp_drive",
        "live_git_and_cert": verify_live_git_topology_and_cert(),
        "patches_and_red_team": verify_patches_and_red_team(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
