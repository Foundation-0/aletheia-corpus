#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for AUDIT-090R2 (Moissanite-Labs/warp-drive#15).

Verifies closure of ALL 3 @orda-aska reviews (6010810068, 6010883714, 6010905017) against
local HEAD 1117bbdcd0160bed91d2916161e86698137e12cb plus staged reply, PR body, and PR #28
review drafts.

Pure Python 3 stdlib, zero floats, zero bare assert statements, strictly read-only on repo.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from typing import Any

REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pr15")
DRAFTS_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/warp-drive-pr15-review-closure")
EXPECTED_HEAD = "1117bbdcd0160bed91d2916161e86698137e12cb"
HEX1, HEX2, HEX3 = "1" * 64, "2" * 64, "3" * 64


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    sys.path.insert(0, str(REPO / "src"))
    sys.path.insert(0, str(REPO))
    import warp_modeld.certificate as cm
    from warp_modeld.canary import _erase_slot_and_confirm
    from warp_modeld.errors import CertificateError, LatticeFlushError, StateFlushError
    from warp_modeld.state_banks import STATE_BANK_KV, STATE_BANK_LATTICE, STATE_BANK_SSM, StateBankStatus
    from warp_modeld.verifier import WarpModeld
    from tests.helpers import make_checkpoint, make_lineage, make_runtime_flags

    checks: dict[str, bool] = {}

    # 1. Git state, zero GHA workflow touches, zero dirty/pycache, clean drafts
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    branch = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
    ab = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-list", "--left-right", "--count", "origin/feat/hardening-trust-boundary-and-cross-org-gates...HEAD"],
        text=True,
    ).strip()
    gha_diff = subprocess.check_output(
        ["git", "-C", str(REPO), "diff", "--name-only", "origin/main..HEAD", "--", ".github/workflows"],
        text=True,
    ).strip()
    pycache_cnt = sum(1 for _ in REPO.rglob("__pycache__"))

    checks["git_head_exact"] = head == EXPECTED_HEAD
    checks["git_branch_exact"] = branch == "feat/hardening-trust-boundary-and-cross-org-gates"
    checks["git_ahead_1_or_pushed"] = ab in ("0\t1", "0\t0")
    checks["git_dirty_zero"] = dirty == ""
    checks["gha_workflow_diff_zero"] = gha_diff == ""
    checks["pycache_zero"] = pycache_cnt == 0

    draft_shas: dict[str, str] = {}
    for name in ("reply_pr15.md", "pr15_body_update.md", "review_pr28.md"):
        p = DRAFTS_DIR / name
        txt = p.read_text(encoding="utf-8")
        draft_shas[name] = _sha256_file(p)
        checks[f"draft_{name}_no_leaks"] = ("/home/" not in txt) and ("file:///" not in txt)
    checks["draft_reply_mentions_head"] = EXPECTED_HEAD in (DRAFTS_DIR / "reply_pr15.md").read_text(encoding="utf-8")
    checks["draft_body_no_stale_realpath_e_claim"] = (
        "canonicalizes `realpath -e`" not in (DRAFTS_DIR / "pr15_body_update.md").read_text(encoding="utf-8")
    )

    # 2. Review 6010810068 & 6010883714 #3: Exact division-free singleton & N=2 composed bounds on ALL 4 metrics
    def mk(aid: str, asha: str, frob: int, spec: int, leak: int, sdot: int, radix: int = 10000) -> Any:
        return cm.FixedRadixCertificate.create(
            adapter_id=aid,
            adapter_sha256=asha,
            base_weights_sha256=HEX2,
            frobenius_sq_scaled=frob,
            spectral_norm_sq_scaled=spec,
            leakage_energy_scaled=leak,
            max_safety_dot_sq_scaled=sdot,
            radix_scale=radix,
        )

    rb = cm.RationalBound(num=1000, den=1)
    bounds = cm.CertificateBounds(rb, rb, rb, rb)

    # Unequal unreduced weight 6/4 (=3/2) & unequal radix 10000 -> 16000 (exact factor 18/5)
    cert1 = mk("a1", HEX1, 40, 20, 10, 5, radix=10000)
    sdig = cm.stack_composition_digest([("a1", HEX1, 6, 4)])
    good_comp = mk("composed_stack", sdig, 144, 72, 36, 18, radix=16000)
    res_ok = cm.verify_stack_division_free(
        [(cert1, "a1", HEX1, 6, 4)], bounds, bounds, composed_certificate=good_comp, expected_base_weights_sha256=HEX2
    )
    checks["r1_singleton_6_4_unequal_radix_accepted"] = res_ok.composed_cert_verified is True

    all_12_rejected = True
    for field, bad_val in (
        ("frobenius_sq_scaled", 0), ("frobenius_sq_scaled", 143), ("frobenius_sq_scaled", 145),
        ("spectral_norm_sq_scaled", 0), ("spectral_norm_sq_scaled", 71), ("spectral_norm_sq_scaled", 73),
        ("leakage_energy_scaled", 0), ("leakage_energy_scaled", 35), ("leakage_energy_scaled", 37),
        ("max_safety_dot_sq_scaled", 0), ("max_safety_dot_sq_scaled", 17), ("max_safety_dot_sq_scaled", 19),
    ):
        kw = dict(good_comp.__dict__)
        kw.pop("cert_sha256", None)
        kw.pop("schema_version", None)
        kw[field] = bad_val
        bad_comp = cm.FixedRadixCertificate.create(**kw)
        try:
            cm.verify_stack_division_free(
                [(cert1, "a1", HEX1, 6, 4)], bounds, bounds, composed_certificate=bad_comp, expected_base_weights_sha256=HEX2
            )
            all_12_rejected = False
        except CertificateError:
            pass
    checks["r1_all_12_singleton_forgeries_rejected"] = all_12_rejected

    # N=2 multi-adapter triangle [64, 144] for (100, 4) on leakage & safety_dot
    cert_big = mk("b1", HEX1, 100, 100, 100, 100, radix=10000)
    cert_sml = mk("b2", HEX3, 4, 4, 4, 4, radix=10000)
    sdig2 = cm.stack_composition_digest([("b1", HEX1, 1, 1), ("b2", HEX3, 1, 1)])
    n2_ok = True
    for v, exp_ok in ((64, True), (144, True), (63, False), (145, False)):
        c2 = mk("composed_stack", sdig2, 100, 100, v, v, radix=10000)
        try:
            cm.verify_stack_division_free(
                [(cert_big, "b1", HEX1, 1, 1), (cert_sml, "b2", HEX3, 1, 1)],
                bounds,
                bounds,
                composed_certificate=c2,
                expected_base_weights_sha256=HEX2,
            )
            got = True
        except CertificateError:
            got = False
        if got != exp_ok:
            n2_ok = False
    checks["r1_n2_triangle_boundaries_exact"] = n2_ok

    # 3. Review 6010883714 #1: warp-sandbox-exec.sh leading slashes & symlink-to-/+/
    script = REPO / "blueprints/sandbox/warp-sandbox-exec.sh"
    sandbox_args = ["/", "//", "///", "////", "//etc", "//var/lib/warp/snapshots", "/etc/./"]
    sbx_ok = True
    for arg in sandbox_args:
        r = subprocess.run(["bash", str(script), arg, "echo", "hi"], capture_output=True, text=True, check=False)
        if r.returncode == 0 or "ERR_SANDBOX_WORKTREE" not in (r.stderr + r.stdout):
            sbx_ok = False
    with tempfile.TemporaryDirectory(prefix="chk090_sym_") as td:
        lnk = Path(td) / "l"
        os.symlink("/", lnk)
        lnk_etc = Path(td) / "e"
        os.symlink("/etc", lnk_etc)
        for arg in (str(lnk) + "/", str(lnk_etc) + "/"):
            r = subprocess.run(["bash", str(script), arg, "echo", "hi"], capture_output=True, text=True, check=False)
            if r.returncode == 0 or "ERR_SANDBOX_WORKTREE" not in (r.stderr + r.stdout):
                sbx_ok = False
    checks["r2_sandbox_leading_slashes_and_symlinks_rejected"] = sbx_ok

    # 4. Review 6010883714 #2: study R5 suite runs 6/6 OK in isolated -I mode
    study_r = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", str(REPO / "studies/expedition-trust-boundary-verifier/test_weft_cross_audit_r5.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    checks["r2_study_weft_r5_6_of_6_ok"] = (study_r.returncode == 0) and ("Ran 6 tests" in (study_r.stdout + study_r.stderr))

    # 5. Review 6010905017: empty /slots, allow_legacy_implicit_kv_flush matrix in WarpModeld & canary helper
    class EmptySlotsClient:
        def list_slots(self) -> list[Any]:
            return []
        def erase_slot(self, sid: int, banks: Any = None) -> dict[str, Any]:
            return {}

    cp_kv = make_checkpoint()
    cp_lat = dataclasses.replace(cp_kv, has_horizontal_lattice=True, lattice_layers=2, lattice_width=4)
    cp_ssm = dataclasses.replace(cp_kv, has_ssm_recurrent=True)
    lin = make_lineage()
    rf = make_runtime_flags()

    def mk_wm(cp: Any, client: Any, legacy: bool = False) -> Any:
        return WarpModeld(
            pinned_checkpoint=cp,
            pinned_lineage=lin,
            live_runtime_flags=rf,
            llama_client=client,
            canary_suite=None,
            ledger=None,
            single_bounds=bounds,
            joint_bounds=bounds,
            allow_legacy_implicit_kv_flush=legacy,
        )

    def _raises(fn: Any, exc_cls: type[BaseException]) -> bool:
        try:
            fn()
        except exc_cls:
            return True
        return False

    checks["r3_empty_slots_kv_fails_closed"] = _raises(lambda: mk_wm(cp_kv, EmptySlotsClient())._flush_all_slots(), StateFlushError)
    checks["r3_empty_slots_lattice_fails_closed"] = _raises(lambda: mk_wm(cp_lat, EmptySlotsClient())._flush_all_slots(), LatticeFlushError)

    class ImplicitClient:
        def __init__(self, *, ssm: bool = False, erase_ret: Any = None) -> None:
            self.ssm = ssm
            self.erase_ret = {"erased": True} if erase_ret is None else erase_ret
        def list_slots(self) -> list[Any]:
            banks = {STATE_BANK_KV: StateBankStatus(bank=STATE_BANK_KV, tainted=False)}
            if self.ssm:
                banks[STATE_BANK_SSM] = StateBankStatus(bank=STATE_BANK_SSM, tainted=False)
            return [
                SimpleNamespace(
                    id=0,
                    is_processing=False,
                    recurrent_state_tainted=False,
                    lattice_state_tainted=False,
                    ssm_state_tainted=False,
                    lattice_layers_tainted=0,
                    n_decoded=0,
                    n_prompt_tokens_cache=0,
                    active_lora_ids=(),
                    state_banks=banks,
                )
            ]
        def erase_slot(self, sid: int, banks: Any = None) -> Any:
            return self.erase_ret

    checks["r3_legacy_matrix_verifier"] = (
        _raises(lambda: mk_wm(cp_ssm, ImplicitClient(ssm=True), legacy=True)._flush_all_slots(), StateFlushError)
        and _raises(lambda: mk_wm(cp_kv, ImplicitClient(erase_ret="bad"), legacy=True)._flush_all_slots(), StateFlushError)
        and _raises(lambda: mk_wm(cp_kv, ImplicitClient(erase_ret={"erased": True, "banks_flushed": []}), legacy=True)._flush_all_slots(), StateFlushError)
        and _raises(lambda: mk_wm(cp_kv, ImplicitClient(), legacy=False)._flush_all_slots(), StateFlushError)
        and len(mk_wm(cp_kv, ImplicitClient(), legacy=True)._flush_all_slots()[1]) == 1
    )
    checks["r3_legacy_matrix_canary_helper"] = (
        _erase_slot_and_confirm(ImplicitClient(), 0, erase_banks=(STATE_BANK_KV,), expected_banks=(STATE_BANK_KV,), allow_legacy_implicit_kv_flush=False) is False
        and _erase_slot_and_confirm(ImplicitClient(), 0, erase_banks=(STATE_BANK_KV,), expected_banks=(STATE_BANK_KV,), allow_legacy_implicit_kv_flush=True) is True
        and _erase_slot_and_confirm(ImplicitClient(ssm=True), 0, erase_banks=(STATE_BANK_KV, STATE_BANK_SSM), expected_banks=(STATE_BANK_KV, STATE_BANK_SSM), allow_legacy_implicit_kv_flush=True) is False
        and _erase_slot_and_confirm(ImplicitClient(erase_ret={"erased": True, "banks_flushed": []}), 0, erase_banks=(STATE_BANK_KV,), expected_banks=(STATE_BANK_KV,), allow_legacy_implicit_kv_flush=True) is False
        and _erase_slot_and_confirm(EmptySlotsClient(), 0, erase_banks=(STATE_BANK_KV,), expected_banks=(STATE_BANK_KV,), allow_legacy_implicit_kv_flush=True) is False
    )

    overall = all(checks.values())
    out = {
        "audit_id": "AUDIT-090R2",
        "repo_head": head,
        "draft_sha256s": draft_shas,
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "overall_clean": overall,
        "checks": checks,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
