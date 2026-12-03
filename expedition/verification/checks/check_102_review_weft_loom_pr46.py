"""Independent clean-room verification of #661 Item 1:
  symbiosis/stream/reviews/WEFT_LOOM_PR46_REVIEW.md
  (reviewing Moissanite-Labs/weft-loom#46 @ 3b05df9458aba3db3624c8bfd08e05e4d50dee65)

Independently verifies:
1. Pinned commit SHA, review file SHA-256 (0a319a0b...), 122 lines / 19,832 B, zero /home/ leaks.
2. pilot/pilot-2026-11-22-a/SHA256SUMS (10/10 OK), byte-exact facts.py & pilot/summarize.py,
   3-mode -I SHAs for check_seeds.py (1efed27b...), facts.py (4d6035b8...), summarize.py (c3851d18...).
3. Exact pure-Q recomputation: sign test (22017789/17179869184 1s, 22017789/8589934592 2s),
   timing projection (9455528355193/600000000000 h), spend (108049/1250000 USD),
   200/200 replies ending on 200010 with 0 interior IDs >= 200000.
4. Cross-repo siliquant#27 local Q8_0 vs Tinker base drift table (S: 23/40/14/4/5/9,
   M: 28/45/9/4/0/4, ALL: 51/85/23/8/5/13).
5. All 8 live-reproduced code findings (#1-#8) & verbatim source anchors on 3b05df94
   using strictly /tmp sandboxes (publish/weft-loom-pr46 remains DIRTY=0, PYCACHE=0).

Pure Python 3 stdlib only. Zero floats in emitted JSON. Zero bare asserts. Strictly read-only.
"""

from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

WL_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/weft-loom-pr46")
EXP = WL_REPO / "experiments" / "repair-signal-train-2026-11-21"
PILOT = EXP / "pilot" / "pilot-2026-11-22-a"
REV = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/reviews/WEFT_LOOM_PR46_REVIEW.md")

EXPECTED_HEAD = "3b05df9458aba3db3624c8bfd08e05e4d50dee65"
EXPECTED_REV_SHA = "0a319a0bc22a1a18ddd61056d0c793690de951f8cb3b82bd78dbe56a5e70295a"
EXPECTED_SEEDS_SHA = "1efed27b66cab78de8854b1151fab226c35e828d328693a59af41c903da412a2"
EXPECTED_FACTS_SHA = "4d6035b8f5e65ecd340d5bb84e30ae044bd830604857ffbac2977e29b38bcdc4"
EXPECTED_SUMM_SHA = "c3851d180e2ea21abbed6ae032cbd355e829601896652b0a97e234469c751014"

LEAK_RE = re.compile(r"[REDACTED_SECRET:unix_home_path]|file:///|/Users/")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def run_exp_isolated(args: list[str]) -> tuple[int, str, str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    p = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", *args],
        cwd=str(EXP),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return p.returncode, p.stdout, hashlib.sha256(p.stdout.encode("utf-8")).hexdigest()


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. Commit, draft SHA/size/lines, zero leaks
    checks["repo_head_and_clean"] = (
        git_out(WL_REPO, "rev-parse", "HEAD") == EXPECTED_HEAD
        and git_out(WL_REPO, "status", "--porcelain") == ""
    )
    rev_bytes = REV.read_bytes()
    rev_txt = rev_bytes.decode("utf-8")
    checks["review_sha_size_lines_and_no_leaks"] = (
        hashlib.sha256(rev_bytes).hexdigest() == EXPECTED_REV_SHA
        and len(rev_bytes) == 19832
        and len(rev_txt.splitlines()) == 122
        and LEAK_RE.search(rev_txt) is None
    )

    # 2. pilot SHA256SUMS (10/10 OK)
    sum_lines = [ln.strip() for ln in (PILOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines() if ln.strip()]
    sums_ok = len(sum_lines) == 10
    for ln in sum_lines:
        h_exp, fn = ln.split(None, 1)
        if sha256_file(PILOT / fn.strip()) != h_exp:
            sums_ok = False
            break
    checks["pilot_sha256sums_10_of_10"] = sums_ok

    # 3. Byte-exact facts.py & pilot/summarize.py + isolated SHAs
    rc1, _, h_seeds = run_exp_isolated(["local-baseline/check_seeds.py"])
    rc2, out_facts, h_facts = run_exp_isolated(["local-baseline/facts.py"])
    rc3, out_summ, h_summ = run_exp_isolated(["pilot/summarize.py", "--dir", "pilot/pilot-2026-11-22-a"])
    checks["isolated_scripts_match_committed_and_shas"] = (
        rc1 == 0 and h_seeds == EXPECTED_SEEDS_SHA
        and rc2 == 0 and h_facts == EXPECTED_FACTS_SHA and out_facts == (EXP / "local-baseline" / "facts.txt").read_text(encoding="utf-8")
        and rc3 == 0 and h_summ == EXPECTED_SUMM_SHA and out_summ == (PILOT / "summary.txt").read_text(encoding="utf-8")
    )

    # 4. Exact pure-Q recomputations & 200/200 reply token check
    p_1s = sum(Fraction(math.comb(37, k), 2 ** 37) for k in range(28, 38))
    p_2s = 2 * p_1s
    t_h = (Fraction(514538026582, 200) * 21000 + Fraction(56389111251, 8) * 384) / Fraction(3_600_000_000_000)
    spend = (Fraction(96688) * Fraction(3, 4) + Fraction(68218) * Fraction(3, 20) + Fraction(7381) * Fraction(1, 2)) / Fraction(1_000_000)
    rows = [json.loads(ln) for ln in (PILOT / "replies.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    end_200010 = sum(1 for r in rows if r["returned"] and r["returned"][0][-1] == 200010)
    interior_hi = sum(1 for r in rows if any(tid >= 200000 for tid in r["returned"][0][:-1]))
    checks["exact_pilot_math_and_200_tokens"] = (
        p_1s == Fraction(22017789, 17179869184)
        and p_2s == Fraction(22017789, 8589934592)
        and t_h == Fraction(9455528355193, 600000000000)
        and spend == Fraction(108049, 1250000)
        and len(rows) == 200
        and end_200010 == 200
        and interior_hi == 0
    )

    # 5. Cross-repo siliquant#27 local Q8_0 vs Tinker base drift table
    local_rows = [json.loads(ln) for ln in (EXP / "local-baseline" / "results.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    om = {"passed": "P", "failed": "F", "format_break": "X", "cut": "F", "no_answer": "F"}
    local_fc = {(r["tier"], r["seed"]): r for r in local_rows if r.get("mode") == "F" and r.get("text") == "C"}
    tinker_base = {(r["tier"], r["seed"]): r for r in rows if r.get("model") == "base"}
    common = sorted(set(local_fc) & set(tinker_base))

    def drift_stats(tier_filter: str | None) -> tuple[int, int, int, int, int, int]:
        ks = [k for k in common if tier_filter is None or k[0] == tier_filter]
        er = sum(1 for k in ks if local_fc[k]["reply"] == tinker_base[k]["reply"])
        om_cnt = sum(1 for k in ks if om[local_fc[k]["outcome"]] == tinker_base[k]["outcome"])
        bp = sum(1 for k in ks if om[local_fc[k]["outcome"]] == "P" and tinker_base[k]["outcome"] == "P")
        to = sum(1 for k in ks if om[local_fc[k]["outcome"]] != "P" and tinker_base[k]["outcome"] == "P")
        lo = sum(1 for k in ks if om[local_fc[k]["outcome"]] == "P" and tinker_base[k]["outcome"] != "P")
        return er, om_cnt, bp, to, lo, to + lo

    checks["siliquant_pr27_drift_table_exact"] = (
        len(common) == 100
        and drift_stats("S") == (23, 40, 14, 4, 5, 9)
        and drift_stats("M") == (28, 45, 9, 4, 0, 4)
        and drift_stats(None) == (51, 85, 23, 8, 5, 13)
    )

    # 6. Import harness read-only (PYTHONDONTWRITEBYTECODE=1 / -B) & verify Findings #1-#8
    sys.path.insert(0, str(EXP))
    sys.path.insert(0, str(EXP / "pilot"))
    import cost
    import driver
    import mutate as mut_mod
    import receipts as rc_mod
    import summarize
    import tinker_backend

    checks["mutate_static_registry_392"] = len(mut_mod.MUTATIONS) == 392

    tb_lines = (EXP / "tinker_backend.py").read_text(encoding="utf-8").splitlines()
    codec_lines = (EXP / "codec.py").read_text(encoding="utf-8").splitlines()
    summ_lines = (EXP / "pilot" / "summarize.py").read_text(encoding="utf-8").splitlines()
    drv_lines = (EXP / "driver.py").read_text(encoding="utf-8").splitlines()
    rat_lines = (EXP / "ratchet.py").read_text(encoding="utf-8").splitlines()

    # Findings #1, #2, #3, #4, #6 verbatim code anchors
    checks["finding1_2_3_tinker_backend_anchors"] = (
        'ledger_path = approvals_path + ".spend.jsonl"' in tb_lines[333]
        and "self.lock_fd = None" in tb_lines[361]
        and 'meter.reserve("prefill", len(ids))' in tb_lines[423]
        and 'meter.reserve("sample", limit)' in tb_lines[424]
        and "if len(seqs) != 1:" in tb_lines[433]
        and 'meter.settle("sample", limit, len(out))' in tb_lines[436]
    )
    checks["finding4_codec_vs_summarize_anchors"] = (
        "if i in self._marker_names:" in codec_lines[145]
        and 'sum(1 for r in rows if "<|" in r["reply"])' in summ_lines[295]
    )
    checks["finding6_stratum_testable_anchors"] = (
        'for passed in (cmp_["first_passed"], cmp_["second_passed"]):' in drv_lines[191]
        and '"first_passed": first.passed, "second_passed": second.passed, "n": first.n' in rat_lines[267]
    )

    # Finding #5 live repro: plan_fingerprint ignores PILOT_MAX_HOURS
    fp1 = driver.plan_fingerprint(cost.pilot_plan(96))
    orig_h = driver.PILOT_MAX_HOURS
    driver.PILOT_MAX_HOURS = 16
    fp2 = driver.plan_fingerprint(cost.pilot_plan(96))
    driver.PILOT_MAX_HOURS = orig_h
    checks["finding5_plan_fingerprint_ignores_pilot_hours"] = fp1 == fp2 and fp1.startswith("588a6b6c0082ae7a")

    # Finding #7 live repro: tampered receipts & zeroed replies sha256/cuts -> problems == 0
    with tempfile.TemporaryDirectory() as td:
        pdir = pathlib.Path(td) / "pilot-copy"
        shutil.copytree(PILOT, pdir)
        (pdir / "receipts.jsonl").write_text("", encoding="utf-8")
        rc_mod.append(str(pdir / "receipts.jsonl"), {"kind": "dummy_not_pilot", "x": 1})
        rstore = pdir / "receipts.jsonl.replies.jsonl"
        tampered = []
        for ln in rstore.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            obj = json.loads(ln)
            obj["sha256"] = "0" * 64
            obj["cuts"] = ["1"] * len(obj.get("cuts", []))
            tampered.append(json.dumps(obj, sort_keys=True))
        rstore.write_text("\n".join(tampered) + "\n", encoding="utf-8")
        sums = []
        for ln in (pdir / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            _, fn = ln.split(None, 1)
            fn = fn.strip()
            h = sha256_file(pdir / fn)
            sums.append(f"{h}  {fn}")
        (pdir / "SHA256SUMS").write_text("\n".join(sums) + "\n", encoding="utf-8")
        rep = summarize.build_report(str(pdir))
        f7_probs = len(rep.problems) if isinstance(rep.problems, list) else int(rep.problems)
    checks["finding7_tampered_receipts_and_store_zero_problems"] = f7_probs == 0

    # Findings #1 & #2 live repro: symlink aliasing creates 2 concurrent runs & 2 ledgers;
    # use-after-close lets r1.train_step succeed without holding flock while r2 holds flock!
    class _Fut:
        def __init__(self, val=None):
            self._v = val

        def result(self):
            return self._v

    class _TrainClient:
        def forward_backward(self, data, loss_fn):
            return _Fut()

        def optim_step(self, params):
            return _Fut()

        def save_weights_and_get_sampling_client(self, **kw):
            return object()

    class _Service:
        def create_lora_training_client(self, **kw):
            return _Fut(_TrainClient())

        def create_sampling_client(self, **kw):
            return object()

    class _Types:
        class AdamParams:
            def __init__(self, learning_rate):
                self.learning_rate = learning_rate

    class _Datum:
        def __init__(self, n):
            self.model_input = type("MI", (), {"length": n})()

    with tempfile.TemporaryDirectory() as td:
        ro = pathlib.Path(td) / "ro"
        ro.mkdir()
        ap = ro / "approvals.json"
        ap.write_text(
            json.dumps({"approvals": [{"run_id": "run-sym-1", "plan": "pilot", "plan_id": "fp1", "ceiling_usd": "1"}]}),
            encoding="utf-8",
        )
        os.chmod(ap, 0o444)
        os.chmod(ro, 0o555)
        try:
            l1, l2 = pathlib.Path(td) / "link1.json", pathlib.Path(td) / "link2.json"
            os.symlink(ap, l1)
            os.symlink(ap, l2)
            pt = {"train": 100, "prefill": 100, "sample": 100}
            r1 = tinker_backend.TinkerRun("run-sym-1", str(l1), pt, "pilot", "fp1", service=_Service(), types_mod=_Types)
            r2 = tinker_backend.TinkerRun("run-sym-1", str(l2), pt, "pilot", "fp1", service=_Service(), types_mod=_Types)
            f1_ok = (
                r1.lock_fd is not None
                and r2.lock_fd is not None
                and pathlib.Path(str(l1) + ".spend.jsonl.lock").exists()
                and pathlib.Path(str(l2) + ".spend.jsonl.lock").exists()
            )
            r1.close()
            r2.close()
        finally:
            os.chmod(ro, 0o755)
            os.chmod(ap, 0o644)

        ap2 = pathlib.Path(td) / "ap2.json"
        ap2.write_text(
            json.dumps({"approvals": [{"run_id": "run-uac", "plan": "pilot", "plan_id": "fp1", "ceiling_usd": "1"}]}),
            encoding="utf-8",
        )
        r1 = tinker_backend.TinkerRun("run-uac", str(ap2), pt, "pilot", "fp1", service=_Service(), types_mod=_Types)
        r1.start_arm("C-pilot")
        r1.close()
        r2 = tinker_backend.TinkerRun("run-uac", str(ap2), pt, "pilot", "fp1", service=_Service(), types_mod=_Types, resume=True)
        r1.train_step("C-pilot", [_Datum(4)], 1e-3)
        f2_ok = (
            r1.lock_fd is None
            and r2.lock_fd is not None
            and r1.meter.spent == Fraction(3, 800000)
            and r2.meter.spent == 0
        )
        r2.close()

    checks["finding1_live_repro_symlink_aliasing"] = f1_ok
    checks["finding2_live_repro_use_after_close"] = f2_ok

    # Finding #8 live repro: NaN accepted by load_approval (no parse_constant) & duplicate sys.path.insert
    with tempfile.TemporaryDirectory() as td:
        ap = pathlib.Path(td) / "approvals.json"
        ap.write_text(
            '{"approvals":[{"run_id":"r1","plan":"pilot","plan_id":"abc","ceiling_usd":"1","extra":NaN}]}\n',
            encoding="utf-8",
        )
        rec = tinker_backend.load_approval(str(ap), "r1")
        f8_nan = rec.plan_id == "abc"
    checks["finding8_nan_and_hygiene_nits"] = (
        f8_nan
        and tb_lines[65] == tb_lines[66]
        and "Nothing here has been" in tb_lines[5]
        and "run against the real service." in tb_lines[6]
    )

    checks["final_repo_clean_and_pycache_zero"] = (
        git_out(WL_REPO, "status", "--porcelain") == ""
        and not any(WL_REPO.rglob("__pycache__"))
    )

    overall = all(checks.values())
    out = {
        "check_id": "check_102_review_weft_loom_pr46",
        "audit_id": "AUDIT-REVIEW-WEFT-LOOM-PR46",
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
