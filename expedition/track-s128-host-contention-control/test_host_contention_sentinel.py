"""R1-R5 Test Suite for HostContentionSentinel (Track S128).

Targets 100.0% aletheia mutate kill rate (default AND --guards require_ok),
100.0% AST BoolOp coverage, 3-mode -I parity, and zero bare asserts.
"""

from __future__ import annotations

import contextlib
import copy
from fractions import Fraction
import io
import json
import os
import sys
import tempfile
import unittest
from typing import Any, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import host_contention_sentinel as hcs


def _make_mock_collector(
    *,
    cpu_count: int = 16,
    loadavg: str = "1.60 1.40 1.20 1/500 9999\n",
    stat_series: Optional[List[Tuple[int, int]]] = None,
    self_ticks_series: Optional[List[int]] = None,
    ac_online: Optional[str] = "1\n",
    gpu_apps_rc: int = 0,
    gpu_apps_out: str = "",
    gpu_tel_rc: int = 0,
    gpu_tel_out: str = "2, 210, 55, 0x0000000000000001\n",
    hypr_rc: int = 0,
    hypr_out: str = '{"class": "/usr/bin/foot", "title": "SECRET_TITLE_DO_NOT_RECORD"}\n',
    extra_procs: Optional[Dict[int, Tuple[str, str]]] = None,
    enable_gpu_probe: bool = True,
    enable_foreground_probe: bool = True,
) -> hcs.LinuxHostCollector:
    stat_list = list(stat_series) if stat_series is not None else [(1000, 900), (2000, 1800), (3000, 2700)]
    self_list = list(self_ticks_series) if self_ticks_series is not None else [10, 20, 30]
    stat_idx = [0]
    self_idx = [0]
    procs = (
        dict(extra_procs)
        if extra_procs is not None
        else {
            200: ("gcc\n", "200 (gcc) R 1 1 1 0 -1 0 0 0 0 0 500 100 0 0 20 0 1 0 1 1 4096 0\n"),
            201: ("python3\n", "201 (python3) S 1 1 1 0 -1 0 0 0 0 0 120 30 0 0 20 0 1 0 1 1 8192 0\n"),
        }
    )

    def _read_text(path: str) -> Optional[str]:
        if path == "/proc/stat":
            idx = min(stat_idx[0], len(stat_list) - 1)
            stat_idx[0] += 1
            tot, idle = stat_list[idx]
            busy = max(0, tot - idle)
            return f"cpu  {busy} 0 0 {idle} 0 0 0 0 0 0\n"
        if path == "/proc/loadavg":
            return loadavg
        if path == "/sys/class/power_supply/AC0/online":
            return ac_online
        if path == f"/proc/{os.getpid()}/stat":
            idx = min(self_idx[0], len(self_list) - 1)
            self_idx[0] += 1
            st = self_list[idx]
            return f"{os.getpid()} (py) R 1 1 1 0 -1 0 0 0 0 0 {st} 0 0 0 20 0 1 0 1 1 100 0\n"
        if path.startswith("/proc/") and path.endswith("/stat"):
            pid = int(path.split("/")[2])
            entry = procs.get(pid)
            return None if entry is None else entry[1]
        if path.startswith("/proc/") and path.endswith("/comm"):
            pid = int(path.split("/")[2])
            entry = procs.get(pid)
            return None if entry is None else entry[0]
        return None

    def _list_pids() -> List[int]:
        return sorted([os.getpid()] + list(procs.keys()))

    def _run_cmd(argv: Sequence[str]) -> Tuple[int, str]:
        if argv[0] == "hyprctl":
            return hypr_rc, hypr_out
        if argv[0] == "nvidia-smi" and "--query-compute-apps" in argv[1]:
            return gpu_apps_rc, gpu_apps_out
        if argv[0] == "nvidia-smi" and "--query-gpu" in argv[1]:
            return gpu_tel_rc, gpu_tel_out
        return 127, ""

    return hcs.LinuxHostCollector(
        read_text=_read_text,
        list_proc_pids=_list_pids,
        run_cmd=_run_cmd,
        cpu_count=cpu_count,
        sleep=lambda _s: None,
        enable_gpu_probe=enable_gpu_probe,
        enable_foreground_probe=enable_foreground_probe,
    )


def _resign_env(env: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(env)
    out["environment_sha256"] = hcs.canonical_sha256(out, exclude_key="environment_sha256")
    return out


def _resign_receipt(rec: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(rec)
    out["result_sha256"] = hcs.canonical_sha256(out, exclude_key="result_sha256")
    return out


def _build_sample_receipt(
    *,
    arm_name: str = "quiet_arm",
    values: Optional[List[Fraction]] = None,
    ac_online: Optional[str] = "1\n",
    loadavg: str = "1.60 1.40 1.20 1/500 9999\n",
    stat_series: Optional[List[Tuple[int, int]]] = None,
    gpu_apps_rc: int = 0,
    gpu_apps_out: str = "",
    gpu_tel_rc: int = 0,
    gpu_tel_out: str = "2, 210, 55, 0x0000000000000001\n",
    thresholds: Optional[Dict[str, Any]] = None,
    metric_name: str = "ops_per_sec",
    metric_unit: str = "ops/s",
) -> Dict[str, Any]:
    col = _make_mock_collector(
        ac_online=ac_online,
        loadavg=loadavg,
        stat_series=stat_series if stat_series is not None else [(1000, 900), (2000, 1800), (3000, 2700)],
        gpu_apps_rc=gpu_apps_rc,
        gpu_apps_out=gpu_apps_out,
        gpu_tel_rc=gpu_tel_rc,
        gpu_tel_out=gpu_tel_out,
    )
    pre = col.capture_snapshot(phase="pre")
    samp, t1, i1, s1 = col.collect_in_run_sample(
        prev_cpu_total=pre["cpu_jiffies_total"],
        prev_cpu_idle=pre["cpu_jiffies_idle"],
        prev_self_ticks=pre["self_cpu_ticks"],
        exclude_pids={os.getpid()},
    )
    _ = (t1, i1, s1)
    post = col.capture_snapshot(phase="post")
    env = hcs.build_environment_block(
        pre_snapshot=pre,
        post_snapshot=post,
        in_run_samples=[samp],
        thresholds=thresholds,
    )
    vals = values if values is not None else [Fraction(100, 1), Fraction(102, 1), Fraction(104, 1)]
    return hcs.bind_receipt_with_environment(
        arm_name=arm_name,
        metric_name=metric_name,
        metric_unit=metric_unit,
        repeat_values_q=vals,
        environment=env,
    )


class TestHostContentionSentinelR5(unittest.TestCase):
    def assertSentinelCode(self, code: str, fn: Any, *args: Any, **kwargs: Any) -> None:
        with self.assertRaises(hcs.SentinelError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_sanitize_rational_and_energy_policy(self) -> None:
        self.assertEqual(hcs.sanitize_proc_name(123), "unknown")
        self.assertEqual(hcs.sanitize_proc_name("   "), "unknown")
        self.assertEqual(hcs.sanitize_proc_name("/usr/bin/python3.13"), "python3.13")
        self.assertEqual(hcs.sanitize_proc_name("C:\\Apps\\my app@1"), "my_app_1")
        self.assertEqual(hcs.sanitize_proc_name("///@@@"), "unknown")
        self.assertEqual(len(hcs.sanitize_proc_name("a" * 64)), 32)

        self.assertEqual(hcs.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(hcs.parse_q("-5/2"), Fraction(-5, 2))
        self.assertEqual(hcs.parse_q("0/1"), Fraction(0, 1))
        self.assertSentinelCode("BAD_RATIONAL", hcs.parse_q, 1)
        self.assertSentinelCode("BAD_RATIONAL", hcs.parse_q, "3/0")
        self.assertSentinelCode("BAD_RATIONAL", hcs.parse_q, "2/4")
        self.assertSentinelCode("BAD_RATIONAL", hcs.parse_q, "+1/2")

        self.assertFalse(hcs.has_forbidden_energy_key({"ok": [1, {"safe": 2}]}))
        self.assertTrue(hcs.has_forbidden_energy_key({"mJ_per_tok": 1.2}))
        self.assertTrue(hcs.has_forbidden_energy_key({"nested": [{"cuda_graph_mj_per_tok": 20.0}]}))
        self.assertTrue(hcs.has_forbidden_energy_key({1: {"mean_watts": 30.0}}))

        self.assertTrue(hcs._is_strict_finite_num(1))
        self.assertTrue(hcs._is_strict_finite_num(1.5))
        self.assertFalse(hcs._is_strict_finite_num(True))
        self.assertFalse(hcs._is_strict_finite_num(float("nan")))
        self.assertFalse(hcs._is_strict_finite_num(float("inf")))

    def test_02_thresholds_and_exact_boundaries(self) -> None:
        cfg = hcs.validate_thresholds()
        self.assertEqual(cfg["min_repeats"], 3)
        boundary_ok = dict(cfg)
        boundary_ok["max_bg_cpu_util_ratio_q"] = "1/1"
        boundary_ok["max_external_gpu_util_pct"] = 0
        boundary_ok["max_gpu_temp_c"] = 30
        self.assertEqual(hcs.validate_thresholds(boundary_ok)["max_gpu_temp_c"], 30)
        boundary_hi = dict(cfg)
        boundary_hi["max_external_gpu_util_pct"] = 100
        boundary_hi["max_gpu_temp_c"] = 105
        self.assertEqual(hcs.validate_thresholds(boundary_hi)["max_gpu_temp_c"], 105)

        bad = dict(cfg)
        bad["extra"] = 1
        self.assertSentinelCode("THRESH_KEYS", hcs.validate_thresholds, bad)
        for key, val, code in [
            ("max_cpu_load_ratio_q", "0/1", "THRESH_RANGE"),
            ("max_bg_cpu_util_ratio_q", "0/1", "THRESH_RANGE"),
            ("max_bg_cpu_util_ratio_q", "11/10", "THRESH_RANGE"),
            ("max_external_gpu_util_pct", -1, "THRESH_RANGE"),
            ("max_external_gpu_util_pct", 101, "THRESH_RANGE"),
            ("max_external_gpu_util_pct", True, "THRESH_RANGE"),
            ("max_gpu_temp_c", 29, "THRESH_RANGE"),
            ("max_gpu_temp_c", 106, "THRESH_RANGE"),
            ("max_gpu_temp_c", False, "THRESH_RANGE"),
            ("min_repeats", 2, "THRESH_MIN_REPEATS"),
            ("min_repeats", True, "THRESH_MIN_REPEATS"),
            ("require_ac_online", 1, "THRESH_BOOL"),
            ("allow_external_gpu_apps", 0, "THRESH_BOOL"),
            ("allow_gpu_throttle", "no", "THRESH_BOOL"),
        ]:
            mut = dict(cfg)
            mut[key] = val
            self.assertSentinelCode(code, hcs.validate_thresholds, mut)

    def test_03_parsers_and_collector_branches(self) -> None:
        self.assertEqual(hcs._parse_proc_stat_cpu("cpu  10 2 3 80 5\n"), (100, 85))
        self.assertEqual(hcs._parse_proc_stat_cpu("cpu  10 2 3 80\n"), (95, 80))
        self.assertSentinelCode("PROC_STAT_PARSE", hcs._parse_proc_stat_cpu, "cpu  10 2 3\n")
        self.assertSentinelCode("PROC_STAT_PARSE", hcs._parse_proc_stat_cpu, "intr 123\n")

        self.assertEqual(hcs._parse_loadavg("1.50 2.00 0.25 1/10 99"), (Fraction(3, 2), Fraction(2, 1), Fraction(1, 4)))
        self.assertEqual(hcs._parse_loadavg("1.50 2.00 0.25"), (Fraction(3, 2), Fraction(2, 1), Fraction(1, 4)))
        self.assertSentinelCode("LOADAVG_PARSE", hcs._parse_loadavg, "1.50 2.00")
        self.assertSentinelCode("LOADAVG_PARSE", hcs._parse_loadavg, "NaN 1.0 1.0")

        self.assertIsNone(hcs._parse_pid_stat("1 x R " + " ".join(["0"] * 25)))
        self.assertIsNone(hcs._parse_pid_stat(") R " + " ".join(["0"] * 25)))
        self.assertIsNone(hcs._parse_pid_stat("1 (x) R 1 2 3"))
        self.assertIsNone(hcs._parse_pid_stat("1 (x) R " + " ".join(["bad"] * 22)))
        self.assertEqual(
            hcs._parse_pid_stat("200 (a b) R 1 1 1 0 -1 0 0 0 0 0 50 10 0 0 20 0 1 0 1 1 2048"),
            (60, 2048),
        )

        apps = hcs._parse_gpu_compute_apps(
            "\n10, /opt/bin/python, 512\n11, bad\n12, /bin/x, badmem\n13, /usr/bin/train, 1024\n",
            exclude_pids={10},
        )
        self.assertEqual(apps, [{"pid": 13, "proc": "train", "used_memory_mib": 1024}])

        self.assertEqual(
            hcs._parse_gpu_telemetry("\n12, 1500, 72, 0x0000000000000020\n"),
            {
                "gpu_util_pct": 12,
                "gpu_sm_clock_mhz": 1500,
                "gpu_temp_c": 72,
                "gpu_throttle_mask": 0x20,
                "gpu_fault_throttled": True,
            },
        )
        self.assertFalse(hcs._parse_gpu_telemetry("0, 210, 50, 0x0000000000000003")["gpu_fault_throttled"])
        self.assertIsNone(hcs._parse_gpu_telemetry("   \n"))
        self.assertIsNone(hcs._parse_gpu_telemetry("12, 1500"))
        self.assertIsNone(hcs._parse_gpu_telemetry("bad, 1500, 72, 0x1"))

        self.assertSentinelCode("BAD_CPU_COUNT", hcs.LinuxHostCollector, cpu_count=0)
        self.assertSentinelCode("BAD_CPU_COUNT", hcs.LinuxHostCollector, cpu_count=True)

        self.assertEqual(_make_mock_collector(ac_online="1\n").read_ac_online(), True)
        self.assertEqual(_make_mock_collector(ac_online="0\n").read_ac_online(), False)
        self.assertIsNone(_make_mock_collector(ac_online=None).read_ac_online())
        self.assertIsNone(_make_mock_collector(ac_online="2\n").read_ac_online())

        self.assertEqual(_make_mock_collector(enable_foreground_probe=False).read_foreground_app(), "unavailable")
        self.assertEqual(_make_mock_collector(hypr_rc=1).read_foreground_app(), "unavailable")
        self.assertEqual(_make_mock_collector(hypr_out="not-json").read_foreground_app(), "unavailable")
        self.assertEqual(_make_mock_collector(hypr_out="[]").read_foreground_app(), "unavailable")
        self.assertEqual(_make_mock_collector(hypr_out='{"initialClass": "/bin/alacritty"}').read_foreground_app(), "alacritty")
        self.assertEqual(_make_mock_collector(hypr_out='{"title": "SECRET"}').read_foreground_app(), "unavailable")
        self.assertEqual(_make_mock_collector().read_foreground_app(), "foot")

        self.assertEqual(_make_mock_collector(enable_gpu_probe=False).read_gpu_compute_apps(set()), ("unavailable", []))
        self.assertEqual(_make_mock_collector(gpu_apps_rc=1).read_gpu_compute_apps(set()), ("unavailable", []))
        self.assertEqual(_make_mock_collector(enable_gpu_probe=False).read_gpu_telemetry(), ("unavailable", None))
        self.assertEqual(_make_mock_collector(gpu_tel_rc=1).read_gpu_telemetry(), ("unavailable", None))
        self.assertEqual(_make_mock_collector(gpu_tel_out="bad\n").read_gpu_telemetry(), ("unavailable", None))

        missing_stat = hcs.LinuxHostCollector(read_text=lambda _p: None, cpu_count=4)
        self.assertSentinelCode("PROC_STAT_MISSING", missing_stat.read_cpu_and_load, set())
        missing_load = hcs.LinuxHostCollector(
            read_text=lambda p: "cpu  1 0 0 9 0\n" if p == "/proc/stat" else None,
            cpu_count=4,
        )
        self.assertSentinelCode("LOADAVG_MISSING", missing_load.read_cpu_and_load, set())

        # Missing & malformed per-pid /proc/<pid>/stat branches and dt_total == 0 branch
        col_weird = _make_mock_collector(
            stat_series=[(1000, 900), (1000, 900)],
            extra_procs={
                300: ("gone\n", None),  # type: ignore[dict-item]
                301: ("bad\n", "badstat"),
                302: ("ok\n", "302 (ok) S 1 1 1 0 -1 0 0 0 0 0 10 5 0 0 20 0 1 0 1 1 512 0\n"),
            },
        )
        snap = col_weird.capture_snapshot(phase="pre", top_k=1)
        self.assertEqual(snap["process_count_observed"], 1)
        self.assertEqual(len(snap["top_cpu_processes"]), 1)
        self.assertSentinelCode("SNAPSHOT_PHASE", col_weird.capture_snapshot, phase="mid")
        self.assertSentinelCode("SNAPSHOT_TOPK", col_weird.capture_snapshot, phase="pre", top_k=0)
        self.assertSentinelCode("SNAPSHOT_TOPK", col_weird.capture_snapshot, phase="pre", top_k=21)
        self.assertSentinelCode("SNAPSHOT_TOPK", col_weird.capture_snapshot, phase="pre", top_k=True)
        # Also cover read_cpu_and_load with missing / malformed self pid stat
        self.assertEqual(col_weird.read_cpu_and_load({300, 301, 302})["self_cpu_ticks"], 15)
        samp0, _, _, _ = col_weird.collect_in_run_sample(
            prev_cpu_total=1000,
            prev_cpu_idle=900,
            prev_self_ticks=10,
            exclude_pids={os.getpid()},
        )
        self.assertEqual(samp0["bg_cpu_util_ratio_q"], "0/1")

        # Real read-only OS defaults smoke check (zero cmdline/title reads)
        self.assertIsNone(hcs._default_read_text("/proc/0/nonexistent_s128_probe"))
        self.assertGreater(len(hcs._default_list_proc_pids()), 0)
        self.assertEqual(hcs._default_list_proc_pids("/nonexistent_s128_proc"), [])
        self.assertGreaterEqual(hcs.LinuxHostCollector().cpu_count, 1)
        rc_bad, _ = hcs._default_run_cmd(["nonexistent_s128_binary_xyz"])
        self.assertEqual(rc_bad, 127)
        rc_ok, out_ok = hcs._default_run_cmd([sys.executable, "-I", "-B", "-c", "print('ok')"])
        self.assertEqual((rc_ok, out_ok.strip()), (0, "ok"))

    def test_04_spread_and_quantiles_pure_q(self) -> None:
        self.assertSentinelCode("EMPTY_SAMPLES", hcs.exact_quantile_q, [], 1, 2)
        self.assertSentinelCode("EMPTY_SAMPLES", hcs.compute_spread_stats_q, [])
        self.assertSentinelCode("NONPOSITIVE_MEDIAN", hcs.compute_spread_stats_q, [Fraction(0, 1), Fraction(0, 1)])
        st1 = hcs.compute_spread_stats_q([Fraction(7, 1)])
        self.assertEqual(st1["median_q"], "7/1")
        self.assertEqual(st1["iqr_q"], "0/1")
        # Even-length interpolation (n=4) and odd-length exact index (n=5)
        st4 = hcs.compute_spread_stats_q([Fraction(10, 1), Fraction(20, 1), Fraction(30, 1), Fraction(40, 1)])
        self.assertEqual(st4["median_q"], "25/1")
        self.assertEqual(st4["q1_q"], "35/2")
        self.assertEqual(st4["q3_q"], "65/2")
        self.assertEqual(st4["iqr_q"], "15/1")
        self.assertEqual(st4["mad_q"], "10/1")
        self.assertEqual(st4["rel_iqr_q"], "3/5")
        st5 = hcs.compute_spread_stats_q([Fraction(2, 1), Fraction(4, 1), Fraction(6, 1), Fraction(8, 1), Fraction(10, 1)])
        self.assertEqual(st5["median_q"], "6/1")
        self.assertEqual(st5["iqr_q"], "4/1")
        self.assertEqual(st5["mad_q"], "2/1")

    def test_05_environment_verification_and_all_contention_triggers(self) -> None:
        # Quiet receipt on AC with GPU available & clean
        rec_q = _build_sample_receipt()
        hcs.verify_bound_receipt(rec_q)
        self.assertFalse(rec_q["environment"]["contended"])
        self.assertEqual(rec_q["environment"]["power_band"], "ac")
        self.assertEqual(rec_q["environment"]["contention_reasons"], [])

        # Exact threshold boundary values must NOT trip contention (> not >=)
        rec_edge = _build_sample_receipt(
            loadavg="8.00 8.00 8.00 1/500 9999\n",  # 8/16 == 1/2 == max_cpu_load_ratio_q
            stat_series=[(1000, 900), (2000, 1490), (3000, 2000)],  # dt=1000, idle=590, self=10 => busy=400 => 2/5
            gpu_tel_out="5, 1200, 80, 0x0000000000000001\n",
        )
        hcs.verify_bound_receipt(rec_edge)
        self.assertFalse(rec_edge["environment"]["contended"])

        # Trigger ALL 7 contention reasons simultaneously
        rec_all_bad = _build_sample_receipt(
            ac_online="0\n",
            loadavg="9.00 9.00 9.00 1/500 9999\n",
            stat_series=[(1000, 900), (2000, 1400), (3000, 1800)],
            gpu_apps_out="999, /usr/bin/blender, 2048\n",
            gpu_tel_out="40, 900, 85, 0x0000000000000024\n",
        )
        hcs.verify_bound_receipt(rec_all_bad)
        self.assertTrue(rec_all_bad["environment"]["contended"])
        self.assertEqual(rec_all_bad["environment"]["power_band"], "battery")
        self.assertEqual(
            rec_all_bad["environment"]["contention_reasons"],
            [
                "ac_power_lost_or_unknown",
                "cpu_load_ratio_exceeded",
                "bg_cpu_util_exceeded",
                "external_gpu_apps_present",
                "external_gpu_util_exceeded",
                "gpu_temp_exceeded",
                "gpu_throttle_active",
            ],
        )

        # Allow battery / external GPU apps / GPU throttle flags enabled -> clears those 3 reasons
        permissive = dict(hcs.DEFAULT_THRESHOLDS)
        permissive["require_ac_online"] = False
        permissive["allow_external_gpu_apps"] = True
        permissive["allow_gpu_throttle"] = True
        rec_perm = _build_sample_receipt(
            ac_online=None,
            gpu_apps_out="999, /usr/bin/blender, 2048\n",
            gpu_tel_out="2, 1200, 60, 0x0000000000000020\n",
            thresholds=permissive,
        )
        hcs.verify_bound_receipt(rec_perm)
        self.assertFalse(rec_perm["environment"]["contended"])
        self.assertEqual(rec_perm["environment"]["power_band"], "unknown")

        # CPU-only host (GPU unavailable)
        rec_cpu_only = _build_sample_receipt(gpu_apps_rc=127, gpu_tel_rc=127)
        hcs.verify_bound_receipt(rec_cpu_only)
        self.assertEqual(rec_cpu_only["environment"]["in_run_summary"]["gpu_status"], "unavailable")

        # Snapshot verification failures
        col = _make_mock_collector()
        pre = col.capture_snapshot(phase="pre")
        post = col.capture_snapshot(phase="post")
        self.assertSentinelCode("SNAPSHOT_TYPE", hcs.verify_snapshot, "bad", expected_phase="pre")
        for code, mut in [
            ("SNAPSHOT_SCHEMA", lambda d: d.__setitem__("schema_version", "bad")),
            ("SNAPSHOT_PHASE", lambda d: d.__setitem__("phase", "post")),
            ("SNAPSHOT_CPU_COUNT", lambda d: d.__setitem__("cpu_count", 0)),
            ("SNAPSHOT_CPU_COUNT", lambda d: d.__setitem__("cpu_count", True)),
            ("SNAPSHOT_SHA_FORMAT", lambda d: d.__setitem__("snapshot_sha256", "xyz")),
            ("SNAPSHOT_SHA_MISMATCH", lambda d: d.__setitem__("process_count_observed", 999999)),
        ]:
            s = copy.deepcopy(pre)
            mut(s)
            self.assertSentinelCode(code, hcs.verify_snapshot, s, expected_phase="pre")

        # build_environment_block guards
        post_diff_cpu = _make_mock_collector(cpu_count=8).capture_snapshot(phase="post")
        self.assertSentinelCode(
            "ENV_CPU_COUNT_MISMATCH",
            hcs.build_environment_block,
            pre_snapshot=pre,
            post_snapshot=post_diff_cpu,
            in_run_samples=[],
        )
        self.assertSentinelCode(
            "ENV_NO_SAMPLES",
            hcs.build_environment_block,
            pre_snapshot=pre,
            post_snapshot=post,
            in_run_samples=[],
        )

        # Environment tamper matrix
        env_ok = rec_q["environment"]
        self.assertSentinelCode("ENV_TYPE", hcs.verify_environment_block, [])
        tamper_cases = [
            ("ENV_SCHEMA", False, lambda e: e.__setitem__("schema_version", "bad")),
            ("ENV_ENERGY_POLICY", True, lambda e: e.__setitem__("energy_power_status", "CLAIMED")),
            ("ENV_ENERGY_POLICY", True, lambda e: e.__setitem__("mj_per_tok", 1.2)),
            ("ENV_HASH_FORMAT", False, lambda e: e.__setitem__("pre_snapshot_sha256", "short")),
            ("ENV_HASH_FORMAT", False, lambda e: e.__setitem__("environment_sha256", 123)),
            ("ENV_HASH_MISMATCH", False, lambda e: e.__setitem__("contended", True)),
            ("ENV_STRICT_TYPES", True, lambda e: e.__setitem__("ac_online_all", 1)),
            ("ENV_STRICT_TYPES", True, lambda e: e.__setitem__("external_gpu_apps_detected", 0)),
            ("ENV_STRICT_TYPES", True, lambda e: e.__setitem__("contended", 0)),
            ("ENV_STRICT_TYPES", True, lambda e: e.__setitem__("cpu_load_max_ratio", True)),
            ("ENV_STRICT_TYPES", True, lambda e: e.__setitem__("bg_cpu_util_max_ratio", "0.1")),
            ("ENV_SUMMARY_TYPE", True, lambda e: e.__setitem__("in_run_summary", [])),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("sample_count", 0)),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("sample_count", True)),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("ac_online_observations", -1)),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("external_gpu_apps_max", False)),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("gpu_throttle_fault_any", 0)),
            ("ENV_SUMMARY_MISMATCH", True, lambda e: e["in_run_summary"].__setitem__("cpu_load_ratio_max_q", "1/100")),
            ("ENV_SUMMARY_MISMATCH", True, lambda e: e["in_run_summary"].__setitem__("bg_cpu_util_max_q", "1/100")),
            ("ENV_FLOAT_MISMATCH", True, lambda e: e.__setitem__("cpu_load_max_ratio", 0.99)),
            ("ENV_FLOAT_MISMATCH", True, lambda e: e.__setitem__("bg_cpu_util_max_ratio", 0.99)),
            ("ENV_POWER_BAND", True, lambda e: e["in_run_summary"].__setitem__("ac_online_observations", 99)),
            (
                "ENV_AC_ALL_MISMATCH",
                True,
                lambda e: (
                    e["in_run_summary"].__setitem__("ac_online_observations", 2),
                    e["in_run_summary"].__setitem__("ac_offline_observations", 1),
                    e.__setitem__("power_band", "battery"),
                ),
            ),
            ("ENV_POWER_BAND", True, lambda e: e.__setitem__("power_band", "battery")),
            ("ENV_GPU_STATUS", True, lambda e: e["in_run_summary"].__setitem__("gpu_status", "maybe")),
            ("ENV_STRICT_TYPES", True, lambda e: e["in_run_summary"].__setitem__("gpu_temp_max_c", 55.0)),
            ("ENV_GPU_APPS_MISMATCH", True, lambda e: e["in_run_summary"].__setitem__("external_gpu_apps_max", 2)),
            ("ENV_CONTENTION_MISMATCH", True, lambda e: e.__setitem__("contention_reasons", ["fake"])),
            ("ENV_CONTENTION_MISMATCH", True, lambda e: e.__setitem__("contended", True)),
        ]
        for code, resign, mut in tamper_cases:
            e = copy.deepcopy(env_ok)
            mut(e)
            if resign:
                e = _resign_env(e)
            self.assertSentinelCode(code, hcs.verify_environment_block, e)

    def test_06_receipt_binding_comparison_and_stratification(self) -> None:
        base = _build_sample_receipt(arm_name="base", values=[Fraction(100, 1), Fraction(102, 1), Fraction(104, 1)])
        cand = _build_sample_receipt(arm_name="cand", values=[Fraction(200, 1), Fraction(204, 1), Fraction(208, 1)])
        overlap = _build_sample_receipt(arm_name="overlap", values=[Fraction(101, 1), Fraction(103, 1), Fraction(105, 1)])
        contended = _build_sample_receipt(
            arm_name="contended",
            stat_series=[(1000, 900), (2000, 1100), (3000, 1200)],
            values=[Fraction(70, 1), Fraction(75, 1), Fraction(80, 1)],
        )
        batt = _build_sample_receipt(arm_name="batt", ac_online="0\n", values=[Fraction(80, 1), Fraction(82, 1), Fraction(84, 1)])

        # bind_receipt_with_environment guards
        self.assertSentinelCode(
            "RECEIPT_MIN_REPEATS",
            hcs.bind_receipt_with_environment,
            arm_name="x",
            metric_name="ops",
            metric_unit="ops/s",
            repeat_values_q=[Fraction(1, 1), Fraction(2, 1)],
            environment=base["environment"],
        )
        self.assertSentinelCode(
            "RECEIPT_BAD_VALUE",
            hcs.bind_receipt_with_environment,
            arm_name="x",
            metric_name="ops",
            metric_unit="ops/s",
            repeat_values_q=[Fraction(0, 1), Fraction(2, 1), Fraction(3, 1)],
            environment=base["environment"],
        )
        self.assertSentinelCode(
            "RECEIPT_BAD_VALUE",
            hcs.bind_receipt_with_environment,
            arm_name="x",
            metric_name="ops",
            metric_unit="ops/s",
            repeat_values_q=[1, Fraction(2, 1), Fraction(3, 1)],  # type: ignore[list-item]
            environment=base["environment"],
        )
        self.assertSentinelCode(
            "RECEIPT_ENERGY_POLICY",
            hcs.bind_receipt_with_environment,
            arm_name="x",
            metric_name="ops",
            metric_unit="ops/s",
            repeat_values_q=[Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
            environment=base["environment"],
            metadata={"mean_watts": 45.0},
        )
        self.assertSentinelCode(
            "RECEIPT_ENERGY_POLICY",
            hcs.bind_receipt_with_environment,
            arm_name="x",
            metric_name="mj_per_tok",
            metric_unit="mJ/tok",
            repeat_values_q=[Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
            environment=base["environment"],
        )

        # verify_bound_receipt tamper matrix
        self.assertSentinelCode("RECEIPT_TYPE", hcs.verify_bound_receipt, "not-a-dict")
        for code, resign, mut in [
            ("RECEIPT_SCHEMA", False, lambda r: r.__setitem__("schema_version", "bad")),
            ("RECEIPT_ENERGY_POLICY", True, lambda r: r.__setitem__("energy_power_status", "CLAIMED")),
            ("RECEIPT_ENERGY_POLICY", True, lambda r: r["metadata"].__setitem__("mj_per_tok", 0.5)),
            ("RECEIPT_SHA_FORMAT", False, lambda r: r.__setitem__("result_sha256", "bad")),
            ("RECEIPT_SHA_MISMATCH", False, lambda r: r.__setitem__("arm_name", "forged")),
            ("RECEIPT_VALUES_TYPE", True, lambda r: r.__setitem__("repeat_values_q", "1/1")),
            ("RECEIPT_MIN_REPEATS", True, lambda r: r.__setitem__("repeat_values_q", ["1/1", "2/1"])),
            ("RECEIPT_BAD_VALUE", True, lambda r: r.__setitem__("repeat_values_q", ["0/1", "2/1", "3/1"])),
            ("RECEIPT_SPREAD_MISMATCH", True, lambda r: r["spread"].__setitem__("median_q", "999/1")),
        ]:
            r = copy.deepcopy(base)
            mut(r)
            if resign:
                r = _resign_receipt(r)
            self.assertSentinelCode(code, hcs.verify_bound_receipt, r)

        # Same-band comparisons (both cand > base and base > cand, plus overlapping)
        cmp_up = hcs.compare_bound_receipts(base, cand)
        self.assertEqual(cmp_up["status"], "COMPARABLE_SAME_BAND")
        self.assertEqual(cmp_up["ratio_q"], "2/1")
        self.assertEqual(cmp_up["delta_q"], "102/1")
        self.assertTrue(cmp_up["non_overlapping_iqr"])

        cmp_down = hcs.compare_bound_receipts(cand, base)
        self.assertEqual(cmp_down["ratio_q"], "1/2")
        self.assertTrue(cmp_down["non_overlapping_iqr"])

        cmp_ov = hcs.compare_bound_receipts(base, overlap)
        self.assertFalse(cmp_ov["non_overlapping_iqr"])

        # Metric/unit mismatch
        diff_metric = _build_sample_receipt(metric_name="other_metric")
        diff_unit = _build_sample_receipt(metric_unit="tok/s")
        self.assertSentinelCode("COMPARE_METRIC_MISMATCH", hcs.compare_bound_receipts, base, diff_metric)
        self.assertSentinelCode("COMPARE_METRIC_MISMATCH", hcs.compare_bound_receipts, base, diff_unit)

        # Cross-band fail-closed vs allow_stratified=True
        self.assertSentinelCode("COMPARE_BAND_MISMATCH", hcs.compare_bound_receipts, base, contended)
        self.assertSentinelCode("COMPARE_BAND_MISMATCH", hcs.compare_bound_receipts, base, batt)
        strat_cmp = hcs.compare_bound_receipts(base, contended, allow_stratified=True)
        self.assertEqual(strat_cmp["status"], "STRATIFIED_UNCOMPARABLE")
        self.assertIsNone(strat_cmp["ratio_q"])

        # Stratification
        bands = hcs.stratify_receipts([contended, base, batt])
        self.assertEqual(list(bands.keys()), ["contended_ac", "contended_battery", "quiet_ac"])

    def test_07_monitored_arm_probe_and_cli_roundtrip(self) -> None:
        col = _make_mock_collector(
            stat_series=[(1000, 900), (2000, 1800), (3000, 2700), (4000, 3600)],
        )
        self.assertSentinelCode(
            "ARM_MIN_REPEATS",
            hcs.run_monitored_arm,
            arm_name="short",
            metric_name="ops",
            metric_unit="ops/s",
            n_repeats=2,
            workload_fn=lambda: Fraction(10, 1),
            collector=col,
        )
        self.assertSentinelCode(
            "ARM_MIN_REPEATS",
            hcs.run_monitored_arm,
            arm_name="boolrep",
            metric_name="ops",
            metric_unit="ops/s",
            n_repeats=True,  # type: ignore[arg-type]
            workload_fn=lambda: Fraction(10, 1),
            collector=col,
        )
        rec = hcs.run_monitored_arm(
            arm_name="mock_monitored",
            metric_name="ops",
            metric_unit="ops/s",
            n_repeats=3,
            workload_fn=lambda: Fraction(50, 1),
            collector=col,
            sample_interval_s=0.0,
        )
        hcs.verify_bound_receipt(rec)

        # Also cover fallback sample branch when background sampler does not emit before stop
        slow_col = _make_mock_collector(stat_series=[(1000, 900), (2000, 1800), (3000, 2700)])
        gate_col = hcs.LinuxHostCollector(
            read_text=slow_col.read_text,
            list_proc_pids=slow_col.list_proc_pids,
            run_cmd=slow_col.run_cmd,
            cpu_count=16,
            sleep=lambda _s: None,
        )
        rec_fast = hcs.run_monitored_arm(
            arm_name="fast_arm",
            metric_name="ops",
            metric_unit="ops/s",
            n_repeats=3,
            workload_fn=lambda: Fraction(75, 1),
            collector=gate_col,
            sample_interval_s=0.001,
        )
        hcs.verify_bound_receipt(rec_fast)

        # Probe verification and tamper matrix (plus CLI --verify-probe & --run-live-probe & help)
        quiet = _build_sample_receipt(arm_name="quiet", values=[Fraction(100, 1), Fraction(105, 1), Fraction(110, 1)])
        cont = _build_sample_receipt(
            arm_name="cont",
            stat_series=[(1000, 900), (2000, 1100), (3000, 1200)],
            values=[Fraction(60, 1), Fraction(65, 1), Fraction(70, 1)],
        )
        probe: Dict[str, Any] = {
            "schema_version": hcs.PROBE_SCHEMA,
            "energy_power_status": hcs.ENERGY_POLICY_STATUS,
            "cpu_count": 16,
            "n_repeats_per_band": 3,
            "synthetic_burner_workers": 2,
            "quiet_receipt": quiet,
            "contended_receipt": cont,
            "cross_band_comparison": hcs.compare_bound_receipts(quiet, cont, allow_stratified=True),
            "stratified_bands": hcs.stratify_receipts([quiet, cont]),
            "band_separation_verified": True,
        }
        probe["probe_sha256"] = hcs.canonical_sha256(probe)
        hcs.verify_live_probe(probe)

        self.assertSentinelCode("PROBE_TYPE", hcs.verify_live_probe, [])
        for code, resign, mut in [
            ("PROBE_SCHEMA", False, lambda p: p.__setitem__("schema_version", "bad")),
            ("PROBE_ENERGY_POLICY", True, lambda p: p.__setitem__("energy_power_status", "CLAIMED")),
            ("PROBE_ENERGY_POLICY", True, lambda p: p.__setitem__("mean_watts", 55.0)),
            ("PROBE_SHA_FORMAT", False, lambda p: p.__setitem__("probe_sha256", "bad")),
            ("PROBE_SHA_MISMATCH", False, lambda p: p.__setitem__("cpu_count", 99)),
            ("PROBE_CMP_MISMATCH", True, lambda p: p.__setitem__("cross_band_comparison", {})),
            ("PROBE_STRAT_MISMATCH", True, lambda p: p.__setitem__("stratified_bands", {})),
            ("PROBE_SEP_MISMATCH", True, lambda p: p.__setitem__("band_separation_verified", False)),
        ]:
            pm = copy.deepcopy(probe)
            mut(pm)
            if resign:
                pm["probe_sha256"] = hcs.canonical_sha256(pm, exclude_key="probe_sha256")
            self.assertSentinelCode(code, hcs.verify_live_probe, pm)

        # Also test band_separation_verified False when both arms are quiet
        quiet2 = _build_sample_receipt(arm_name="quiet2", values=[Fraction(90, 1), Fraction(95, 1), Fraction(100, 1)])
        probe_same: Dict[str, Any] = {
            "schema_version": hcs.PROBE_SCHEMA,
            "energy_power_status": hcs.ENERGY_POLICY_STATUS,
            "cpu_count": 16,
            "n_repeats_per_band": 3,
            "synthetic_burner_workers": 0,
            "quiet_receipt": quiet,
            "contended_receipt": quiet2,
            "cross_band_comparison": hcs.compare_bound_receipts(quiet, quiet2, allow_stratified=True),
            "stratified_bands": hcs.stratify_receipts([quiet, quiet2]),
            "band_separation_verified": False,
        }
        probe_same["probe_sha256"] = hcs.canonical_sha256(probe_same)
        hcs.verify_live_probe(probe_same)

        # Live CPU hash micro-workload smoke check + run_live_contention_probe with 0 burners
        ops_q = hcs._cpu_hash_workload(rounds=10)
        self.assertGreater(ops_q, Fraction(0))
        mock_probe = hcs.run_live_contention_probe(
            n_repeats=3,
            rounds_per_repeat=10,
            burner_workers=0,
            collector=_make_mock_collector(),
            workload_fn=lambda: Fraction(100, 1),
        )
        hcs.verify_live_probe(mock_probe)

        with tempfile.TemporaryDirectory() as td:
            p_path = os.path.join(td, "probe.json")
            with open(p_path, "w", encoding="utf-8") as fh:
                json.dump(probe, fh)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                self.assertEqual(hcs.main(["--verify-probe", p_path]), 0)
            self.assertEqual(json.loads(buf.getvalue())["status"], "PASS")
            out_path = os.path.join(td, "live_out.json")
            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                self.assertEqual(
                    hcs.main(["--run-live-probe", out_path, "--repeats", "3", "--rounds", "20", "--burners", "1"]),
                    0,
                )
            self.assertEqual(json.loads(buf2.getvalue())["status"], "WROTE")
            buf3 = io.StringIO()
            with contextlib.redirect_stdout(buf3):
                self.assertEqual(hcs.main(["--verify-probe", out_path]), 0)
            self.assertEqual(json.loads(buf3.getvalue())["status"], "PASS")
            buf4 = io.StringIO()
            with contextlib.redirect_stdout(buf4):
                self.assertEqual(hcs.main([]), 2)


if __name__ == "__main__":
    unittest.main()
