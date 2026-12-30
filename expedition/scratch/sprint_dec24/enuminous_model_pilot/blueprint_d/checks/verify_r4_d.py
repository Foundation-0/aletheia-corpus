"""Run fresh Python interpreters in all three offline R4 modes."""
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parents[1]
MODES = {"normal": ("-I", "-B"), "optimized": ("-I", "-O", "-B"), "werror": ("-I", "-B", "-W", "error")}


def verify():
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
    result = dict(status="PASS", environment={key: env[key] for key in (
        "CUDA_VISIBLE_DEVICES", "HF_HUB_OFFLINE", "PYTHONDONTWRITEBYTECODE")}, suites={})
    for name, script, mode in (("dry", "pilot_d_stage1.py", "--dry-run"),
                               ("zoo", "zoo_replay_d.py", "--fixtures")):
        records = {}
        for flag, args in MODES.items():
            path = HERE / "checks" / f"{name}_{flag}.json"
            with path.open("wb") as stdout, tempfile.TemporaryFile() as stderr:
                start = time.monotonic()
                argv = [sys.executable, *args, str(HERE / script), mode]
                redirect = [(os.POSIX_SPAWN_DUP2, stdout.fileno(), 1), (os.POSIX_SPAWN_DUP2, stderr.fileno(), 2)]
                pid = os.posix_spawn(sys.executable, argv, env, file_actions=redirect)
                _, status, usage = os.wait4(pid, 0)
                seconds = time.monotonic() - start
                stderr.seek(0)
                errors = stderr.read().decode("utf8", errors="replace")
            if os.waitstatus_to_exitcode(status) or errors:
                raise RuntimeError(f"{name}/{flag}: {errors or status}")
            raw = path.read_bytes()
            record = json.loads(raw)
            if record["status"] != "PASS" or (name == "dry" and (
                    record["torch_imported"] or seconds >= 10 or usage.ru_maxrss >= 500 * 1024)):
                raise ValueError(f"{name}/{flag} exceeded a CPU-only verification bound")
            records[flag] = dict(flags=args, seconds=round(seconds, 6), rss_kib=usage.ru_maxrss,
                                 sha256=hashlib.sha256(raw).hexdigest())
        if len({r["sha256"] for r in records.values()}) != 1:
            raise ValueError(f"{name}: R4 byte parity failed")
        result["suites"][name] = dict(byte_identical="3/3", runs=records)
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    verify()
