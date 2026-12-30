"""Blueprint E CPU preflight and offline, explicitly guarded GPU stages."""
import argparse
from datetime import datetime, timezone
import fcntl
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_e import CFG, HERE, ROOT, canonical, load_witness, offline, require, verify_base
from common_e import digest, emit, file_hash, read_json, verify_file, verify_operators, workspace_inventory

AUDIT = Path(CFG["workspace"]) / CFG["audit_log"]["path"]
READY = "READY_FOR_STAGE1_GPU"


def verify_scaffold():
    entries = set()
    for row in (HERE / "SHA256SUMS_E").read_text(encoding="utf-8").splitlines():
        sha, name = row.split("  ", 1)
        require(Path(name).name == name and name not in entries, "invalid scaffold manifest path")
        entries.add(name)
        verify_file(HERE / name, sha)
    mandatory = {path.name for path in HERE.glob("*.py")}
    mandatory.update({"stage1_e.json", "partitions_e.json.gz", "NOTICES.md", "LICENSE", "RSI_LICENSE.txt",
                      "EFMW_LICENSE.txt", "ROTATION_LICENSE.txt", "BLUEPRINT_E_SCAFFOLD_REPORT.md"})
    require(entries == mandatory, "incomplete or unexpected scaffold manifest entries")


def verify_audit(stream):
    pin = CFG["audit_log"]
    info = os.fstat(stream.fileno())
    current = AUDIT.stat(follow_symlinks=False)
    require(stat.S_ISREG(info.st_mode) and (info.st_dev, info.st_ino) == (current.st_dev, current.st_ino),
            "audit log is missing, redirected or replaced")
    stream.seek(0)
    prefix = stream.read(pin["prefix_bytes"])
    require(len(prefix) == pin["prefix_bytes"] and digest(prefix) == pin["prefix_sha256"], "audit log prefix drift")
    return pin["prefix_sha256"]


def verify_partition_contract(witness):
    cfg = CFG["data"]
    require(witness["complete"] is True and witness["overlap_64bytes"] == 0 and cfg["overlap_bytes"] == 64,
            "incomplete partition lock or 64-byte overlap")
    require(len(witness["prior"]) == len(cfg["historical"]) == 17, "historical lock coverage drift")
    require(witness["source_sha256"] == {key: pin["sha256"] for key, pin in cfg["sources"].items()},
            "partition source coverage drift")
    for key, expected in witness["source_sha256"].items():
        verify_file(cfg["sources"][key]["path"], expected)
    counts = {key: len(picks) for key, picks in witness["partitions"].items()}
    require(counts == dict(train_math=1000, train_sci=1000, train_code=373, cal_math=24, cal_sci=24,
                           cal_code=24, cal_gen=16, test_math=150, test_sci=150, test_code=150, test_gen=96),
            "approved split sizes drift")
    for name, sources in (("cal_gen", {"c4_validation": 8, "wiki_validation": 8}),
                          ("test_gen", {"c4_validation": 48, "wiki_test": 48}),
                          ("cal_code", {"mbpp_validation": 24}), ("test_code", {"mbpp_test": 150}),
                          ("train_code", {"mbpp_train": 373})):
        picks = witness["partitions"][name]
        require({pick["source"] for pick in picks} == set(sources)
                and all(sum(pick["source"] == key for pick in picks) == count for key, count in sources.items()),
                f"{name}: approved source mix drift")
    return counts


def verify_mbpp(witness, counts):
    mbpp_path = ROOT / "mbpp_reference_e.json"
    verify_file(mbpp_path, CFG["gates"]["mbpp_reference_sha256"])
    receipt = read_json(mbpp_path)
    require(receipt["witness_sha256"] == CFG["data"]["witness"]
            and receipt["verifier_sha256"] == file_hash(HERE / "mbpp_sandbox.py")
            and witness["complete"], "MBPP reference receipt drift")
    expected = {name: counts[name] for name in ("train_code", "cal_code", "test_code")}
    expected["official_full_train"] = 374
    results = receipt["partitions"]
    require(set(results) == set(expected), "incomplete MBPP reference gate")
    for name, total in expected.items():
        item = results[name]
        require(item["total"] == total and item["passed"] == total - len(item["failures"])
                and item["rate"] == item["passed"] / total >= CFG["gates"]["mbpp_reference_min"],
                f"{name}: MBPP reference gate failed")
    return {name: result["passed"] for name, result in results.items()}


def preflight(*, dry):
    offline(cpu=dry)
    verify_scaffold()
    base = verify_base(full=True)
    verify_operators()
    witness = load_witness()
    cfg = CFG["data"]
    for name, sha in cfg["historical"].items():
        verify_file(HERE.parent / name, sha)
    for path, sha in cfg["historical_sources"].items():
        verify_file(path, sha)
    counts = verify_partition_contract(witness)
    mbpp = verify_mbpp(witness, counts)
    require(CFG["operators"]["rsi"].get("weight_space_adaptation_approved") is True, "RSI adaptation approval missing")
    search = CFG["search"]
    require((search["coordinates"], search["deterministic_passes"], search["deterministic_proposals_per_representation"],
             search["seeded_passes"], search["seeded_proposals"], search["global_proposals"], search["total_proposals"])
            == (42, 2, 168, 3, 126, 125, 1721) and len(search["seeds"]) == 5
            and search["global_grid"] == [0.0, .25, .5, .75, 1.0]
            and CFG["eval"]["batch"] == 8 and CFG["eval"]["arms"] == 17
            and CFG["checkpoints"] == dict(adapters="adapters_e.json", freeze="freeze_e.json", evidence="evidence_e.json")
            and CFG["runtime"]["timeout_seconds"] == 3600, "approved run protocol drift")
    inventory = workspace_inventory()
    require(inventory == CFG["workspace_inventory_baseline"], "WEIGHTS=0 failed: workspace weight files changed")
    with AUDIT.open("rb") as stream:
        audit = verify_audit(stream)
    return witness, dict(status=CFG["status"], base_sha256=base, witness_sha256=cfg["witness"],
                         counts=counts, mbpp_reference_passes=mbpp, overlap_64bytes=witness["overlap_64bytes"],
                         historical_locks=len(witness["prior"]), audit_log_prefix_sha256=audit, WEIGHTS=0,
                         workspace_weight_suffixes=inventory)


def gpu_main(mode, witness):
    require(ROOT.resolve().is_relative_to(Path("[REDACTED_SECRET:unix_home_path]/hf-releases").resolve())
            and not ROOT.resolve().is_relative_to(Path(CFG["workspace"]).resolve()), "unsafe GPU output root")
    require(os.environ.get("CUDA_VISIBLE_DEVICES") not in ("", None), "explicitly select one CUDA device for a live run")
    ROOT.mkdir(parents=True, exist_ok=True)
    with (ROOT / ".blueprint_e.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fd = os.open(AUDIT, os.O_RDWR | os.O_APPEND | os.O_NOFOLLOW)
        with os.fdopen(fd, "a+b") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            verify_audit(stream)
            stamp = datetime.now(timezone.utc).isoformat()
            stream.write(f"\n- {stamp} Blueprint E {mode} passed offline preflight, starting RTX 3080 checks.\n".encode())
            stream.flush()
            os.fsync(stream.fileno())
        import gpu_e as gpu

        device = gpu.context()
        if mode in ("stage0_train", "run"):
            gpu.stage0(witness, device)
        if mode in ("stage1_search", "run"):
            gpu.stage1(witness, device)
        if mode in ("stage2_eval", "run"):
            gpu.stage2(witness, device)
            env = dict(os.environ, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1")
            final = ROOT / "decision_e.json"
            flag = "--measured" if final.exists() else "--verify-pending"
            subprocess.run([sys.executable, "-I", "-B", str(HERE / "zoo_replay_e.py"), flag],
                           env=env, check=True, timeout=240)
            if not final.exists():
                (ROOT / "decision_e.pending.json").replace(final)
            emit(ROOT / "measured_replay_verified_e.json", dict(decision_sha256=file_hash(final), byte_identical=True))
        gpu.stages_cleanup()


def timed_out(_signal, _frame):
    raise TimeoutError("Blueprint E reached its run timeout")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    for flag in ("dry-run", "stage0-train", "stage1-search", "stage2-eval", "run"):
        group.add_argument("--" + flag, action="store_true")
    group.add_argument("--cold-worker", nargs=2, help=argparse.SUPPRESS)
    parser.add_argument("--timeout", type=int, default=CFG["runtime"]["timeout_seconds"])
    args = parser.parse_args()
    if args.cold_worker:
        offline(cpu=True)
        from modeling_e import cold_worker

        request, response = args.cold_worker
        cold_worker(request, response)
        return 0
    require(args.timeout > 0, "timeout must be positive")
    signal.signal(signal.SIGALRM, timed_out)
    signal.alarm(args.timeout)
    try:
        witness, receipt = preflight(dry=args.dry_run)
        if args.dry_run:
            print(canonical(receipt).decode(), end="")
            return 0 if receipt["status"] == READY else 2
        require(receipt["status"] == READY and not CFG.get("blockers"), "GPU launch requires approved readiness status")
        mode = next(key for key in ("stage0_train", "stage1_search", "stage2_eval", "run") if getattr(args, key))
        gpu_main(mode, witness)
    finally:
        signal.alarm(0)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
