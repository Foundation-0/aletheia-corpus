"""Execute MBPP solutions in a fresh offline Linux namespace."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile


def extract_python(text):
    fenced = re.search(r"```(?:python|py)?[ \t]*\n(.*?)```", text, re.DOTALL | re.IGNORECASE)
    return (fenced.group(1) if fenced else text).strip()


def run_guest(path, result_path):
    with Path(path).open(encoding="utf-8") as stream:
        inputs = json.load(stream)
    resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    resource.setrlimit(resource.RLIMIT_FSIZE, (4096, 4096))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_NOFILE, (32, 32))
    resource.setrlimit(resource.RLIMIT_NPROC, (0, 0))
    # A separate scope for the guest prevents its global names from replacing these
    # already-compiled tests. Explicit optimize=0 preserves assertion semantics.
    ns = {"__name__": "__mbpp__"}
    tests = [compile(test, "<test>", "exec", optimize=0) for test in inputs["tests"]]
    try:
        exec(compile(inputs["setup"], "<setup>", "exec", optimize=0), ns)
        exec(compile(inputs["code"], "<candidate>", "exec", optimize=0), ns)
        for test in tests:
            exec(test, ns)
    except BaseException:
        return 2
    with Path(result_path).open("w", encoding="utf-8") as stream:
        json.dump(dict(passed=True), stream)
    return 0


def verify(code, tests, setup=""):
    if not code or not tests:
        return False
    unshare = shutil.which("bwrap")
    if not unshare:
        raise RuntimeError("MBPP requires bubblewrap with working user namespaces")
    worker = Path(__file__).resolve()
    with tempfile.TemporaryDirectory(prefix="lpi420-e-mbpp-") as temporary:
        request = Path(temporary) / "request.json"
        verdict = Path(temporary) / "verdict.json"
        verdict.touch(mode=0o600, exist_ok=False)
        request.write_text(json.dumps(dict(code=code, tests=tests, setup=setup)), encoding="utf-8")
        command = [
            unshare, "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv",
            "--tmpfs", "/", "--dir", "/usr/bin", "--ro-bind", "/usr/lib", "/usr/lib",
            "--ro-bind", "/usr/bin/python3", "/usr/bin/python3", "--symlink", "usr/lib", "/lib",
            "--symlink", "usr/lib", "/lib64", "--dev", "/dev",
            "--dir", "/work", "--ro-bind", str(worker), "/work/worker.py",
            "--ro-bind", str(request), "/work/request.json", "--bind", str(verdict), "/work/verdict.json",
            "--chdir", "/work", "--remount-ro", "/",
            "--", "/usr/bin/python3", "-I", "-B", "/work/worker.py", "--guest", "/work/request.json", "/work/verdict.json",
        ]
        try:
            result = subprocess.run(command, env={}, cwd=temporary, stdin=subprocess.DEVNULL,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3.0)
        except subprocess.TimeoutExpired:
            return False
        if result.returncode != 0:
            return False
        try:
            return json.loads(verdict.read_bytes()) == {"passed": True}
        except (UnicodeError, ValueError):
            return False


def reference_entry(row):
    return row["task_id"], verify(row["code"], row["test_list"], row["test_setup_code"])


def reference_check(examples):
    with ThreadPoolExecutor(max_workers=8) as pool:
        rows = list(pool.map(reference_entry, examples))
    failures = [task for task, passed in rows if not passed]
    return dict(total=len(rows), passed=len(rows) - len(failures), failures=failures,
                rate=(len(rows) - len(failures)) / len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--guest", nargs=2)
    mode.add_argument("--reference", action="store_true")
    args = parser.parse_args()
    if args.guest:
        request, result = args.guest
        raise SystemExit(run_guest(request, result))
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from build_partitions_e import iter_source, records
    from common_e import CFG, HERE, ROOT, emit, file_hash, load_witness, offline, require, verify_file

    offline(cpu=True)
    witness = load_witness()
    require(witness["complete"] and witness["overlap_64bytes"] == 0, "MBPP requires a complete partition lock")
    source = CFG["data"]["sources"]["mbpp_train"]
    verify_file(source["path"], source["sha256"])
    require(verify("def reference_probe(): return 1", ["assert reference_probe() == 1"])
            and not verify("def reference_probe(): return 0", ["assert reference_probe() == 1"]),
            "MBPP verifier failed its sandbox health check")
    results = {"official_full_train": reference_check(iter_source(source))}
    for partition in ("train_code", "cal_code", "test_code"):
        results[partition] = reference_check(records(witness, partition))
    receipt = dict(witness_sha256=CFG["data"]["witness"],
                   verifier_sha256=file_hash(HERE / "mbpp_sandbox.py"), partitions=results)
    ROOT.mkdir(parents=True, exist_ok=True)
    emit(ROOT / "mbpp_reference_e.json", receipt)
    print(json.dumps(receipt, sort_keys=True))
    return 0 if all(item["rate"] >= CFG["gates"]["mbpp_reference_min"] for item in results.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
