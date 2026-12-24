#!/usr/bin/env python3
"""Offline 3-mode Python parity + C11 O2/ASan + mutation + corpus repro + RSS check (using scratch TMPDIR)."""
import hashlib
import json
import os
import resource
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

SNAP = Path(os.environ["HOME"]) / ".cache/aletheia-snaps/f0_pr90_audit/studies/popper-machine"
SCRATCH_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")


def run_cmd(cmd, cwd, env):
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout_b, stderr_b = p.communicate()
    # Wait already reaped; measure wait4/rusage cleanly via os.wait4 if needed, else fallback
    dt = time.monotonic() - t0
    stdout = stdout_b.decode("utf-8", errors="replace")
    stderr = stderr_b.decode("utf-8", errors="replace")
    return {
        "rc": p.returncode,
        "elapsed_s": round(dt, 3),
        "stdout_bytes": len(stdout_b),
        "stderr_bytes": len(stderr_b),
        "stdout_sha256": hashlib.sha256(stdout_b).hexdigest(),
        "stdout_tail": stdout.strip().splitlines()[-3:] if stdout.strip() else [],
        "stderr_tail": stderr.strip().splitlines()[-5:] if stderr.strip() else [],
    }


def main():
    results = {}
    with tempfile.TemporaryDirectory(prefix="vibe_e42_tmp_", dir=str(SCRATCH_ROOT)) as base_tmp:
        base = Path(base_tmp)
        sub_tmp = base / "tmp"
        sub_tmp.mkdir()

        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["HF_HUB_OFFLINE"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["TMPDIR"] = str(sub_tmp)

        # 0. Probe running test_popper_mutations.py directly against read-only snapshot
        ro_mut = run_cmd(["python3", "-I", "-B", str(SNAP / "test_popper_mutations.py")], cwd=str(SNAP), env=env)
        results["ro_snapshot_mutation_probe"] = {
            "rc": ro_mut["rc"],
            "stderr_tail": ro_mut["stderr_tail"],
            "stdout_tail": ro_mut["stdout_tail"],
        }

        # Copy study to writable temp dir so we never touch locked snapshot
        work = base / "popper-machine"
        shutil.copytree(SNAP, work)
        for root, dirs, files in os.walk(work):
            os.chmod(root, 0o700)
            for d in dirs:
                os.chmod(Path(root) / d, 0o700)
            for f in files:
                p = Path(root) / f
                os.chmod(p, 0o700 if f.endswith(".sh") else 0o600)

        # 1. 3-mode Python parity (-I -B, -I -O -B, -I -B -W error)
        modes = [
            ("I_B", ["python3", "-I", "-B"]),
            ("I_O_B", ["python3", "-I", "-O", "-B"]),
            ("I_B_Werror", ["python3", "-I", "-B", "-W", "error"]),
        ]
        targets = [
            ("popper_falsifier", ["popper_falsifier.py"]),
            ("nebius_selftest", ["nebius_batch_adapter.py", "--selftest"]),
            ("verify_only", ["run_popper_machine.py", "--verify-only"]),
            ("mutations_20", ["test_popper_mutations.py"]),
        ]
        parity = {}
        for tname, targs in targets:
            mode_res = {}
            for mname, mprefix in modes:
                mode_res[mname] = run_cmd(mprefix + targs, cwd=str(work), env=env)
            shas = {v["stdout_sha256"] for v in mode_res.values()}
            rcs = [v["rc"] for v in mode_res.values()]
            errs = [v["stderr_bytes"] for v in mode_res.values()]
            parity[tname] = {
                "all_rc_zero": all(x == 0 for x in rcs),
                "all_stderr_zero": all(x == 0 for x in errs),
                "stdout_byte_identical_3modes": len(shas) == 1,
                "modes": mode_res,
            }
        results["python_3mode_parity"] = parity

        # 2. C11 builds WITHOUT -lm (proving -lm is dead weight) and WITH ASan/UBSan + witness replay
        bin_o2 = base / "popper_o2"
        bin_asan = base / "popper_asan"
        c_src = str(work / "src/popper_falsifier.c")
        wit_path = str(work / "results/falsification_witnesses.jsonl")

        results["c11_o2_build_no_lm"] = run_cmd(
            ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", c_src, "-o", str(bin_o2)],
            cwd=str(work), env=env,
        )
        results["c11_o2_replay"] = run_cmd([str(bin_o2), "--verify-witnesses", wit_path], cwd=str(work), env=env) if bin_o2.exists() else {"rc": -1}

        results["c11_asan_build_no_lm"] = run_cmd(
            ["gcc", "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined", c_src, "-o", str(bin_asan)],
            cwd=str(work), env=env,
        )
        results["c11_asan_replay"] = run_cmd([str(bin_asan), "--verify-witnesses", wit_path], cwd=str(work), env=env) if bin_asan.exists() else {"rc": -1}

        # 3. Corpus byte-for-byte reproducibility
        regen = base / "regen_corpus.jsonl"
        results["corpus_regen"] = run_cmd(
            ["python3", "-I", "-B", "generate_conjectures.py", "--out", str(regen)],
            cwd=str(work), env=env,
        )
        orig_bytes = (work / "corpus/conjectures_corpus.jsonl").read_bytes()
        regen_bytes = regen.read_bytes() if regen.exists() else b""
        results["corpus_byte_identical"] = (orig_bytes == regen_bytes)
        results["corpus_sha256_orig"] = hashlib.sha256(orig_bytes).hexdigest()
        results["corpus_sha256_regen"] = hashlib.sha256(regen_bytes).hexdigest()

        # 4. Bytecode check (__pycache__ / *.pyc)
        pycaches = [str(p.relative_to(work)) for p in work.rglob("__pycache__")]
        pycs = [str(p.relative_to(work)) for p in work.rglob("*.pyc")]
        results["pycache_count"] = len(pycaches)
        results["pyc_count"] = len(pycs)

    child_rss_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    self_rss_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    results["peak_child_rss_mib"] = round(child_rss_kib / 1024.0, 2)
    results["peak_self_rss_mib"] = round(self_rss_kib / 1024.0, 2)

    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
