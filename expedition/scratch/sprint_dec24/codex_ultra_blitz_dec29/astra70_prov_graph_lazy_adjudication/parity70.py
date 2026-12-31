"""Three isolated CPU modes, followed by the release manifest once prose is ready."""

import hashlib
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_astra70 import MODES, ROOT, need, release_files, save


def replay_file(file, mode):
    cmd = [sys.executable, *mode.split(), file]
    if file.startswith("verify"):
        cmd.append("--core")
    p = subprocess.run(
        cmd,
        cwd=ROOT,
        capture_output=True,
        env=dict(os.environ, RAYON_NUM_THREADS="2", CUDA_VISIBLE_DEVICES=""),
    )
    if p.stderr:
        print(p.stderr.decode(), file=sys.stderr)
    need(
        p.returncode == 0 and not p.stderr and p.stdout.startswith(b"PASS "),
        f"parity failure {file} {mode}",
    )
    print(file, mode, p.returncode, p.stdout.decode().strip(), flush=True)
    return dict(
        file=file,
        mode=mode,
        exit=p.returncode,
        stderr_bytes=len(p.stderr),
        stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),
    )


def parity():
    results = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        for file in ("mutate_astra70.py", "verify_astra70.py"):
            jobs = [pool.submit(replay_file, file, mode) for mode in MODES]
            group = [j.result() for j in jobs]
            need(len({r["stdout_sha256"] for r in group}) == 1, "parity drift")
            results.extend(group)
    save("R4_PARITY.json", results)


def manifest():
    items = release_files()
    need("R4_PARITY.json" in items and "MUTATIONS.json" in items, "parity first")
    data = "".join(
        hashlib.sha256((ROOT / name).read_bytes()).hexdigest() + "  " + name + "\n"
        for name in items
    )
    (ROOT / "SHA256SUMS.txt").write_text(data)
    subprocess.run(["sha256sum", "-c", "SHA256SUMS.txt"], cwd=ROOT, check=True)


if __name__ == "__main__":
    need(sys.flags.isolated and sys.dont_write_bytecode, "use -I -B")
    need(sys.argv[1:] in ([], ["--manifest"]), "arguments")
    if len(sys.argv) == 1:
        parity()
    else:
        manifest()
