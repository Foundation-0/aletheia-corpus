"""Build CPU evidence and verify all six invocations on a read-only manifest copy."""

import concurrent.futures
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release55 import *
from figure55 import figure


def environment():
    env = dict(os.environ, **ENV, HF_HUB_OFFLINE="1")
    env.pop("ASTRA55_BUILD", None)
    return env


def capture(command, env, cwd="."):
    p = subprocess.run(command, capture_output=True, env=env, cwd=cwd)
    check(p.returncode == 0 and not p.stderr, (command, p.returncode, p.stderr[-1800:]))
    return p


def clone(measure=False):
    files = [line.split("  ", 1)[1] for line in Path("SHA256SUMS").read_text().splitlines()]
    commands = clone_commands()
    data = dict(environment=ENV, python=sys.version, scripts={})
    with tempfile.TemporaryDirectory(prefix="offline-replay-", dir="/tmp") as scratch:
        clean = Path(scratch) / "release"
        home = Path(scratch) / "empty"
        home.mkdir()
        for f in [*files, "SHA256SUMS"]:
            dest = clean / f
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(f, dest)
            dest.chmod(0o444)
        env = dict(ENV, PATH=os.environ["PATH"], HOME=str(home), HF_HOME=str(home), HF_HUB_OFFLINE="1")
        if measure:
            env["ASTRA55_BUILD"] = "measure"
        dirs = [clean, home, *(d for d in clean.rglob("*") if d.is_dir())]
        try:
            for d in dirs:
                d.chmod(0o555)
            check(all(p.stat().st_mode & 0o222 == 0 for p in [*dirs, *clean.rglob("*")]), "read-only copy")
            check(
                sorted(str(p.relative_to(clean)) for p in clean.rglob("*") if p.is_file())
                == sorted(files + ["SHA256SUMS"]),
                "manifest-only copy",
            )
            procs = [capture(commands[0], env, clean)]
            # Each process has its own interpreter and independent replay state.
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
                for name in SCRIPTS:
                    jobs = [pool.submit(capture, cmd, env, clean) for cmd in commands[1:] if cmd[-1] == name]
                    group = [job.result() for job in jobs]
                    procs.extend(group)
                    check(len({p.stdout for p in group}) == 1, "byte parity")
                    data["scripts"][name] = [
                        dict(
                            flags=cmd.args[1:-1],
                            exit=cmd.returncode,
                            stderr_bytes=len(cmd.stderr),
                            stdout=cmd.stdout.decode(),
                            stdout_sha256=sha(cmd.stdout),
                        )
                        for cmd in group
                    ]
                    print(
                        "measurement" if measure else "sealed",
                        name,
                        group[0].stdout.decode().strip(),
                        sha(group[0].stdout),
                        flush=True,
                    )
            check_r4(data)
            check(not any(home.iterdir()), "no external cache")
            check(not list(clean.rglob("*.pyc")) and not list(clean.rglob("__pycache__")), "no bytecode")
            check(capture(commands[0], env, clean).stdout == procs[0].stdout, "unchanged copy")
        finally:
            for d in dirs:
                d.chmod(0o700)
    check(not Path(scratch).exists(), "copy cleanup")
    receipt = dict(
        verified_files=len(files),
        removed=True,
        isolated_home=True,
        read_only=True,
        commands=[" ".join(c) for c in commands],
        exit=[p.returncode for p in procs],
        stderr_bytes=[len(p.stderr) for p in procs],
        stdout_sha256=[sha(p.stdout) for p in procs[1:]],
    )
    return data, receipt


def final_check():
    validate_release()
    subprocess.run(["sha256sum", "--quiet", "-c", "SHA256SUMS"], check=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        offline = pool.submit(clone)
        local = pool.submit(
            capture, [sys.executable, "-I", "-B", SCRIPTS[0], "--check-local-weights"], environment()
        )
        parity, receipt = offline.result()
        check(obj("R4_PARITY.json") == parity, "sealed parity")
        check(receipt == dict(read_receipt(), verified_files=len(exposed())), "sealed standalone receipt")
        print("Read-only clone verified and removed.", receipt["verified_files"], "files.", flush=True)
        print(local.result().stdout.decode().strip(), flush=True)
    validate_release()


def publish():
    from paper55 import report

    cleaned()
    shared, trials = get_tables()
    Path("FACTUALITY.svg").write_text(figure(shared, trials))
    for name, rows in flatten(shared, trials).items():
        save_table(name, rows)
    capture([sys.executable, "-I", "-B", SCRIPTS[1], "--record"], environment())
    mutations = obj("MUTATIONS.json")
    verify_mutations(mutations)
    local = local_check()
    check_local_receipt(local)
    dump("LOCAL_WEIGHTS.json", local)
    # First measure on the core release. The report and gates embed these receipts.
    Path("SHA256SUMS").write_text(
        "".join(digest(f) + "  " + f + "\n" for f in exposed() if f not in FINAL_FILES)
    )
    runs, receipt = clone(measure=True)
    dump("R4_PARITY.json", runs)
    dump("STANDALONE.json", receipt)
    gates = all_gates(shared, trials, mutations, check_r4(runs), read_receipt())
    save_table("GATE_CRITERIA", gates)
    save_table("GATES", scorecard(gates))
    Path(REPORT).write_text(report(shared, trials, gates, mutations, runs))
    for part in DOMAINS:
        print(BANK[part], summary(gates, part), flush=True)
    seal_release()
    final_check()


if __name__ == "__main__":
    if sys.argv[1:] == ["--verify-final"]:
        final_check()
    else:
        check(len(sys.argv) == 1, "usage: publish55.py [--verify-final]")
        publish()
