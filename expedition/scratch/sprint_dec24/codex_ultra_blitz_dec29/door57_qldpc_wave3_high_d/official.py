"""Run the untouched challenge verifier, canonical format and certificate checks."""

from css_io import MAIN
from pathlib import Path
import csv, hashlib, json, subprocess, sys, time


def run(cmd, log):
    start = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.run([sys.executable, *map(str, cmd)], stdout=stream, stderr=subprocess.STDOUT)
    log.with_suffix(".rc").write_text(str(proc.returncode) + "\n")
    return proc.returncode, round(time.monotonic() - start, 3)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    base = subprocess.check_output(["git", "-C", MAIN, "rev-parse", "HEAD"], text=True).strip()
    if subprocess.call(["git", "-C", MAIN, "diff", "--exit-code", "HEAD", "--", "verify", "schema"]):
        raise ValueError("modified verifier")
    root = Path("results/official")
    root.mkdir(exist_ok=True)
    failures = 0
    with (root / "receipts.csv").open("w") as f:
        rows = csv.writer(f, lineterminator="\n")
        rows.writerow(
            [
                "slug",
                "main",
                "code_sha256",
                "cert_sha256",
                "verify_rc",
                "format_rc",
                "cert_rc",
                "verify_seconds",
                "verifier_sha256",
            ]
        )
        for p in sorted(Path("candidates").glob("*/codes/*.json")):
            s = p.stem
            dest = root / s
            dest.mkdir(exist_ok=True)
            check = MAIN / "verify/qldpc_verify.py"
            rc, secs = run([check, p], dest / "verify.json")
            fmt, _ = run(
                [
                    MAIN / "verify/check_codes_format.py",
                    "--root",
                    p.parents[1],
                    "--files",
                    "codes/" + p.name,
                ],
                dest / "format.txt",
            )
            crt, _ = run(
                [MAIN / "verify/check_certs.py", "--root", p.parents[1]], dest / "certificate.txt"
            )
            rows.writerow(
                (s, base, sha(p), sha(p.parents[1] / "certs" / p.name), rc, fmt, crt, secs, sha(check))
            )
            f.flush()
            print(s, rc, fmt, crt, secs, flush=True)
            if rc or fmt or crt or not json.loads((dest / "verify.json").read_bytes())["ok"]:
                failures += 1
            if not crt and "1 certificate" not in (dest / "certificate.txt").read_text():
                print((dest / "certificate.txt").read_text())
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
