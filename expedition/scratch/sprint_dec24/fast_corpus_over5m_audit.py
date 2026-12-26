#!/usr/bin/env python3
"""Stream-scan ALL >5MB blobs in --remotes history with <32MB RAM and chunk overlap."""
import pathlib
import re
import subprocess
import threading
import time

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus"
OUT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_history_audit_v3_over5m.log")
PAT = re.compile(
    rb"(\bghp_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|\bhf_[A-Za-z0-9]{20,}"
    rb"|\bAKIA[0-9A-Z]{16}\b|\bAIzaSy[A-Za-z0-9_-]{30,}"
    rb"|\bsk-(?:proj-|live-|ant-)[A-Za-z0-9_-]{24,}|\bsk-[A-Za-z0-9]{48}\b"
    rb"|\bxox[baprs]-[A-Za-z0-9-]{20,}|-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----)"
)
SKIP_SUFFIXES = ("tools/compile_aletheia_corpus.py", "SECRET_SCRUB_RECEIPT.json")
CHUNK = 4 * 1024 * 1024
OVERLAP = 256


def main() -> int:
    t0 = time.monotonic()
    rev_small = subprocess.run(
        ["git", "-C", REPO, "rev-list", "--remotes", "--objects", "--filter=blob:limit=5m"],
        capture_output=True, text=True, check=True,
    )
    small = {l.split(" ", 1)[0] for l in rev_small.stdout.splitlines() if l.strip()}
    rev_all = subprocess.run(
        ["git", "-C", REPO, "rev-list", "--remotes", "--objects"],
        capture_output=True, text=True, check=True,
    )
    large: dict[str, str] = {}
    for l in rev_all.stdout.splitlines():
        parts = l.split(" ", 1)
        if len(parts) != 2:
            continue
        oid, path = parts
        if oid in small or any(path.endswith(s) for s in SKIP_SUFFIXES):
            continue
        if oid not in large:
            large[oid] = path

    # Filter to actual blobs using cat-file --batch-check
    chk = subprocess.run(
        ["git", "-C", REPO, "cat-file", "--batch-check"],
        input="\n".join(large.keys()) + "\n",
        capture_output=True, text=True, check=True,
    )
    blob_oids: list[tuple[str, int, str]] = []
    for line in chk.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] == "blob":
            blob_oids.append((parts[0], int(parts[2]), large[parts[0]]))

    proc = subprocess.Popen(
        ["git", "-C", REPO, "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    )

    def feeder() -> None:
        if proc.stdin is None:
            return
        for oid, _, _ in blob_oids:
            proc.stdin.write((oid + "\n").encode("ascii"))
        proc.stdin.close()

    th = threading.Thread(target=feeder, daemon=True)
    th.start()
    stdout = proc.stdout
    if stdout is None:
        raise RuntimeError("no stdout")

    hits: list[tuple[str, str, str]] = []
    binary_skipped = 0
    total_mb = 0.0
    for oid, expected_sz, path in blob_oids:
        hdr = stdout.readline()
        if not hdr:
            break
        parts = hdr.decode("ascii", "replace").strip().split()
        sz = int(parts[2])
        total_mb += sz / (1024 * 1024)
        rem = sz
        tail = b""
        first = True
        is_bin = False
        found = False
        while rem > 0:
            take = min(CHUNK, rem)
            buf = stdout.read(take)
            rem -= len(buf)
            if first:
                first = False
                if b"\x00" in buf[:8192]:
                    is_bin = True
            if not is_bin and not found:
                window = tail + buf
                m = PAT.search(window)
                if m:
                    tok = m.group(0).decode("ascii", "replace")
                    hits.append((oid[:12], path, tok[:10] + f"...[{len(tok)}B]"))
                    found = True
                tail = buf[-OVERLAP:] if len(buf) >= OVERLAP else window[-OVERLAP:]
        stdout.read(1)  # trailing LF
        if is_bin:
            binary_skipped += 1

    th.join()
    proc.wait()
    elapsed = time.monotonic() - t0
    lines = [
        f"=== OVER-5MB --remotes BLOB AUDIT DONE in {elapsed:.1f}s ===",
        f"large_blobs={len(blob_oids)} total_mb={total_mb:.1f} binary_skipped={binary_skipped} secret_hits={len(hits)}",
    ]
    for oid, path, red in hits[:50]:
        lines.append(f"HIT {oid} {path} {red}")
    OUT.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:30]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
