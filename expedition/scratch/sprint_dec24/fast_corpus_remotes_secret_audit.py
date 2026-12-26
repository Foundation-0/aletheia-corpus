#!/usr/bin/env python3
"""Fast streaming secret audit over ALL unique <=5MB text blobs in --remotes history."""
import pathlib
import re
import subprocess
import sys
import time

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus"
OUT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_history_audit_v3_fast.log")
PAT = re.compile(
    rb"(\bghp_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|\bhf_[A-Za-z0-9]{20,}"
    rb"|\bAKIA[0-9A-Z]{16}\b|\bAIzaSy[A-Za-z0-9_-]{30,}"
    rb"|\bsk-(?:proj-|live-|ant-)[A-Za-z0-9_-]{24,}|\bsk-[A-Za-z0-9]{48}\b"
    rb"|\bxox[baprs]-[A-Za-z0-9-]{20,}|-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----)"
)
SKIP_SUFFIXES = ("tools/compile_aletheia_corpus.py", "SECRET_SCRUB_RECEIPT.json")


def main() -> int:
    t0 = time.monotonic()
    # 1. List all unique blobs <= 5MB reachable from --remotes
    rev = subprocess.run(
        ["git", "-C", REPO, "rev-list", "--remotes", "--objects", "--filter=blob:limit=5m"],
        capture_output=True, text=True, check=True,
    )
    blobs: dict[str, str] = {}
    large_or_skipped = 0
    for line in rev.stdout.splitlines():
        parts = line.split(" ", 1)
        if len(parts) != 2:
            continue
        oid, path = parts
        if any(path.endswith(s) for s in SKIP_SUFFIXES):
            large_or_skipped += 1
            continue
        if oid not in blobs:
            blobs[oid] = path

    # Also count blobs > 5MB so we report exact coverage honestly
    rev_all = subprocess.run(
        ["git", "-C", REPO, "rev-list", "--remotes", "--objects"],
        capture_output=True, text=True, check=True,
    )
    all_objs = {l.split(" ", 1)[0]: l.split(" ", 1)[1] for l in rev_all.stdout.splitlines() if " " in l}
    over_5m = [(oid, p) for oid, p in all_objs.items() if oid not in blobs and not any(p.endswith(s) for s in SKIP_SUFFIXES)]

    # 2. Stream blobs through git cat-file --batch
    proc = subprocess.Popen(
        ["git", "-C", REPO, "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    )
    assert_err = None
    hits: list[tuple[str, str, str]] = []
    scanned_blobs = 0
    binary_skipped = 0
    non_blob = 0

    oids = list(blobs.keys())
    # Feed in chunks via separate communicate? No, use a thread to write stdin to avoid pipe deadlock.
    import threading
    def feeder() -> None:
        if proc.stdin is None:
            return
        for oid in oids:
            proc.stdin.write((oid + "\n").encode("ascii"))
        proc.stdin.close()

    t = threading.Thread(target=feeder, daemon=True)
    t.start()

    stdout = proc.stdout
    if stdout is None:
        raise RuntimeError("missing stdout")

    for oid in oids:
        header = stdout.readline()
        if not header:
            break
        parts = header.decode("ascii", "replace").strip().split()
        if len(parts) < 3 or parts[1] == "missing":
            continue
        obj_type = parts[1]
        size = int(parts[2])
        data = stdout.read(size)
        stdout.read(1)  # trailing LF
        if obj_type != "blob":
            non_blob += 1
            continue
        scanned_blobs += 1
        if b"\x00" in data[:8192]:
            binary_skipped += 1
            continue
        m = PAT.search(data)
        if m:
            tok = m.group(0).decode("ascii", "replace")
            redacted = tok[:10] + "...[" + str(len(tok)) + "B]"
            hits.append((oid[:12], blobs[oid], redacted))

    t.join()
    proc.wait()
    elapsed = time.monotonic() - t0

    lines = [
        f"=== FAST STREAMING --remotes BLOB AUDIT DONE in {elapsed:.1f}s ===",
        f"scanned_blobs={scanned_blobs} binary_skipped={binary_skipped} non_blob={non_blob} skipped_self={large_or_skipped}",
        f"over_5mb_objects={len(over_5m)} (trees+large_blobs)",
        f"secret_hits={len(hits)}",
    ]
    for oid, path, red in hits[:50]:
        lines.append(f"HIT {oid} {path} {red}")
    for oid, path in over_5m[:20]:
        lines.append(f"OVER5M {oid[:12]} {path}")
    OUT.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:30]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
