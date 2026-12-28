import hashlib
import os
import subprocess
import time

D = os.path.expanduser("~/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27")
TSV = os.path.join(D, "CLOUD_THREADS.tsv")
RECEIPT = os.path.join(D, "CLOUD_HARVEST_RECEIPT.md")
PROMPT = (
    "Your previous cloud SSE stream disconnected before the client received the final output. "
    "Now that your turn is complete, please emit your ENTIRE final research report verbatim "
    "INLINE in plain markdown right here. Do NOT summarize or link to a Space/Pages document; "
    "paste every theorem, proof, complete Lean 4 source file, complete runnable Python script, "
    "exact benchmark table, and falsifier audit verbatim inline."
)


def load_threads():
    rows = []
    with open(TSV, "r", encoding="utf-8") as f:
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) == 2 and parts[1] != "PENDING":
                rows.append((parts[0], parts[1]))
    return rows


def file_sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()[:12]


def is_disconnected(name):
    log_path = os.path.join(D, f"{name}.log")
    if not os.path.isfile(log_path):
        return False
    with open(log_path, "r", encoding="utf-8", errors="replace") as f:
        txt = f.read()
    return "app-server stream disconnected" in txt


def write_receipt(rows, states):
    lines = [
        "# CLOUD_HARVEST_RECEIPT",
        f"Updated UTC: {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}",
        "",
        "| Worker | Status | Bytes | SHA256(12) |",
        "|---|---:|---:|---|",
    ]
    done = 0
    for name, _ in rows:
        out_path = os.path.join(D, f"{name}_OUT.md")
        sz = os.path.getsize(out_path) if os.path.isfile(out_path) else 0
        if sz >= 200:
            done += 1
            st = "HARVESTED"
            sh = file_sha(out_path)
        else:
            st = states.get(name, "LIVE_OR_ACTIVE")
            sh = "-"
        lines.append(f"| {name} | {st} | {sz} | {sh} |")
    lines.append("")
    lines.append(f"Harvested: {done}/{len(rows)}")
    with open(RECEIPT, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return done


def main():
    rows = load_threads()
    states = {}
    deadline = time.time() + 7200  # 2 hours max
    while time.time() < deadline:
        done = write_receipt(rows, states)
        if done == len(rows):
            print(f"[harvester] ALL {done}/{len(rows)} harvested!", flush=True)
            return
        for name, tid in rows:
            out_path = os.path.join(D, f"{name}_OUT.md")
            full_path = os.path.join(D, f"{name}_FULL.md")
            out_sz = os.path.getsize(out_path) if os.path.isfile(out_path) else 0
            full_sz = os.path.getsize(full_path) if os.path.isfile(full_path) else 0
            if out_sz >= 200:
                with open(out_path, "r", encoding="utf-8", errors="replace") as f:
                    txt = f.read()
                needs_inline = ("chatgpt.com/space/page_" in txt) and (full_sz < 2000) and (name != "CLOUD27_DISSIPATIVE_EQ_ML")
                if not needs_inline:
                    states[name] = "HARVESTED_FULL" if full_sz >= 2000 else "HARVESTED"
                    continue
                target_out = full_path
            else:
                if not is_disconnected(name):
                    states[name] = "SSE_STILL_LIVE"
                    continue
                target_out = out_path
            rlog = os.path.join(D, f"{name}_HARVEST.log")
            cmd = [
                "codex",
                "exec",
                "--cloud",
                "resume",
                "--skip-git-repo-check",
                "-o",
                target_out,
                tid,
                PROMPT,
            ]
            try:
                res = subprocess.run(
                    cmd,
                    stdout=open(rlog, "w", encoding="utf-8"),
                    stderr=subprocess.STDOUT,
                    timeout=360,
                    check=False,
                )
                sz = os.path.getsize(target_out) if os.path.isfile(target_out) else 0
                if sz >= 200:
                    states[name] = "HARVESTED_FULL" if target_out == full_path else "HARVESTED"
                    print(f"[harvester] HARVESTED {os.path.basename(target_out)}: {sz} B", flush=True)
                else:
                    with open(rlog, "r", encoding="utf-8", errors="replace") as f:
                        tail = f.read()[-240:].replace("\n", " ")
                    if "already has an active turn" in tail:
                        states[name] = "ACTIVE_REMOTE"
                    elif "stream disconnected" in tail:
                        states[name] = "RETRY_STREAM_DROP"
                    else:
                        states[name] = f"RC={res.returncode}"
            except subprocess.TimeoutExpired:
                sz = os.path.getsize(target_out) if os.path.isfile(target_out) else 0
                states[name] = "HARVESTED" if sz >= 200 else "TIMEOUT_360S"
        done = write_receipt(rows, states)
        if done == len(rows):
            print(f"[harvester] ALL {done}/{len(rows)} harvested!", flush=True)
            return
        time.sleep(90)


if __name__ == "__main__":
    main()
