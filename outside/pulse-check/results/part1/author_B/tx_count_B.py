"""Author B, section 4.5 count script (rows A04, A28, A29, A48 inputs). Only counts and digests leave it.
Rule (DEFINITIONS_B.md section X, adapted to the format after the probe):
 step = JSONL line whose created_at (string) is <= 2026-11-22T19:22:59Z
 planner turn = step with type == PLANNER_RESPONSE
 tool-call turn = step with a non-empty tool_calls list
 tool calls = sum of len(tool_calls) over tool-call turns
 serial = tool-call turn with 1 call; batched = tool-call turn with >= 2 calls
Digest = SHA-256 of the filtered raw lines each followed by LF (variant: joined by LF, no final LF).
Per-agent stop rule for oncology material: strong-term hits per MB >= 3 in any file of the agent -> path only.
Run: python3 -I -B tx_count_B.py <corpus_copy_dir>"""
import hashlib
import json
import os
import re
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else "corpus"
TD = os.path.join(ROOT, "transcripts")
CUT = "2026-11-22T19:22:59Z"
BIO = re.compile(r"(?i)\b(cancer\w*|tumou?r\w*|oncolog\w*|carcinoma\w*|chemotherap\w*|tcga|oncotree|pembrolizumab|glioma|melanoma|leukemi\w*|lymphoma)\b")
DENSITY_STOP = 3.0
AGENTS = [("coordinator", "coordinator"), ("verifier", "verifier"), ("verifier-2", "verifier-2"),
          ("session-cartographer", "session-cartographer"), ("peer-weaver", "peer-weaver"),
          ("fractals-probe", "fractals-probe"), ("spectral-prover", "spectral-prover"),
          ("continuum-bridge", "continuum-bridge"), ("gravity-probe", "gravity-probe"), ("monitor", "monitor"),
          ("bio-geometry", "bio-geometry"), ("browser", "browser-subagent"),
          ("blind-verifier-1", "blinded-verifier-1"), ("blind-verifier-2", "blinded-verifier-2"),
          ("blind-verifier-3", "blinded-verifier-3"), ("blind-verifier-4", "blinded-verifier-4"),
          ("blind-verifier-5", "blinded-verifier-5")]


def density(a):
    worst = 0.0
    d = os.path.join(TD, a)
    for fn in sorted(os.listdir(d)):
        raw = open(os.path.join(d, fn), "rb").read()
        worst = max(worst, len(BIO.findall(raw.decode("utf-8", "replace"))) / (len(raw) / 1e6))
    return worst


out = {"agents": {}, "stopped_path_only": []}
for folder, role in AGENTS:
    if density(folder) >= DENSITY_STOP:
        out["stopped_path_only"].append(os.path.join(TD, folder))
        continue
    R = {}
    for fn in ("transcript.jsonl", "transcript_full.jsonl"):
        raw = open(os.path.join(TD, folder, fn), "rb").read()
        lines = raw.split(b"\n")
        if lines and lines[-1] == b"":
            lines = lines[:-1]
        keep = []
        steps = planner = tcturns = calls = serial = batched = bad = 0
        late = 0
        for ln in lines:
            try:
                o = json.loads(ln.decode("utf-8"))
            except Exception:
                bad += 1
                continue
            ca = o.get("created_at")
            if not isinstance(ca, str) or ca > CUT:
                late += 1
                continue
            keep.append(ln)
            steps += 1
            if o.get("type") == "PLANNER_RESPONSE":
                planner += 1
            tcs = o.get("tool_calls")
            if isinstance(tcs, list) and len(tcs) > 0:
                tcturns += 1
                calls += len(tcs)
                if len(tcs) == 1:
                    serial += 1
                else:
                    batched += 1
        h1 = hashlib.sha256(b"".join(l + b"\n" for l in keep)).hexdigest()
        h2 = hashlib.sha256(b"\n".join(keep)).hexdigest()
        R[fn] = {"steps": steps, "planner_turns": planner, "tool_call_turns": tcturns, "tool_calls": calls,
                 "serial": serial, "batched": batched, "after_cutoff_or_bad_date": late, "parse_fail": bad,
                 "sha256_lines_lf": h1, "sha256_joined_no_final_lf": h2}
    out["agents"][role] = R
print(json.dumps(out, sort_keys=True))
