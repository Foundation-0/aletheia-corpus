#!/usr/bin/env python3
"""W18-AP3: read-only exact check of 23 verified math0 Erdős holdings vs mcp.autoprize.org/mcp.
ZERO write endpoints. Raw JSON saved to mcp_exact_check_w18ap3.json (in autoprize dir, NOT /tmp)."""
import json, subprocess, time, sys, os

RAW_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw"
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw/mcp_exact_check_w18ap3.json"
SID = "baa92fbdeb684479825ae8ba371f007d"
URL = "https://mcp.autoprize.org/mcp"

ERDOS = [10, 142, 319, 367, 409, 723, 750, 775, 816, 834, 835,
         1000, 1008, 1010, 1026, 1048, 1098, 1119, 1121, 1136, 1148, 1180, 1193]

def call(i, name, arguments):
    payload = json.dumps({"jsonrpc": "2.0", "id": i,
                          "method": "tools/call",
                          "params": {"name": name, "arguments": arguments}})
    r = subprocess.run(["curl", "-s", "-m", "25", "-X", "POST", URL,
                        "-H", "Content-Type: application/json",
                        "-H", "Accept: application/json, text/event-stream",
                        "-H", f"Mcp-Session-Id: {SID}", "-d", payload],
                       capture_output=True, text=True)
    for line in r.stdout.splitlines():
        if line.startswith("data: "):
            return json.loads(line[6:])
    try:
        return json.loads(r.stdout)
    except Exception:
        return {"raw": r.stdout[:500], "err": r.stderr[:200], "rc": r.returncode}

def unwrap(resp):
    """Extract the inner JSON text payload from an MCP tools/call response."""
    try:
        content = resp["result"]["content"]
        text = content[0]["text"]
        return json.loads(text)
    except Exception as e:
        return {"__parse_error__": str(e), "resp": str(resp)[:800]}

results = {"session_id": SID, "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "erdos_checks": {}, "oeis_probes": {}}

req = 100
for n in ERDOS:
    req += 1
    resp = call(req, "check_problem", {"problem": f"Erdős {n}"})
    results["erdos_checks"][str(n)] = unwrap(resp)
    time.sleep(0.4)  # stay well under 120 req/min

# OEIS probes: does list_problems support collection + status filters?
req += 1
results["oeis_probes"]["list_categories_by_collection"] = unwrap(
    call(req, "list_categories", {"by": "collection"}))
time.sleep(0.4)
req += 1
results["oeis_probes"]["oeis_open_p0"] = unwrap(
    call(req, "list_problems", {"collection": "OEIS", "status": "open", "limit": 100, "offset": 0}))
time.sleep(0.4)
req += 1
results["oeis_probes"]["oeis_open_p1"] = unwrap(
    call(req, "list_problems", {"collection": "OEIS", "status": "open", "limit": 100, "offset": 100}))
time.sleep(0.4)
req += 1
results["oeis_probes"]["oeis_solved_p0"] = unwrap(
    call(req, "list_problems", {"collection": "OEIS", "status": "solved", "limit": 100, "offset": 0}))
time.sleep(0.4)
req += 1
results["oeis_probes"]["oeis_any_p0"] = unwrap(
    call(req, "list_problems", {"collection": "OEIS", "status": "any", "limit": 100, "offset": 0}))

results["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
results["http_requests_made"] = req - 100
with open(OUT, "w") as f:
    json.dump(results, f, indent=1, ensure_ascii=False)
print("saved", OUT, "requests:", results["http_requests_made"])
