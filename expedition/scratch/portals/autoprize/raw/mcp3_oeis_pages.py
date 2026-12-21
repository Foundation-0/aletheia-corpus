#!/usr/bin/env python3
"""W18-AP3 part 2: fetch remaining OEIS registry pages (read-only) and append to raw JSON."""
import json, subprocess, time

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw/mcp_exact_check_w18ap3.json"
SID = "baa92fbdeb684479825ae8ba371f007d"
URL = "https://mcp.autoprize.org/mcp"

def call(i, name, arguments):
    payload = json.dumps({"jsonrpc": "2.0", "id": i, "method": "tools/call",
                          "params": {"name": name, "arguments": arguments}})
    r = subprocess.run(["curl", "-s", "-m", "25", "-X", "POST", URL,
                        "-H", "Content-Type: application/json",
                        "-H", "Accept: application/json, text/event-stream",
                        "-H", f"Mcp-Session-Id: {SID}", "-d", payload],
                       capture_output=True, text=True)
    for line in r.stdout.splitlines():
        if line.startswith("data: "):
            resp = json.loads(line[6:])
            return json.loads(resp["result"]["content"][0]["text"])
    return {"raw": r.stdout[:500]}

d = json.load(open(OUT))
p = d["oeis_probes"]
req = 200
for key, status, offset in [("oeis_open_p2", "open", 200), ("oeis_open_p3", "open", 300),
                            ("oeis_solved_p1", "solved", 100), ("oeis_solved_p2", "solved", 200)]:
    req += 1
    p[key] = call(req, "list_problems", {"collection": "OEIS", "status": status,
                                          "limit": 100, "offset": offset})
    time.sleep(0.4)
d["http_requests_made"] = d.get("http_requests_made", 28) + 4
with open(OUT, "w") as f:
    json.dump(d, f, indent=1, ensure_ascii=False)
print("appended; total requests:", d["http_requests_made"])
for k in ["oeis_open_p2", "oeis_open_p3", "oeis_solved_p1", "oeis_solved_p2"]:
    print(k, "items:", len(p[k].get("problems", [])))
