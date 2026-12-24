import json
import re

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json", "r", encoding="utf-8") as f:
    st = json.load(f)

seen = st["seen_cert_ids"]
print("palomar_portal_state.json valid JSON:",
      "rev=", st["registry_snapshot"]["revision"],
      "totals=", st["registry_snapshot"]["totals"],
      "counts=", st["counts"],
      "len(seen)=", len(seen),
      "portals=", sorted(st["ingested_portals"].keys())[-5:],
      "next_portal=", st["next_portal_number"])

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md", "r", encoding="utf-8") as f:
    eq = f.read()

wip_rows = re.findall(r"`\*\*(IN_PROGRESS|QUEUED|READY)\*\*`|\*\*(IN_PROGRESS|QUEUED|READY)\*\*", eq)
print("EXPERIMENTATION_QUEUE active WIP count:", len(wip_rows))

for p in [
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json",
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md",
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md",
]:
    with open(p, "r", encoding="utf-8") as f:
        txt = f.read()
    has_home = "/home/" in txt
    print(f"{p}: len={len(txt)} has_home={has_home}")
