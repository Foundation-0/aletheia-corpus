import json, os, urllib.request, datetime

EXP = "[REDACTED_SECRET:unix_home_path]/Projects/expedition"
HERB = f"{EXP}/scratch/sprint_dec24/herbert_bsd_zenodo_25838980"
os.makedirs(f"{HERB}/zenodo_files", exist_ok=True)

# 1. Append LPI-475 to PI_INBOX.jsonl & PI_IDEAS_LEDGER.md (idempotent)
inbox_path = f"{EXP}/cartography/PI_INBOX.jsonl"
ledger_path = f"{EXP}/cartography/PI_IDEAS_LEDGER.md"
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

with open(inbox_path, "r", encoding="utf-8") as f:
    inbox_txt = f.read()
if '"LPI-475"' not in inbox_txt:
    rec = {
        "id": "LPI-475",
        "kind": "portal_formalize_convergence_whypeel",
        "ts_utc": ts,
        "text": "Roy D. Herbert Zenodo 25838980 (Continuity and the Birch-Swinnerton-Dyer Problem: prime-cover arithmetic, rank-one normalisation on E_5: y^2=x^3-25x, Schur-complement Fredholm crossing & directed admissibility, Schatten S_1/S_2 central obstruction, odd-mode Q_1(s) factor) + 12 uploaded paper pages: look for exact-operator convergences, SOP-27 Why-peel, reproduce 5 C++20 audits, and help formalize rigorously in Lean 4 where possible/reasonable.",
        "status": "ALIVE",
        "active_operators": [
            "circle_cover_isometry_monoid",
            "schur_complement_fredholm_crossing_directed_admissibility",
            "two_isogeny_descent_E5_saturation",
            "schatten_S1_S2_central_obstruction_S3_invertibility",
            "odd_mode_first_prime_factor_Q1_second_moment_shift"
        ],
        "pointers": [
            "https://zenodo.org/records/25838980",
            "scratch/sprint_dec24/herbert_bsd_zenodo_25838980/"
        ]
    }
    with open(inbox_path, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")

with open(ledger_path, "r", encoding="utf-8") as f:
    ledger_txt = f.read()
if "LPI-475" not in ledger_txt:
    line = (
        f"\n- **`LPI-475` (ALIVE, {ts} — Roy D. Herbert BSD Zenodo `25838980`: "
        "Continuity, Prime-Cover Arithmetic, Schur-Complement Fredholm Crossing, $E_5$ Rank-1 Normalisation & Lean 4 Formalisation Help):** "
        "Harvest `https://zenodo.org/records/25838980` + ORCID `0009-0001-2132-2194` siblings (`SOP-10`/`18`), reproduce all 5 C++20 audits (`Table 3`), "
        "run `SOP-19` bare-operator interposition & `SOP-27` Why-peel against Buckmaster Stage 13 Schur elimination, `P1+P2+P4` (`definition#73`), Alpöge Absolute Shtukas, and `Foundation-0/continuum` (`NO_FORCED_LINK`), "
        "and build a standalone kernel-checked Lean `4.37.1` (`leanchecker --fresh` `RC=0`) formalisation (`HerbertBSDBenchmarkE5.lean`) isolating explicit classical analytic hypotheses (`Table 2`) -> `scratch/sprint_dec24/herbert_bsd_zenodo_25838980/`.\n"
    )
    with open(ledger_path, "a", encoding="utf-8") as f:
        f.write(line)

def fetch_json(url, out_path):
    req = urllib.request.Request(url, headers={"User-Agent": "AletheiaResearchBot/1.0"})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = json.loads(r.read().decode("utf-8"))
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    return data

# 2. Fetch Zenodo record 25838980
try:
    d = fetch_json("https://zenodo.org/api/records/25838980", f"{HERB}/zenodo_record_25838980.json")
    md = d.get("metadata", {})
    print("RECORD:", d.get("id"), "| DOI:", d.get("doi"), "| LICENSE:", (md.get("license") or {}).get("id"))
    print("TITLE:", md.get("title"))
    print("CREATORS:", [(c.get("name"), c.get("orcid")) for c in md.get("creators", [])])
    files = d.get("files", [])
    print(f"FILES ({len(files)}):")
    for fl in files[:15]:
        print("  -", fl.get("key"), fl.get("size"), fl.get("checksum"), fl.get("links", {}).get("self"))
except Exception as e:
    print("RECORD_ERR:", repr(e))

# 3. Fetch ORCID siblings
try:
    s = fetch_json("https://zenodo.org/api/records?q=creators.orcid:0009-0001-2132-2194&size=25&sort=mostrecent", f"{HERB}/orcid_siblings.json")
    hits = (s.get("hits") or {}).get("hits", [])
    print(f"ORCID_SIBLINGS ({len(hits)}):")
    for h in hits[:15]:
        hmd = h.get("metadata", {})
        print("  -", h.get("id"), hmd.get("publication_date"), "|", (hmd.get("title") or "")[:90])
except Exception as e:
    print("ORCID_ERR:", repr(e))
