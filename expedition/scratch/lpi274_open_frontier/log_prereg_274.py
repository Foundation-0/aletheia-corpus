import datetime, hashlib, pathlib

p = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md")
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = p.read_text(encoding="utf-8")
pa = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/PROMPT_LPI274A_BROUWER_OPEN.md")
pb = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/PROMPT_LPI274B_CONWAY99_OPEN.md")
ha = hashlib.sha256(pa.read_bytes()).hexdigest()[:16]
hb = hashlib.sha256(pb.read_bytes()).hexdigest()[:16]

m = "LPI-274-PREREG-OPEN-GREEN-WAVE1-20261221"
if m not in txt:
    p.write_text(txt + (
        f"\n### [{ts}] {m} - SHA-256 Preregistration: Pure `claude-opus-5-6 --fail-on-fallback` Open Frontier Strikes (`LPI-274A` Brouwer, `LPI-274B` Conway-99)\n"
        f"- **LPI-274A (`Brouwer's Conjecture`, OPEN `k >= 3`):** prompt SHA-256 `{ha}`; kill-gate: exact counterexample verified by rational Sturm/charpoly OR new general zero-axiom Lean 4 structural theorem (`#guard_msgs` `[]`/`[propext]`) + 3-mode R4 parity.\n"
        f"- **LPI-274B (`Conway's 99-Graph Problem srg(99,14,1,2)`, OPEN):** prompt SHA-256 `{hb}`; kill-gate: standalone zero-axiom Lean 4 subconstituent `84`-vertex bijection `H_1+H_2` & eigenprojection obstruction proofs + exact `int`/`Fraction` R4 verifier + honest N0/N1/N2 accounting.\n"
        f"- **Also logged:** `Foundation-0/incentre-lattices#137` opened (`ab6749f2747d`, `100%` pure `claude-opus-5-6`, `apros --dupes 0F/0W`, `31/31` guarded `[]` / `127/127` axiom-free).\n"
    ), encoding="utf-8")
    print("PREREG_274_OK", ha, hb)
else:
    print("ALREADY_PREREG")
