# FRONTIER V6 CONTINUATION — Complete, Verify, and Seal Universal Nonlinear Certified Compiler & Metatheory

You are continuing your own Round 1 research session in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory`.
Your previous turn already built:
- `deliverable/universal_cert_compiler.py` (66 KB)
- `deliverable/specs/domain_a.json`, `domain_b.json`, `domain_c.json`
- Exploratory logs and prototypes in `explore/`

## Goal: Finish cleanly with `exit 0` in <= 15 minutes!
Do NOT start over from scratch! Inspect what `deliverable/universal_cert_compiler.py` and `deliverable/specs/` already do, then finish the remaining deliverables cleanly:
1. Run `deliverable/universal_cert_compiler.py` across all three distinct physical domains (`domain_a.json`, `domain_b.json`, `domain_c.json`) to emit all certified artifacts into `deliverable/certs/` (exact rational $\mathbb{Q}$ certificates, dual ceilings, bifurcation/cliff boundaries, and negative-control rejections).
2. Write a **zero-shared-code independent verifier** `deliverable/independent_verifier.py` (using only `fractions.Fraction`, `math`, `json`, standard library — zero imports from `universal_cert_compiler.py`, zero bare `assert`s) that checks every emitted certificate in `deliverable/certs/` and rejects crafted adversarial negative controls (at least 15 controls across all 3 domains, including broken monotonicity, boundary jumps, invalid interval enclosures, and swapped ceilings).
3. Write `deliverable/run_all.py` so `python3 -I -B run_all.py` reproduces compilation + independent verification + negative-control rejection + exact theorem checks cleanly in `<= 60` seconds. Verify under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
4. Write `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md` with the exact universal theorem statements (exact sufficiency conditions, exact sharp obstruction / counterexample where the universal schema fails, and exact Lean 4 theorem signatures ready for Round 2 formalization).
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write crisp, honest, Raz-voiced `deliverable/FINDINGS.md` (`<= 42` lines) and `deliverable/README.md` (zero em-dashes, zero internal IDs, zero `/home/` paths, honest scope and limitations) passing:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
6. Generate `deliverable/SHA256SUMS` covering all shipped files in `deliverable/` (excluding `__pycache__`) and verify `sha256sum -c SHA256SUMS` 100% OK.
7. End with a short structured summary of exact verified numbers, confirmed obstructions, and `SHA256SUMS` count.
