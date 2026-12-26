You are finishing the Stream B write-up (`LPI-95` 5-Lens Neighbor Excavation `U-1..U-5` + deep `SOP-27` Why-Peel) for the Erdos odd-girth >= 7 bipartization breakthrough (`Foundation-0/math0#309`, commit `1b0c483`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/`.

CRITICAL TIME BUDGET: Do NOT run any new brute-force searches or C++ generator loops! You ALREADY wrote:
- `probe_erdos23_neighbors.py` (115 KB, `sha256:37f179513084`)
- `ERDOS23_NEIGHBORS_CERT.json` (6 KB, `sha256:3811c260df8d`)

Your ONLY job now is to:
1. Check `probe_erdos23_neighbors.py` for R4 compliance (ZERO bare `assert` statements; ZERO floating-point arithmetic in verification logic, using exact `int`/`fractions.Fraction` only; raise `RuntimeError` on failures). Fix ONLY if needed (if already compliant, leave untouched).
2. Run 3-mode R4 parity on `probe_erdos23_neighbors.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical deterministic output and `rc=0`, and record SHA-256 of `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` thoroughly documenting:
   - Full `SOP-27` Recursive "Why?" Peel (Stage A->B bare operator, Future-Back Inversion, Layers L0->L5+ down to certified bedrock passing the T1-T4 false-bedrock sieve: why Order-6 fails and why the 4-point lifted quadratic flag algebra works at `k = 3`, what changes at `k = 4`, exact structural walls).
   - Full `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`), faithfully reporting EVERY certified exact number from `ERDOS23_NEIGHBORS_CERT.json` and `probe_erdos23_neighbors.py`:
     - `U-1` (`k = 4`, odd girth >= 9): exact rational bound achieved (1/81 or sharpest exact 1/C_4!), 4-colour 5-point lift structure, exact PSD/Slack certificate status, and honest wall diagnosis if < 1/81.
     - `U-2` (`C_7` blowup stability / sharpness / parameter-free invariants).
     - `U-3` (Theorem B `#C_5 <= c N^5 => D_2 <= N^2/25` constant amplification & trade-off curve).
     - `U-4` (Dual / antipode / odd-girth hypergraph or max-cut obstructions + `SOP-16` historical check if genuine, zero smuggling).
     - `U-5` (Depth-2 next strikes with Stage-1 kill gates + strict Law-5 cross-pillar audit: what transfers by exact operator vs what fails).
   - Exact citation discipline: Theorem A solves the `k = 3` case of Furedi-Simonovits (2013, arXiv:1306.5167) Conjecture 14.12 (attributed to Erdos); Erdos Problem #23 (`k = 2`, triangle-free) remains OPEN.
   - Exact 3-mode R4 parity receipt + SHA-256s.
4. Write a concise `<= 25`-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/NEIGHBORS_SUMMARY.md` containing: exact `k = 4` certified rational bound & status (N0/N1/N2 + exact/sampled), `U-2..U-5` headline results, SHA-256s, 3-mode R4 parity status, and headline Why-Peel bedrock.

STYLE RULES (STRICT):
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere in either markdown file!
- ZERO internal ticket/SOP IDs inside mathematical claims, ZERO model/vendor names, ZERO `/home/` paths in markdown outputs.
- Honest Law-4 tags throughout.
