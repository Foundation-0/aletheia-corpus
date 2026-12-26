You are hardening `probe_erdos23_neighbors.py` and aligning `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/` to resolve EVERY P1 and P2 finding from the independent mathematical referee report (`BLINDED_AUDIT_K4_ASTRA.md`).

READ FIRST:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/BLINDED_AUDIT_K4_ASTRA.md` (specifically the executive verdict block + P1.1..P1.8 + P2.1..P2.3 + the equality classification proof).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/probe_erdos23_neighbors.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_WHY_PEEL_AND_NEIGHBORS.md`

TASKS:
1. **Harden `probe_erdos23_neighbors.py`** (keep ZERO bare `assert`, ZERO floating-point arithmetic, exact `int`/`Fraction` only!):
   - Fix **P1.5**: Strictly reject floats/decimals/booleans/malformed types when decoding certificate JSON (e.g., pass `parse_float` / `parse_constant` raising `RuntimeError`, enforce exact `int` checks via `type(x) is int`, never `isinstance(x, int)` which accepts `bool`!).
   - Fix **P1.6**: Strengthen schema, dimensions, header, rank, and exact-division validation (reject mismatched block dimensions, bad headers, non-exact division `num % den != 0`, invalid keys, wrong cut counts, etc.) — AND make sure the verifier does NOT overwrite `ERDOS23_NEIGHBORS_CERT.json` unless `--write-cert` is passed (or keeps deterministic read-only check by default when `--check-only` is passed, while preserving clean default CLI behavior that verifies and prints deterministic receipt!). Wait: confirm `ERDOS23_NEIGHBORS_CERT.json` remains valid and matches exact SHA-256 or update it cleanly if schema metadata changed.
   - Fix **P2.2**: Fix any misleading docstrings, lens numbering, or Ising energy normalization notes inside `probe_erdos23_neighbors.py`.
   - Run an explicit tamper-rejection self-test (e.g., float injection, modified hash, dimension mismatch, slack perturbation, diagonal perturbation) confirming EVERY tampered certificate is rejected with `RuntimeError`!
   - Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on hardened `probe_erdos23_neighbors.py` and confirm all 3 exit 0 with byte-identical stdout!
2. **Update `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md`** (and `NEIGHBORS_SUMMARY.md`, `<= 22` lines) to cleanly incorporate ALL referee tightening (`P1.1..P1.8`, `P2.1..P2.3`):
   - `P1.1`: Clarify root-probability normalization of raw cut multipliers.
   - `P1.2`: Clarify that pointwise ordering scores can be positive; only the sum over all 120 orderings carries the certified sign.
   - `P1.3` & `P1.7`: Add the rigorous Equality Classification theorem (balanced `C_7` and `C_9` blow-up uniqueness for `N >= 1` when `D_2(G) = N^2/n^2`, noting explicitly that `2N/n`-regularity alone admits bipartite graphs such as `K_{m,m}` while `D_2 = N^2/n^2 > 0` excludes them!).
   - `P1.4`: Explicitly separate `N = 0` from density/probability/stability statements.
   - `P1.8`: Restrict colour, spectral, and numerical impossibility claims strictly to the supplied evidence.
   - `P2.1` & `P2.2` & `P2.3`: Distinguish target-centered mean square vs variance; fix lens numbering & Ising energy normalization; clearly separate Lean-verified vs independently refereed exact Python vs unverified discovery receipts.
   - Update EGS 1992 citation status (full text now obtained and verified in `PRIOR_ART_LOCK_K4_AND_GENERAL_K.md`!).
3. Write a concise `<= 18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/HARDENING_SUMMARY.md` listing each P1.1..P1.8 and P2.1..P2.3 fix, tampered-cert test results, new SHA-256s, and 3-mode R4 parity result.

STYLE RULES (STRICT):
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere!
- ZERO `/home/` paths or model/vendor names in `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` or `probe_erdos23_neighbors.py`.
