# Blinded Adversarial Verification Audit: Candidate Proof of D_2(G) <= N^2/121 for Odd Girth >= 11

## Isolation & Scope Rules
- Inspect ONLY the read-only snapshot directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos23_k5_audit/r1/`
  containing `REPORT_LPI283_G1_ERDOS23_K5.md`, `verify_erdos23_k5_4col.py`, and `ERDOS23_K5_CERT.json`.
- Write ALL audit outputs ONLY inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/audit_r1/`
- Your job is to **TRY TO BREAK THIS PROOF**. Treat every lemma, sign convention, boundary case, orbit aggregation, symmetry reduction, and certificate check as guilty until proved airtight.

## Mandatory Adversarial Checklist (Zero Shortcuts!)
1. **Mathematical Soundness Audit (Every Step From Scratch!):**
   - Check the exact definition of `D_2(G)` (minimum number of edges deleted to make `G` bipartite — i.e., `e(G) - maxcut(G)`, confirm whether loops/isolated vertices/disconnected graphs/small `N` / `N = 1..11` / non-simple graphs / blow-ups are handled without ANY off-by-1 `O(N)` error or asymptotic-only assumption!).
   - Check the **5-colouring definition (`0..4`)** in Section 2 of the report:
     - Does EVERY finite simple graph `G` on `N` vertices with odd girth `>= 11` (including disconnected graphs, bipartite graphs, graphs with `D_2(G) = 0`, graphs with non-unique min-cut, vertices at distance `> 4` from the cut or disconnected from cut edges, etc.) admit a colouring satisfying ALL 14 forbidden colour triples?
     - Are ANY valid odd-girth `>= 11` graphs accidentally excluded by the 14 forbidden triples, the 260 cut rows, the 8 min-cut rows, or the 42 stationarity rows?
   - **CRITICAL CHECK ON STATIONARITY / MIN-CUT / BLOW-UP INEQUALITIES:**
     - Check whether the `42` stationarity rows (and `8` min-cut rows, `260` cut rows) hold for **EVERY finite graph `G` on `N` vertices**, OR only for a maximum-weight blow-up / optimal graphon / limit object! If they assume `G` attains the global supremum `F = sup D_2(G)/N^2` (e.g., via compactness / graphon / blow-up optimality), verify carefully:
       1. Does the compactness + blow-up reduction from all finite `N` to an extremal weighted graph / limit actually hold rigorously with ZERO missing diagonal `O(1/N)` term?
       2. Check the exact sign of the diagonal terms when evaluating the 4-tuple average `N^{-4} sum_{v_1,v_2,v_3,v_4 in V}`! (Self-repetitions `v_i = v_j` in `V^4` — are they properly accounted for in blow-ups `G[m]` as `m -> infinity`, where `D_2(G[m]) = m^2 D_2(G)`? WAIT: prove or refute whether `D_2(G[m]) = m^2 D_2(G)` holds for ALL graphs `G`, or only `D_2(G[m]) >= ...` or `<= m^2 D_2(G)`! Remember if a blow-up could have a *smaller* cut by splitting a twin class, `D_2(G[m])` could be STRICTLY SMALLER than `m^2 D_2(G)`, which would INVALIDATE or REQUIRE A PROOF of `D_2(G[m]) = m^2 D_2(G)`! CHECK THIS RUTHLESSLY!)
     - Check the affine-in-`F` argument (`F = 1/121` and `F = 1/4`): verify that EVERY term in the slack identity is genuinely affine in `F`, AND verify that `F <= 1/4` holds unconditionally (since any graph has a bipartition cutting at least `e/2` edges -> wait: can an odd-girth `>= 11` graph have `D_2(G) > N^2/4`? By Mantel / triangle-free Turan, `e(G) <= N^2/4`, and `maxcut >= e/2`, so `D_2(G) <= e/2 <= N^2/8 <= N^2/4` — verify exact chain!).
2. **Independent Zero-Shared-Code Exact Rational Verification (`independent_verify_k5.py`):**
   - Write your OWN completely independent Python verifier (`audit_r1/independent_verify_k5.py`, using ONLY `int`/`fractions.Fraction`, ZERO code copied from `verify_erdos23_k5_4col.py`, ZERO bare `assert`s) that loads ONLY `ERDOS23_K5_CERT.json`, independently constructs the 4-tuple colouring orbits, forbidden triples, cut/min-cut/stationarity identities, and checks exact PSD (`LDL^T` positive pivots) and every orbit slack at `F = 1/121` and `F = 1/4`!
   - Also test adversarial concrete odd-girth `>= 11` graphs (e.g., `C_11`, `C_13`, `C_15`, disconnected `C_11 + K_1`, `C_11 + C_13`, unbalanced blow-ups of `C_11`, Petersen-like / generalized Petersen / Mobius ladders of odd girth `>= 11`, high-girth Cayley graphs if any) to see if ANY graph violates ANY of the encoded inequalities!
3. **Prior-Art Check (`N0`/`N1`/`N2`):**
   - State honestly what is known in the literature for Erdős #23 (`D_2(G) <= N^2/(2k+1)^2` for odd girth `>= 2k+1` — e.g. Erdős-Faudree-Pach-Spencer, Korándi-Roberts-Scott, Beke-Janzer, Grzesik-Volec, etc.) and whether `k = 5` (`1/121`) for all `N` is genuinely open/new (`N2`) or partially known (`N1`/`N0`).

## Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/audit_r1/`)
- `independent_verify_k5.py` (3-mode R4 checked: `-I -B`, `-I -O -B`, `-I -B -W error`)
- `AUDIT_REPORT_ERDOS23_K5_R1.md` (detailed adversarial audit of every step, explicit PASS / FAIL / CONDITIONAL verdict on soundness, zero-shared-code check, and novelty)
- `RECEIPT_AUDIT_ERDOS23_K5_R1.md` (**strictly <= 30 lines**: VERDICT [`PASS` / `FAIL` / `CONDITIONAL`], soundness findings, blow-up `D_2(G[m])` check, zero-shared-code exact check counts & R4 stdout SHA-256, minimal counterexample or gap if any, novelty tag).
