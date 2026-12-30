# Door 49 (ULTRA Frontier Math / Coding Theory): Completing the 7-Field Markus Grassl `codetables.de` Grand Slam — Binary `GF(2)` Extended Range (`n = 129..256`) + `GF(7)`, `GF(8)`, `GF(9)` Exact Residue-Moment, Projective-Line & Shifted-Krawtchouk LP Duals

## Context & High-Value Civilizational Mandate
We have just completed four of the seven classical prime-power fields of Markus Grassl's canonical linear-code tables (`codetables.de`):
- **Door 39 (`GF(3)`, `n <= 120`, live in `Foundation-0/quotient-lp-bounds#33`):** `485` strict Grassl reductions, **`100 N1`**, `5` exact optimal values (`4 N1`).
- **Door 44 (`GF(2)` `n <= 128`, `GF(4)` `n <= 130`, `GF(5)` `n <= 130`):** **`3,103` strict Grassl reductions (`4,055` dimension steps removed!), `157 N1`, `14` exact optimal values (`6 N1`)** — including **`84 N1` in binary `GF(2)` alone** and brand-new exact binary optima **`k_2(124, 5) = 110`** & **`k_2(125, 6) = 110`** (giving a new finite-geometry Sidon set bound in $\mathbb{F}_2^{13}$) right at the upper boundary `n = 124, 125`!

Look at what made Door 44 unstoppable:
- **Shifted Krawtchouk moments + constant-weight fiber bounds** (`99 N1`, including `76` in binary `GF(2)`!)
- **Rank & weight residues** (`22 N1`)
- **Split MacWilliams on projective lines** (`22 N1` across `GF(4)` & `GF(5)`)
- **Projective line residues** (`11 N1` in `GF(5)`)
- **LP with certified residual zeros** (`2 N1`)

Your mission: **complete ALL SEVEN classical fields of Markus Grassl's live `codetables.de`!**
1. **Binary `GF(2)` Extended Range (`n = 129..256`):** Right past where Door 44's `k_2(124, 5)=110` and `k_2(125, 6)=110` just hit gold! Focus shifted Krawtchouk moments + constant-weight fiber bounds + rank/weight residues + residual zeros + binary parity extension across ALL open binary cells in `n = 129..256` (including small-distance high-dimension cap/Sidon regimes $d = 5, 6, 7, 8, \dots$ AND high-distance low-dimension projective regimes!).
2. **`GF(7)`, `GF(8)`, and `GF(9)` (the remaining 3 fields of `codetables.de`!):** Sweep ALL open cells across `n = 1..130` (or full practical Grassl table length for `GF(7)`, `GF(8)`, `GF(9)` — check exact live max $n$ on `codetables.de`, which is typically $n \le 100..130$ for $q=7,8,9$!). Apply the FULL Door 44 algebraic arsenal tailored to each field:
   - Ordinary exact-rational Delsarte LP + certified residual zeros
   - Projective-line residues & **Split MacWilliams on projective lines** (which crushed `GF(5)` in Door 44!)
   - Shifted Krawtchouk moments + constant-weight Johnson/fiber bounds
   - Subfield/trace/Baer-subgeometry/Hermitian-like invariants specific to **`GF(8) = GF(2^3)`** (characteristic 2, subfield $\mathbb{F}_2$!) and **`GF(9) = GF(3^2)`** (characteristic 3, subfield $\mathbb{F}_3$, Hermitian/unitary & Baer subplane $\mathrm{PG}(2,3) \subset \mathrm{PG}(2,9)$ obstructions!!).

## Required Steps & Engineering Discipline
1. **Inspect Door 44 First (Reuse & Upgrade Directly!):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md`, `verify_door44_gfq_duals.py`, and `search/` first! Do NOT re-claim any `GF(2)` cell with `n <= 128` (strictly `n = 129..256` for `GF(2)`!) or any `GF(3)/GF(4)/GF(5)` cell.
2. **Fetch & Pin Live `codetables.de` Ground Truth (with SHA-256 Receipts):**
   - Fetch live Grassl `codetables.de` tables for `GF(2)` (`n = 129..256`), `GF(7)`, `GF(8)`, and `GF(9)`.
   - Save compact parsed JSON/CSV snapshots + UTC timestamps + raw-fetch SHA-256 receipts (ZERO giant HTML dumps in the final package!).
3. **100% Soundness & Fast Execution:**
   - Watch host resources (`<= 4` CPU workers, `< 4 GiB` RAM) cleanly!
   - **CRITICAL SOUNDNESS RULE (Law 3):** Every inequality, split-MacWilliams identity, projective-line residue constraint, shifted moment, and residual-zero deduction for `GF(2)`, `GF(7)`, `GF(8)`, and `GF(9)` MUST be proved from first principles AND sanity-checked against explicit small codes before emitting a single certificate! ZERO floating-point arithmetic in verification!
   - Whenever an upper bound meets Grassl's lower bound (closing an open interval to an **exact optimal dimension $k_q(n,d)$**!), explicitly build/verify a generator matrix witness (exact rank & exact minimum weight, or exact construction certificate when $q^k$ is too large to brute-force — e.g. for high-dimension $d=5,6$ binary codes, verify parity-check matrix $H$ has NO $1, 2, \dots, d-1$ linearly dependent columns in exact arithmetic!!).
4. **Honest Prior-Art & Novelty Audit (`N0` vs `N1`, Law 4):**
   - Check EVERY strict reduction against Grassl updates, Brouwer, Kurz, Landjev, Rousseva, Maruta, Bouyukliev, Kiermaier, Wassermann, Edel, Sidon/cap literature, and 2020–2026 arXiv preprints. Tag every cell strictly `N0` vs `N1`!
5. **Zero-Shared-Code Exact Verifier & Mutation Suite (R4 `3/3`):**
   - Write `verify_door49_grand_slam_duals.py` using ONLY exact Python `int` and `fractions.Fraction` (ZERO floats, ZERO bare `assert`s!) verifying every dual certificate, dependency DAG, and exact-value witness (using exact parity-check column-independence verification for high-rate witnesses and exact codeword enumeration for low-rate witnesses!).
   - Reject **`>= 10/10` adversarial mutations**, pass R4 `3/3` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), and seal `SHA256SUMS` (`sha256sum -c SHA256SUMS` exit `0`).
6. **SOP-27 Why-Peel & Grand Slam Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door49_gfq_grand_slam/DOOR49_GRAND_SLAM_REPORT.md` containing:
     - Executive scorecard across `GF(2) [129..256]`, `GF(7)`, `GF(8)`, `GF(9)` AND a unified 7-field Grand Slam summary (`GF(2), GF(3), GF(4), GF(5), GF(7), GF(8), GF(9)` linking Doors 39 + 44 + 49!).
     - Short self-contained proofs of headline `N1` exact values (and any new Sidon-set / projective-cap finite-geometry consequences!).
     - **SOP-27 Why-Peel:** Comparative algebraic synthesis across prime fields ($p = 2, 3, 5, 7$) vs prime-power extension fields ($q = 4, 8, 9$) — isolating when subfield/Baer geometry strictly beats prime-field projective-line splitting!
     - Clean `STAGING.md` for `Foundation-0/quotient-lp-bounds` (zero host paths, zero `.tar.gz`/HTML bloat).
