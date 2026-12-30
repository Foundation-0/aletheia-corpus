# Door 41: Quantum LDPC Wave 2 — High-Distance ($d \ge 6..10$) & Ultra-Low-CNOT-Depth Planar-Layered Fault-Tolerant CSS Frontier Records

## Context
Our Wave 1 qLDPC strike (`door31_qldpc_challenge_records/`) ALREADY discovered and shipped 6 verified CSS frontier records onto `unitaryfoundation/qldpc-challenge` (`PRs #19060..#19064, #19066`: `[[76, 13, 5]]`, `[[21, 9, 3]]`, `[[18, 6, 3]]`, `[[21, 7, 3]]`, `[[9, 5, 2]]`, `[[13, 9, 2]]`).
Look at where the **highest civilizational impact** in fault-tolerant quantum computing sits next: **higher fault-tolerant circuit distances $d = d_{\text{circ}} \in \{4, 5, 6, 7, 8, 9, 10\}$** with low stabilizer weight ($w \le 6$ or $7$), ultra-few planar wiring layers (`<= 2` or `3` layers), minimal CNOT depth, and high encoding rate $k d^2 / n$, directly competing against ALL live entries & open PRs on `unitaryfoundation/qldpc-challenge` (AND cross-checked against Markus Grassl's quantum `codetables.de`!).

## Objective
Discover, construct, schedule (explicit fault-tolerant Stim memory-X and memory-Z syndrome extraction circuits with exact circuit-level distance $d_{\text{circ}} = d$!), and certify **NEW, NON-DUPLICATE** quantum LDPC CSS frontier record candidates strictly beating the live `unitaryfoundation/qldpc-challenge` Pareto frontier (excluding our 6 Wave 1 PRs `#19060..#19066` AND all other open PRs + all 12,088+ published entries!).

### Specific High-Payoff Search Families
1. **Lifted-Product / Two-Block Group-Algebra (2BGA) / Bivariate-Bicycle (BB) & Generalized Bicycle (GB) CSS Codes** over Abelian and non-Abelian small groups ($C_\ell \times C_m$, $D_m$, $A_4, S_4, Q_8, \mathrm{SL}_2(\mathbb{F}_3)$, semi-direct products $C_p \rtimes C_q$) targeting:
   - Weight-5 and Weight-6 CSS codes with **$d = d_{\text{circ}} \in \{5, 6, 7, 8\}$** and **$n \in [30, 144]$**,
   - Specifically hunting Pareto improvements on:
     - **Maximize $k$ / $k d^2 / n$ at fixed $(n, d, w)$** (especially $w \in \{5, 6\}$, $d \in \{4, 5, 6, 7, 8\}$!),
     - **Minimize planar wiring layers (`1` or `2` layers) & CNOT slots** at fixed $(n, k, d)$ (especially `2`-layer planar $d \ge 4, 5, 6$ and `1`-layer planar $d = 3$ if any exist or `2`-layer low-depth $d = 5, 6$!),
     - **Beat `[[72, 12, 6]]` Gross / BB-style benchmarks or intermediate sizes (`n = 36..120, d = 4..8`)** in either $k d^2 / n$, weight $w$, CNOT depth, or wiring layers!
2. **Hypergraph-Product / Balanced-Product / Flag-Assisted Low-Weight CSS Codes:**
   - Check whether flag-qubit or minimal-swap scheduling preserves exact **$d_{\text{circ}} = d$** (zero hook-error distance drop!) while cutting weight $w$ or planar wiring layers!
3. **100% Official-Verifier + Independent Exact Certification (Zero Shortcuts — Laws 3 & 4):**
   - Reuse the frozen upstream verifier/repo schema from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door31_qldpc_challenge_records/` (inspect its official verifier + frozen Python 3.13/Stim venv — DO NOT touch any files inside `door31_qldpc_challenge_records/`! Read-only reference only, create all new work inside `door41_qldpc_wave2_high_dist/`!).
   - Fetch LIVE `unitaryfoundation/qldpc-challenge` `main` HEAD AND ALL open PRs (including our own `#19060..#19066`!) so ZERO duplicates or already-dominated codes are claimed!
   - For EVERY new frontier candidate:
     - Exact code parameters `[[n, k, d]]`, weight $w$, data layers, planar wiring layers, CNOT depth/slots, exact $k d^2 / n$.
     - **EXACT distance $d$ certified by independent exact solver** (SAT / MILP / CP-SAT / exact minimum-weight coset search — NEVER heuristic-only `search_graphlike_errors` without exact verification!).
     - **EXACT circuit-level fault distance $d_{\text{circ}} = d$** on BOTH `memory_x.stim` and `memory_z.stim` verified by Stim + exact DEM / SAT check (no hook-error degradation!).
     - **PASS ALL official `unitaryfoundation/qldpc-challenge` submission checks (`13/13 rc=0`)!**
     - Independent R4 3/3 verifier (`verify_door41_qldpc.py`, zero bare `assert`s, `-I -B`, `-I -O -B`, `-I -B -W error`).
     - Stage clean individual PR patches (`patches/<slug>.patch`), `drafts/<slug>.title.txt`, `drafts/<slug>.md` (clean prose, zero em dashes, zero internal IDs, zero `/home/` paths!), `codes/`, `certs/`, `circuits/`, `SUBMISSION_SHA256SUMS` so `vibe mistral-5-0-flash` can ship them straight upstream!

## Hard Operational Constraints
- **DO NOT touch GPU (`CUDA_VISIBLE_DEVICES=""`) and DO NOT run `lake build` (NO Lean!).**
- **DO NOT push or open any PRs directly** — stage verified patches/drafts locally in `door41_qldpc_wave2_high_dist/` for clean review & shipping.
- Keep RAM `< 2 GiB`, CPU threads `<= 4`.

## Required Deliverable
Write the complete technical report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/DOOR41_QLDPC_WAVE2_HIGH_DIST_REPORT.md`
containing the full Pareto-dominance audit table against live `unitaryfoundation/qldpc-challenge` (`main` + all open PRs including `#19060..#19066`), exact SAT/MILP + circuit-distance proofs, official verifier `13/13` receipts, R4 3/3 output, staged `patches/` & `drafts/`, and `SUBMISSION_SHA256SUMS`.
