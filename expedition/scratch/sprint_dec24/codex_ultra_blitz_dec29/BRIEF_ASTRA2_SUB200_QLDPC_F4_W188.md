# ASTRA-2 (INVERT-OP v1 `[COMMUTATOR-LIFT]` + `[GAUGE-RELEASE]`): Sub-200 Non-Abelian Bilayer qLDPC Gross-Beater, Unconditional F4 Hermitian Grassl Records & Non-Even W(188,w)

## Verified Launchpad Inputs Already on Disk (Read Directly!)
1. **Verified Sub-200 Non-Abelian Bilayer qLDPC Shortlist:**
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/metacyclic_sub200_shortlist.json` (52.5 KB)
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/READY3_SIEVE_REPORT.md`
   - Top candidate already verified `H_X H_Z^T = 0`, `[A,B] != 0`, `0+0` 4-cycles: **`C_24 ⋊_17 C_2` (`n=96, k=16, w=5`)** plus Top-20 non-Abelian metacyclic/group-algebra candidates (`n in [96, 200], w <= 6, k >= 12`).
2. **Verified 3,490-Cell F4 Hermitian Grassl Sweep Results:**
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/READY3_F4_EXTENDED_REPORT.md`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/f4_hermitian_full_hits.json`
   - Already certified: **2 UNCONDITIONAL strict Hermitian-cut wins** (`[191,10]_4: 136->135`, `[195,10]_4: 139->138`) + **4 EXTENSION-LICENSED strict Hermitian-cut wins** (`[98,16]_4: 61->60`, `[116,7]_4: 83->82`, `[143,13]_4: 97->96`, `[196,7]_4: 143->142`), plus 121 ordinary Delsarte hits vs pinned table.

## Three Frontier Strikes (Prioritize Track A & Track B; Attack Track C If Time Permits)
### Track A (`[COMMUTATOR-LIFT]` — Sub-200 Non-Abelian Bilayer qLDPC Gross-Beater!)
- Escape the `n=672` Abelian plateau (`Foundation-0/math0#489`) by computing **EXACT or certified tight quantum distances $d_X, d_Z$** (using exact ILP / branch-and-bound / Meet-in-the-Middle / Brouwer-Zimmermann over $\mathbb{F}_2$, NEVER heuristic-only claims!) for `C_24 ⋊_17 C_2` (`n=96, k=16, w=5`) and the entire Top-20 non-Abelian shortlist — PLUS expand to non-Abelian groups of order `36..100` (`n=72..200`, e.g., $A_4 \times C_m$, $S_4 \times C_m$, $D_m$, $Q_8 \times C_m$, $C_a \rtimes C_b$, `SL(2,3)`, `GL(2,3)`), optimizing for weight `w <= 6`, `0` 4-cycles, and **beating IBM's Gross code `[[144, 12, 12]]`** (`k d^2 / n > 12`, e.g., `[[144, 12, >12]]`, `[[128..196, >=12, >=12]]`, or a strictly superior sub-200 `w=6` / `w=5` code with verified `C_X, C_Z` circuit-level distance & syndrome-extraction schedule!).
- Verify exact CSS orthogonality `H_X H_Z^T = 0`, exact rank/dimension `k`, exact minimum weight $d = \min(d_X, d_Z)$ (with full proof/ILP gap=0 certificate, not BP-OSD upper bound only!), and compare honestly against published Gross/BB/2BGA/non-Abelian GB tables (Bravyi et al. 2024, Lin-Pryadko, Wang-Mueller, Voss et al., Eberhardt-Steffan).

### Track B (Unconditional F4 Hermitian Grassl Records — Live `codetables.de` Prior-Art Check + Lifting the 4 Extension-Licensed Cells!)
- Cross-check the **2 UNCONDITIONAL** (`[191,10]_4`, `[195,10]_4`) and **4 EXTENSION-LICENSED** (`[98,16]_4`, `[116,7]_4`, `[143,13]_4`, `[196,7]_4`) + top ordinary hits against live Grassl `codetables.de` upper bounds (Law 4: NEVER claim stale table entries as new records!).
- Prove **UNCONDITIONAL** nonexistence (closing the extension-license gap via exact case-split on non-extendable codes or `m=3,4` Hermitian cuts / puncturing+shortening induction) for as many of the 4 extension-licensed cells (`[98,16]_4`, `[116,7]_4`, `[143,13]_4`, `[196,7]_4`) as mathematically possible! Certify every Farkas dual in zero-float `int`/`Fraction`.

### Track C (`[GAUGE-RELEASE]` — Paired Non-Even Weighing Matrices `W(188, w)` if time permits)
- Test whether releasing the even-row-sum gauge constraint on negacyclic / two-circulant / group-developed designs yields any new exact weighing matrix `W(188, w)` witness for open weights `w` (verified exact `W W^T = w I` over `int`!).

## Strict Verification & Deliverable
- Zero-float 3x R4 exact verifier (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
- Standalone pure-`Init` Lean 4.37.1 module `NonAbelianQldpcAndF4Bounds.lean` (imports ONLY `Init`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, `leanchecker --fresh RC=0` under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`) certifying the best verified qLDPC code(s) (`H_X H_Z^T = 0`, dimension, weight) and/or unconditional $\mathbb{F}_4$ Hermitian theorem!
- Write `ASTRA2_QLDPC_F4_W188_REPORT.md` in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra2_sub200_qldpc_f4_w188/` (do NOT push to GitHub — a dedicated shipper verifies & opens the PR).
