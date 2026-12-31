# Frontier Pure-Mathematics & Algorithmic Breakthrough Strike: Exact Kauers-Moosbauer Flip-Graph Witt-Carry Theory for AlphaTensor `<4,4,4>` Rank-47 / `<4,4,5>` Rank-63 / `<5,5,5>` Rank-96 + Tightening Binary `L_2* <= 28` & Ternary `L_3* <= 32`

## Authoritative Verified Inputs on Disk (Read First!)
1. Full 20-scheme real AlphaTensor mod-4 Witt-carry census (verified 3-mode stdout SHA `6f0325be84c1`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra120_fmm_real_witt_and_budnitz_audit/ASTRA120_FMM_REAL_WITT_AND_BUDNITZ_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra120_fmm_real_witt_and_budnitz_audit/verify_fmm_witt_budnitz.py`
2. Real AlphaTensor `F_2` factorizations & flip-graph code on disk:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/t0_raw/fastmatrixmultiplication/schemes/known/alpha_tensor/factorizations_f2.npz`
   - Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/t0_raw/fastmatrixmultiplication/` (flip graph & lifting helpers if present).
3. Earlier verified Witt-carry bridge & universal `<2,2,2>` / `<3,3,3>` flip-component report (3-mode SHA `ed4dc5034f1a`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra119_witt_upper_and_fmm_bridge/ASTRA119_WITT_UPPER_AND_FMM_BRIDGE_REPORT.md`

## Core Frontier Breakthrough Questions (100% Exact Integer Arithmetic, Zero Floats!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/`.

### Part 1: Exact Algebraic Law of a Kauers-Moosbauer Flip on the Mod-4 Witt Carry!
Consider ANY binary ($\mathbb{F}_2$) tensor decomposition $T = \sum_{i=1}^R u_i \otimes v_i \otimes w_i \equiv M \pmod 2$.
A **Kauers-Moosbauer flip** operates on two rank-1 terms sharing a factor in one mode — say $u_1 = u_2 = u$ — replacing
$$u \otimes v_1 \otimes w_1 + u \otimes v_2 \otimes w_2 \;\longmapsto\; u \otimes (v_1 + v_2) \otimes w_1 + u \otimes v_2 \otimes (w_1 + w_2)$$
over $\mathbb{F}_2$ (and similarly in modes 2 or 3, or any $\mathrm{GL}_2(\mathbb{F}_2)$ basis change on a shared-factor pair, plus `reduce` if a factor becomes 0, or `plus` / `split` moves).
1. **Derive and PROVE the EXACT integer/mod-4 formula for $\Delta\mathrm{carry}(T \to T')$ and $\Delta\mathrm{Im}(\mathrm{d}T)$ under a single Kauers-Moosbauer flip!**
   - Specifically: does a flip preserve $\mathrm{carry}(T, M) \pmod{\mathrm{Im}(\mathrm{d}T)}$, OR can a flip **CREATE OR ANNIHILATE** a mod-4 Witt-carry obstruction?!
   - Prove the EXACT algebraic condition on the shared-factor pair $(u; v_1, w_1; v_2, w_2)$ under which the flip changes the obstruction class $[\mathrm{carry}(T, M)] \in \mathrm{coker}(\mathrm{d}T)$!
   - Test both cases on minimal exact finite witnesses (if flips can change liftability, exhibit the SMALLEST exact rank-$R$ binary tensor pair $(T, T')$ connected by 1 flip where $T$ is mod-4 obstructed and $T'$ is mod-4 liftable — OR prove flip-invariance if invariant!).

### Part 2: Flip-Graph Attack on AlphaTensor `<4,4,4>` Rank-47, `<4,4,5>` Rank-63, and `<5,5,5>` Rank-96!
Apply your Part 1 theorem directly to the 3 real mod-4 obstructed AlphaTensor $\mathbb{F}_2$ schemes (`<4,4,4>` R47, `<4,4,5>` R63, `<5,5,5>` R96):
1. **Measure the exact flip-graph neighborhood & reachable component** from `<4,4,4>` R47 (and `<4,4,5>` R63, `<5,5,5>` R96):
   - How many valid flips exist directly from `<4,4,4>` R47, `<4,4,5>` R63, `<5,5,5>` R96? (Also check `plus` + flip + `reduce`!)
   - **CRITICAL EXPERIMENT:** For EVERY flip neighbor (and multi-step flip-graph walk, guided by minimizing the mod-4 obstruction defect / dual-detector pairing or maximizing tangent rank $\mathrm{rk}(\mathrm{d}T)$!), check whether:
     - **(A) Structural Obstruction:** Does EVERY explored flip neighbor of `<4,4,4>` R47 (and `<4,4,5>` R63 / `<5,5,5>` R96) remain mod-4 obstructed — and WHY (is there a flip-invariant dual detector subspace or a smaller/deeper obstruction invariant shared by the entire flip component, or does the flip-graph isolate/trap the obstruction)?!
     - **(B) Historic Unlock:** Does ANY flip-graph path from `<4,4,4>` R47 (or `<4,4,5>` R63 or `<5,5,5>` R96) reach a **MOD-4 LIFTABLE** scheme?! If YES, immediately test **mod-8, mod-16, and exact $\mathbb{Z}$ / rational lifting**!!
   - Also check **what happens under a 1-step `plus` move** (`R=47 -> R=48` for `<4,4,4>`!): does adding 1 trivial cancelling pair + flips yield a **mod-4 / $\mathbb{Z}$-liftable `<4,4,4>` rank-48 scheme**?! (Remember: Strassen is 49 over $\mathbb{Z}$; a clean integer/exact `<4,4,4>` rank-48 scheme over $\mathbb{Z}$ or $\mathbb{Z}/4\mathbb{Z}$ would be extraordinary!)
   - Also investigate **WHY** the 3 obstructed AlphaTensor schemes (`<4,4,4>` R47, `<4,4,5>` R63, `<5,5,5>` R96) are obstructed while the other 17 lift: inspect their dual detectors (sizes `272, 320, 541`) — can you find MUCH SMALLER / structural dual detectors (e.g., low-rank or block-structured detectors) or an explicit sub-tensor / sandwich-group symmetry explanation?!

### Part 3: Tightening the Unrestricted Witt-Carry Upper Bounds (`L_2* <= 28` and `L_3* <= 32`)!
We currently have:
- Binary unrestricted Witt carry: **`16 <= L_2* <= 28`**
- Ternary unrestricted Witt carry: **`13 <= L_3* <= 32`**
Now that we know BOTH the flip-graph geometry AND non-abelian chiral group-ring obstructions (`A_4`, `A_4 × C_2` from `ASTRA-120`!):
- Attack the upper bounds **`L_2* <= 28`** and **`L_3* <= 32`** directly! Can you construct an **EXPLICIT binary zero-sum mod-2 cancellation with nonzero Witt carry of length $L < 28$** (e.g., `24`, `22`, `20`, or lower — via non-abelian groups, FMM-derived cancellations, flip-derived tensors, or exact integer/GF(2) search on `5×5×5` / `5×5×6` / `6×6×6`!) OR an **EXPLICIT ternary zero-sum mod-3 cancellation with nonzero Witt carry of length $L < 32$** (e.g., `24..31`!) — OR prove a sharper new lower bound (`L_2* >= 17` or `L_3* >= 14`)?!
- Verify EVERY candidate witness with 100% exact integer arithmetic (checking `sum = 0 mod p` AND exact mod-`p^2` non-liftability via explicit dual detector!).

## Strict Deliverables & Verification
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/`:
1. `ASTRA121_FLIP_WITT_COHOMOLOGY_REPORT.md` (rigorous mathematical theorems, complete proofs, exact tables, flip-graph statistics, dual-detector analysis, and any improved $L_2^*$ or $L_3^*$ witnesses/bounds!).
2. `verify_flip_witt_cohomology.py` (100% stdlib exact `int` arithmetic — ZERO numpy/scipy/floats! Deterministic, self-contained, fast `< 180s`, verifying EVERY theorem, flip law, AlphaTensor flip-graph census/path, and any new Witt-carry witness!).
3. Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0B` stderr, `PYCACHE=0`).
4. Write a concise `<=26`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/ASTRA121_FLIP_WITT_COHOMOLOGY_RECEIPT.md`
   summarizing the exact flip-law theorem, AlphaTensor `<4,4,4>` R47 / R48 / `<4,4,5>` R63 / `<5,5,5>` R96 flip-graph results, any tightened $L_2^*$ / $L_3^*$ bounds, 3-mode stdout SHA-256, wall times, and `PYCACHE=0`.
