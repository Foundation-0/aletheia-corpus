# Wave-10 Final Rapid Sprint #38 — Untouched Radziszowski DS1 Rev. 18 Ramsey Records ($R(J_m, K_n)$, $R(C_m, K_n)$, $R(B_m, K_n)$, Multicolour $C_4/K_n$ + Zero-Axiom Lean 4.37.1)

You are an autonomous frontier extremal-combinatorics researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: execute a **razor-fast 11–14 minute sprint** improving **5–12+ UNTOUCHED published lower bounds** in Radziszowski's **Dynamic Survey DS1 Revision 18** (`https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf`, checking 2024–2026 arXiv updates too), with **ZERO overlap** against our prior Ramsey studies, packaged with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 deterministic replay, and strict prose/hygiene checks!

**STRICT TIME BUDGET:** Target completion in **11–14 minutes**! Do NOT get bogged down in a single huge $N$ — harvest crisp, undeniable, fast-to-certify circulant / 2-block-circulant / Cayley / Paley / Peisert / tabu-annealed Ramsey witnesses with $N \le 135$ where both C++ bitset verification AND zero-axiom Lean 4.37.1 kernel replay finish in seconds!

## Mandatory Scientific & Engineering Rules
1. **Zero-Overlap Exclusion Check (First 60 Seconds):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local33_ramsey_bipartite_ds1_sweep/ASTRA_LOCAL33_RECEIPT.md` (and reuse its DS1 Rev. 18 baseline snapshot / PDF extraction if present in `local33_ramsey_bipartite_ds1_sweep/`!).
   - **STRICTLY EXCLUDE** all previously improved cells:
     - `R(C_4, C_4, C_4, K_4)` (already >= 37),
     - `R(K_{3,8}, K_{3,8})`, `R(K_{4,5}, K_{4,5})`, `R(K_{4,6}, K_{4,6})`, `R(K_{4,7}, K_{4,7})` (already >= 50, 50, 50, 62),
     - `R(J_5, J_8)`, `R(J_6, J_7)`, `R(J_5, K_8)`, `R(J_5, J_9)`, `R(J_5, K_9)`, `R(C_4, K_4, K_4)`, `R(C_4, C_4, K_4, K_4)` (already improved!).
   - Save exact DS1 Rev. 18 section/page citations & checked 2024–2026 arXiv literature in `deliverable/sources.json`.
2. **Prime High-Yield Untouched DS1 Rev. 18 Families (Bitset C++17 `-O3`, `OMP_NUM_THREADS=2`):**
   - **Family 1 — Almost-Complete $J_m = K_m - e$ vs $K_n$ / $J_n$ (DS1 §3.1 p. 16):** Untouched open entries such as $R(J_4, K_{10..12})$, $R(J_5, K_{10})$, $R(J_6, K_7)$, $R(J_6, K_8)$, $R(J_6, J_8)$, $R(J_7, J_7)$, $R(J_7, K_7)$, $R(J_5, J_{10})$!
   - **Family 2 — Cycles vs Cliques & Books vs Cliques (DS1 §3.2, §3.3, §4.3):** Open entries such as $R(C_4, K_9)$, $R(C_4, K_{10})$, $R(C_5, K_7)$, $R(C_5, K_8)$, $R(C_6, K_7)$, $R(C_7, K_7)$, $R(B_m, K_n)$ (books $B_m = K_2 + \overline{K_m}$ vs $K_n$), $R(W_m, K_n)$ (wheels vs $K_n$), $R(K_{2,s}, K_n)$!
   - **Family 3 — Multicolour $C_4 / J_m / K_n$ (DS1 §6.3, §6.4):** Untouched entries such as $R(C_4, C_4, K_5)$, $R(C_4, K_4, K_5)$, $R(C_4, K_3, K_5)$, $R(C_4, C_4, C_4, K_5)$, $R(J_4, J_4, J_4)$, $R(K_3, J_4, K_4)$, $R(C_5, C_5, K_4)$, $R(C_4, C_5, K_4)$!
   - **Family 4 — Off-Diagonal Bipartite $R(K_{s,t}, K_{u,v})$ (DS1 §3.3.1(k) p. 23):** Any untouched diagonal or off-diagonal biclique entries where algebraic (Peisert/Paley/cyclic/product/SA) colourings beat DS1 Rev. 18!
   - Use 128-bit `uint64_t[2]` bitset adjacency representations + circulant / 2-block-circulant / cyclic-plus-tabu-repair search (`OMP_NUM_THREADS=2`), finishing the search phase in `<= 6 minutes` and locking in **5–12+ rock-solid untouched beats**!
3. **Zero-Shared-Code Independent Verification:**
   - Write C++17 exact verifier + **two independent stdlib-only Python verifiers** (`oracle_a.py`, `oracle_b.py`) verifying every witness graph/colouring is symmetric, irreflexive, valid alphabet, and contains ZERO forbidden subgraphs in every colour, with identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error` + adversarial edge-flip tamper rejections!
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Prove EVERY certified Ramsey lower bound cleanly with **`#print axioms` reporting ZERO axioms (`does not depend on any axioms`)** (prefer circulant/vertex-transitive reduction lemmas when helpful so `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` finish in `< 90 seconds` and `< 2 GiB` RAM!).
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Delete `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL38`/`LOCAL33`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, create archive `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/ramsey-ds1-wave2.tar.gz`, and verify extracting it matches byte for byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/ASTRA_LOCAL38_RECEIPT.md` summarizing every beaten DS1 Rev. 18 entry (Ramsey number, published interval, new lower bound, gain, DS1 section/page), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms`, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.
