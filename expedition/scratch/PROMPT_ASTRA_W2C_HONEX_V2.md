You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 2C Strike 1: `Hone-X v2` — Addressing Every Limitation of Moonshot 2 (Apples-to-Apples INT8 Shootout, Exact Addressable Recall + Contraction-Certified Ternary Refinement)**.

CONTEXT ON DISK (READ-ONLY SOURCE — DO NOT MODIFY `[REDACTED_SECRET:unix_home_path]/Projects/astra-m2-honex`):
- Your Moonshot 2 (`Hone-X`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-m2-honex`, commit `916998529a`) achieved `64/64 []` Pure-`Init` Lean `4.36.0` proofs, beat matched-param/MAC RoPE on Tiny Shakespeare (`2.7502` vs `2.8083` BPB; stationary `2.7338`), held `69–71%` raw 4-key recall out to `L=1024` (where RoPE collapsed to `23.83%`), hit `66.7%` mean (`2/3` seeds `100%` exact `605 B` tables) on `S5` learned bijection out to `L=4096`, and ran at `411,563 tok/s` (`47.76x` RoPE at `L=4096`, `35 B` state)!
- **AND** your honest Law-4 audit pinpointed 4 exact limitations to attack now:
  1. **Raw short-context recall gap:** On raw `4-key recall` (no rule supplied), `Hone-X` got `69.14%` at `T=16` (vs RoPE `99.87%`) because byte deposits collide in fixed wire positions without learned key-addressable content routing.
  2. **Seed stability on learned group bijections:** `2/3` seeds learned exact `605 B` $S_5$ tables while Seed 61 missed `[4,0]`.
  3. **Refinement convergence:** Only `30.55%` of states settled by step 3 of $z_{k+1} = Q(z_0 + b + R z_k / 64)$ because $R$ had no explicit contraction constraint!
  4. **Apples-to-apples speed comparison:** Moonshot 2 compared FP32 RoPE vs INT8 Hone-X, conflating architecture and arithmetic.

MISSION & WORKSPACE:
- Create a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-honex-v2` (local git repo, zero push/PR, zero new GitHub repo; copy/adapt from `[REDACTED_SECRET:unix_home_path]/Projects/astra-m2-honex` cleanly without modifying M2).
- Design, formally verify, and benchmark **`Hone-X v2`**:
  1. **Associative Key-Addressable Semidirect-Product Monoid (`O(log T)` parallel scan, compact constant state `<=128 B`):** Upgrade the wire-permutation state to carry a **bounded last-write-wins keyed slot table + group-action wire register** that remains **strictly associative** under block composition! Prove associativity, identity, bounded-size invariant, AND exact $K$-key retrieval + $S_5$ composition theorems in **Pure-`Init` Lean `4.36.0` (`[]` axioms, `0` unused `Prop` binders)** under `flock -w 900 /tmp/astra_lean_pool.lock`.
  2. **Contraction-Certified Ternary Refinement ($\|R\|_\infty < 64$ / Gershgorin-Lyapunov Contractivity):** Enforce an exact integer row-sum bound ($\sum_j |R_{ij}| \le M < 64$, e.g. $M \le 48$) proved in Lean `4.36.0` to guarantee strict $\ell_\infty$ contraction and bounded-step fixed-point convergence (measuring actual step-3 settling rate vs M2's `30.55%`!).
  3. **Matched Multi-Seed Evaluation (`3–5` seeds, CPU-only, `<1.5 GiB` RAM, `CUDA_VISIBLE_DEVICES=""`):**
     - Test BOTH **raw `4-key recall`** (`T=16 -> 1024`, target beating `95%+` at ALL lengths with zero rule supplied!), **raw `S5` learned bijection** (`T=16 -> 4096`, improving seed reliability over `2/3`), AND **Tiny Shakespeare (`>=150K–300K` params if fast enough on CPU, plus exact `80K` matched comparison against M2 & RoPE)**!
     - Run a **STRICT APPLES-TO-APPLES C11 `-O3 -march=native` BENCHMARK** comparing **INT8 RoPE (with quantized INT8 KV cache + INT8 matmuls)** vs **FP32 RoPE** vs **INT8 Hone-X v2** vs **FP32 Hone-X v2** at `L=16, 64, 256, 1024, 4096`, isolating **pure architectural speedup** from **arithmetic (INT8 vs FP32) speedup**, with bit-exact C/Python parity!

STRICT VERIFICATION & RULES:
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` RAM, `flock -w 900 /tmp/astra_lean_pool.lock` on all Lean commands.
- Zero paid APIs, zero pushes, zero bare `assert`s, `3x -I -B` byte-identical, UBSan clean on C11, R5 negative controls / mutant kills.
- Write compact `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2C_HONEX_V2_DEC11.md` with verbatim algebraic laws, Lean `[]` axiom counts, exact before/after M2 vs v2 tables (recall, S5 seed success, settling %, BPB, AND separated INT8-vs-INT8 + FP32-vs-FP32 tok/s at `L=16..4096`), Law-4 caveats, and SHA-256 hashes.
