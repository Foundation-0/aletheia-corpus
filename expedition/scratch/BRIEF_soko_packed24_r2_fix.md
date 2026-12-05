# Brief: `ahrazzle/soko` `Packed24` + Flow-Cut Transfer R2 Closure (`1 P0 | 5 P1` from `AUDIT_SOKO_PACKED24_R1_DEC05.md`)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_SOKO_PACKED24_R1_DEC05.md` and close **ALL `1 P0 + 5 P1`** (plus high-value `P2`s) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/` with 100% mathematical & benchmarking honesty (`$0`, `ELF=0`, `PYCACHE=0`).

## Required Closures
1. **`P0-1` (`verify_packed24_ternary.py:733-748`):**
   - Replace the unfalsifiable `init_phi=9, delta in (0,-1,-2)` dummy loop with a REAL state-transition conservation check on concrete board/collar push transitions (explicit legal-move generator on grid states with real stone/box/collar positions, verifying `Phi(s') <= Phi(s)` across legal transitions AND explicit R5 negative control injecting an illegal teleport/creation move that violates conservation and gets caught!).
2. **`P1-1` (`packed24_lut.c:1026-1037` Fair Aligned Benchmark — ZERO Rigged Sizes!):**
   - Eliminate the rigged `cols=4160` (`%160==0` vs `%128==64`) benchmark!
   - Benchmark across **fair, mutually aligned LLM layer widths** (`cols = 4096, 5120, 6400, 11008`, including `lcm(160, 128) = 640` multiples `5120`, `6400`!) AND report BOTH:
     - Exact **`-20.0%` (`4:5`) weight-byte & DRAM-traffic reduction** vs 2-bit ternary, AND
     - **Honest AVX2 throughput ratio** (never claim a fake speedup if AVX2 `vpshufb` LUT vs 2-bit unpack is `0.85x..1.05x` compute-bound in L3 vs bandwidth-bound in DRAM — state the exact empirical crossover / DRAM-vs-L3 regime honestly per Law 4!).
3. **`P1-2` (`T_A11` Concrete 243-Entry LUT Indexing in Lean `4.36.0`):**
   - Upgrade `T_A11` so Lean proves equivalence of the **actual 243-entry precomputed LUT lookup (`lut243[b]` / dot-product table)** against exact `unpack5` ternary inner product (still `[]` zero axioms!).
4. **`P1-3` (`BedrockConserved` Concrete Instantiation in Lean `4.36.0`):**
   - Keep the general parametric conservation theorem `T_B4` AND instantiate it with a **concrete `BedrockConserved` grid/box push transition relation** (proving concrete legal pushes preserve/do not increase the bedrock potential, yielding concrete unreachability of deficit targets — still `[]` zero axioms!).
5. **`P1-4` (Fail-Closed Axiom Verifier):**
   - Add a deterministic fail-closed verification check (in `verify_packed24_ternary.py` or a companion check script) that runs `lake env lean VerifyAxioms.lean` (or checks every theorem) and exits non-zero if ANY theorem depends on ANY axiom (including `propext`/`Quot.sound`/`Classical.choice` — must match literal `does not depend on any axioms` on `100%` of theorems!).
6. **`P1-5` (Asserted PQ/Lawler/C-Ratio Gates & Cross-Language C↔Python Golden Parity):**
   - Explicitly assert ALL PQ `sink_minimal` cut, Lawler gadget, and compression-ratio gates inside `verify_packed24_ternary.py` (no unasserted prints!).
   - Generate deterministic golden test vectors (including edge lengths `N % 5 != 0`, `N % 128 != 0`, sentinel byte rejection `243..255`) verified bit-for-bit identically between `verify_packed24_ternary.py` and `packed24_lut.c` (under `ASan+UBSan`, deleting compiled binaries before exit so `ELF=0`!).

## Mandatory Verification (`$0`, `ELF=0`, `PYCACHE=0`)
- Lean `4.36.0`: `3x lake build RC=0` (`0` warnings), `100%` theorems literal `[]`, `leanchecker --fresh RC=0`, `--lean-audit PASS`.
- Python: `5x -I -B` + `-O` + `-W error` bit-exact SHA-256, all R5 controls PASS, `0` float/Div/Pow/assert.
- C11: `-O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-sanitize-recover=all` (`0` stderr, C↔Python golden parity PASS, then **delete all binaries** -> `ELF=0`!).
- Single-path `audit-check --safety-scan PASS` on every target file & receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOKO_PACKED24_R2_CLOSURE_RECEIPT.md`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (`P0/P1` closures, Lean theorem count + `[]`, honest fair aligned `5120`/`6400`/`4096`/`11008` C11 results, C↔Py parity, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
