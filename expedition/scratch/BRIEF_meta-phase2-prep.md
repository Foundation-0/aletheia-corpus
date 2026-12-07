# Brief: meta-phase2-prep

Role: Engineer designing and unit-testing **Meta Wave-2 Phase-2** (`$0` live spend in this worker — prep + dry-run + tests ONLY; blinded pre-spend council runs before firing live HTTP!).

## Context
- Remaining expiring Meta credits: **`~$62.852681`** of `$93.37` (`$30.517319` spent in Phase-1), **EXPIRES `2026-12-09 15:00 PST`**!
- Phase-1 receipts: `$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_R7_HTTP_PHASE1_RECEIPT.md` and `LIVE_META_WAVE2_R8_PHASE2_VICTORY_RECEIPT.md`.
- Key Phase-1 yield discovery:
  - `spark_lean_corpus` with `reasoning_effort="medium"` @ `6144` tok truncated `437/540` (`$13.93` for only `88` Lean proofs).
  - `ember_lean_p1`/`p2` with `reasoning_effort="low"` @ `6144` tok hit `857/900` valid JSON -> **`497` live `leanchecker --fresh` Lean `4.36.0` proofs (`1,832` theorems!)** at ~4x higher verified-proof yield per dollar!
- Existing runner & tests: `run_meta_wave2.py` (`@ de532bfa`), `test_meta_wave2.py` (`@ 5fefa56f`, `31/31` PASS).
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Tasks
1. Locate `run_meta_wave2.py`, `test_meta_wave2.py`, and the Phase-1 prompt/output directories. Verify exact Phase-1 spend ledger & per-shard cost/yield table.
2. Design and implement **`--phase2`** support cleanly in `run_meta_wave2.py` (preserving backward compatibility with Phase-1 and offline verification):
   - **Hard budget cap:** **`$56.00`** target / **`$58.00`** hard fail-closed abort ceiling (strictly `<= $62.85` remaining with safety cushion!).
   - **Yield-optimized Lean `4.36.0` + Formal Verification Shard Plan:**
     - Switch ALL Lean shards (including `spark` and `ember` and `wonder`) to **`reasoning_effort="low"` @ `max_completion_tokens=6144`** (or `low` @ `8192` for `wonder` hard frontier — verify supported model params against Phase-1 config!).
     - Maximize verified `leanchecker --fresh` zero-axiom Lean `4.36.0` theorem yield across rich, non-overlapping mathematical domains:
       1. Pure-`Init` algebra, combinatorics, lattice/order theory, number theory, finite automata/graph theory
       2. HBRI / Plato's Key linear-algebraic intertwiners, subspace obstructions, CSR sparsity & transport inequalities
       3. Flow-cut conservation, minimax LP duality, ternary `Packed24` packing/coding bijections
       4. Stochastic thermodynamics / Markov dissipation (`GAP.md` `G1..G8` inspired exact finite-state inequalities) & Reality Spelunking (`R1..R13`) exact discrete invariants
       5. Adversarial formal-spec falsification / counterexample-synthesis + verified Lean proofs
     - **Strict prompt-hash dedup:** Load all Phase-1 prompt hashes and assert `0` duplicates between Phase-1 and Phase-2!
   - **Fail-closed safety gates:**
     - Canary-first mode (`--phase2-canary`, `<= 5` items per model family, `<=$0.10`, enforcing `ERR_CANARY_QUALITY_GATE`: `>=80%` valid JSON, `<=20%` `finish_reason="length"`, `0` HTTP 4xx/5xx fatal errors).
     - Exact strict JSON parsing (`object_pairs_hook`, finite floats), real-time cumulative spend tracker aborting before `$58.00`, atomic checkpoint writes, resume safety, and offline `leanchecker --fresh` Phase-2 harvest (`$0` post-HTTP).
3. Extend `test_meta_wave2.py` to test Phase-2 prompt generation, zero Phase-1/Phase-2 hash overlap, budget ceiling fail-closed abort, canary gate rejection/pass, and offline Lean verification.
4. Run `3x` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, plus `audit-check --safety-scan`.
5. Write exact Phase-2 spec, shard cost breakdown, expected verified yield, and file SHA-256s to:
   `$HOME/Projects/expedition/scratch/META_WAVE2_PHASE2_PREP_RECEIPT.md`

## Constraints
- **ZERO live API calls (`$0.00` spend)** in this worker! NEVER print or read secrets from `chabi/meta.txt` into logs/prompts.
- Stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256s, test counts, total shard count & hard budget cap) + `swarm_wait`.
