# Brief: spec-r5-corpus-builder (`EXP-WC-SPEC-R05-CORPUS` — Zero-Leak Stage-4 Verified Lean 4.36.0 Corpus)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Goal & Scientific Hypothesis
`wc-spec` Round 03 (`T3=24/30`, `K=2=53/120`) and Round 04 (`T1=17, T2=9 [4x], T4=15, p@4=51/120, union=60/120`, Blinded R2 `PASS`) are already complementary (`65/120 = 54.2%` across tiers!). Round 04 diagnostics identified three concrete corpus bottlenecks capping `Gemma-4-31B-it` below `70+/120` (`pass@1 > 50/120`):
1. `0/700` `QRat` teacher proofs & `0/20` coverage on **6 nonlinear `T2` subfamilies** (`Nat`/`Int` quadratics/products, `Div`/`Mod` Euclidean lemmas, strict/non-strict order inequalities, `QRat` field/order identities, inductive/recursive structural lemmas, finite-sum/telescoping identities).
2. `75.4%` broken fragment contexts in Stage-3 rows (missing helper declarations/types so statements didn't compile standalone).
3. Under-representation of balanced `T3` (exact algebraic/Riccati/linear/matrix/Hadamard/lattice identities) + `2048`-tok Riccati `K=2` repair traces.

## Execution Plan
1. **Inspect existing pipeline (read-only on `$HOME/Projects/wc-spec`):**
   - Inspect Stage-3 corpus builder scripts, `experiments/round_04_t2_recovery/` diagnostics, and the `120` unseen eval fingerprint (`fp=5cf85359603e9b0c...`) to understand exact schema, JSONL fields, `QRat` definitions/conventions, and leak-filter code (`<=120L` slices via `rg -n`).
   - Do NOT edit files inside `$HOME/Projects/wc-spec` directly (keep workspace in `$HOME/Projects/expedition/scratch/wc_spec_stage4_corpus/`).
2. **Nebius Token Factory Setup (Strict Budget & Secret Hygiene):**
   - Load Nebius API key strictly in-memory via `utf-8-sig` from `$HOME/chabi/` (NEVER print, log, or write the key to disk!).
   - Query live `/v1/models` endpoint to pick the strongest fast math/Lean teacher models available on Nebius TF.
   - **Hard budget cap: `$4.00`** of Nebius TF balance (log exact prompt/completion tokens & USD cost per call).
3. **Generate & 100% Live Lean 4.36.0 Verify Stage-4 Corpus:**
   - **Clean Stage-3 base:** Filter prior Stage-3 rows (`wc-spec-scale-cache:/corpus_stage3/` or local cache) to **100% standalone-compiling full contexts** (repair missing `structure`/`def` preamble or drop unrepairable broken fragments; verify every kept row compiles cleanly in live Lean 4.36.0!).
   - **Synthesize & verify new `T2` Gold (`>= 400` unique verified theorems):** Covering custom Pure-`Init` `QRat` (exact rational pairs with normalized gcd/positivity/field/order laws) + all 6 nonlinear `T2` subfamilies.
   - **Synthesize & verify new `T3` Gold (`>= 250` unique verified theorems):** Exact algebraic, Riccati/recurrence, linear/matrix/orthogonal/Hadamard/lattice invariants (preserving R03's `24/30` strength without overfitting).
   - **Synthesize & verify `K=2` Error-Repair Traces (`>= 250` pairs, `<=2048`-tok):** Real Lean 4.36.0 compiler error messages paired with verified fixes, explicitly including `QRat`, nonlinear `T2`, and `2048`-tok Riccati problems!
   - **Strict Verification Gates on EVERY row:**
     - Live Lean 4.36.0 compilation `RC=0`, `0` Mathlib imports (`Pure-Init` only), `0` `sorry`/`admit`/`axiom`, `#print axioms` strictly `Init.*` (0 `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`), and `P385` zero-escape check!
     - **ZERO-LEAK gate vs `120` unseen eval (`fp=5cf85359603e9b0c...`):** `0` exact match, `0` alpha-normalized AST match, `0` 13-gram token overlap, verified by an independent deterministic `verify_stage4_corpus.py` (`3x -I -B` bit-identical!).
     - Generate `manifest.json` with SHA-256s, subfamily counts, token-length histograms, leak-check receipt, and exact Nebius USD spend.
4. **Upload to Modal Persistent Volume:**
   - Upload verified Stage-4 corpus to Modal Volume `wc-spec-scale-cache:/corpus_stage4/` (`modal volume put`, verify remote listing & byte sizes match `manifest.json`).
   - Write concise receipt `$HOME/Projects/expedition/scratch/CORPUS_STAGE4_RECEIPT.md` (with `sha256sum`, counts by tier/subfamily, `0`-leak proof, Nebius USD spend, Modal volume path).

## Done Contract
Zero local GPU usage; keep RAM bounded (`<=4` parallel Lean workers, `nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, counts, `0`-leak receipt, Nebius USD, Modal volume path, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
