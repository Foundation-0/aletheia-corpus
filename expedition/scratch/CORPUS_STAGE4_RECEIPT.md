# Receipt: `EXP-WC-SPEC-R05-CORPUS` — Zero-Leak Stage-4 Verified Lean `4.36.0` Corpus

- **Timestamp (UTC):** `2026-12-03 19:24Z`
- **Agent / Execution Policy:** `spec-r5-corpus-builder` (CPU-only locally, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `<= 4` parallel Lean workers under `nice -n 10`, **`0` local GPU usage**, **`$0.00` Modal GPU spend**, **`0` edits to `$HOME/Projects/wc-spec`** verified clean via `git status --short`, **`0` secrets** printed/logged/serialized)
- **Live Lean Kernel:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Held-Out Eval Anchor (Read-Only):** `120` unseen Pure-`Init` theorems (`seeds = [42, 1337, 2026]`, `T1–T4` x `30`, `fp = 5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`)
- **Persistent Modal Volume Target:** `wc-spec-scale-cache` -> **`/corpus_stage4/`** (`7/7` files uploaded via `modal volume put`, exact remote byte sizes verified matching `manifest.json` via `modal volume ls --json`)
- **Local Staged Pack & Scripts:** `$HOME/Projects/expedition/scratch/wc_spec_stage4_corpus/stage4_pack/` and `scripts/verify_stage4_corpus.py`

---

## 1. Headline Verified Stage-4 Corpus Counts (All `100.0%` Live Lean `4.36.0` Verified)

| Artifact / Split | Verified Rows | Tier Breakdown (`T1 / T2 / T3 / T4`) | Est. Tokens (`p50 / p95 / max`) | Live Lean `4.36.0` & Zero-Leak Status |
|---|---:|---|---|---|
| **Clean Repaired Stage-3 Base (`base_standalone_clean_sft.jsonl`)** | **`1,005`** | `159 / 384 / 287 / 175` | `1549 / 1994 / 2047` | **`1,005/1,005` (`100%`) live PASS**, `0` broken fragments (`750` repaired + `159` standalone + `96` Stage-3 teacher; `118` eval-prelude 13-gram base rows quarantined) |
| **New `T2` Gold (`t2_gold_verified_sft.jsonl`)** | **`480`** (`>= 400`) | `0 / 480 / 0 / 0` | `1374 / 1997 / 2048` | **`480/480` (`100%`) live PASS**, `480` unique AST, `98` custom Pure-`Init` `QRat` + all `6/6` nonlinear `T2` subfamilies |
| **New `T3` Gold (`t3_gold_verified_sft.jsonl`)** | **`292`** (`>= 250`) | `0 / 0 / 292 / 0` | `1362 / 1608 / 2020` | **`292/292` (`100%`) live PASS**, `292` unique AST, all `6/6` algebraic/Riccati/inductive/matrix/Hadamard/lattice subfamilies |
| **`K=2` Error-Repair Traces (`k2_repair_traces_sft.jsonl`)** | **`428`** (`>= 250`) | `0 / 284 / 144 / 0` | `1867 / 2024 / 2048` | **`428/428` (`100%`) live PASS** (`428/428` Turn-1 real Lean `4.36.0` failures confirmed + `428/428` repaired Turn-2 fixes `RC=0`), `<= 2048` tok |
| **Combined Stage-4 SFT (`stage4_combined_sft.jsonl`)** | **`2,205`** | **`159 / 1,148 / 723 / 175`** | `1542 / 2012 / 2048` | **`2,205/2,205` (`100%`) live PASS**, `0` broken fragments, `0` Mathlib, `0` forbidden axioms, `0` eval leaks |
| **Sound Train-Only Task Pool (`stage4_train_tasks.jsonl`)** | **`1,112`** | `0 / 699 / 413 / 0` | `111 / 702 / 715` | `seeds [201..250]` (strictly disjoint from eval & Stage-3), `1,112/1,112` live soundness verified, `0` overlap |

---

## 2. Subfamily Coverage Addressing All 3 Round-04 Corpus Bottlenecks

| Pillar / Subfamily | New Gold Verified | `K=2` Repair Traces | Key Round-04 Bottleneck Closed |
|---|---:|---:|---|
| `T2 / t2_qrat_field_order` | **`98`** | **`79`** | Replaces Stage-3 `0/700` `QRat` teacher gap: field laws, `QRat.le`/`lt`, `scalePos`, `blend`/`mediant`, `isPos`, `invPos`, & `QRat.reduce` gcd normalization |
| `T2 / t2_div_mod_euclid` | **`137`** | **`96`** | Euclidean `Nat`/`Int` div/mod shifts, affine mod congruences, divisibility & `Nat.gcd` linear combinations |
| `T2 / t2_quad_product` | **`78`** | **`29`** | 2-var `Nat` binomial/shifted products, `Int` weighted AM-GM, 2D Cauchy-Schwarz, completed squares (`Int.le_total` + left-coefficient `omega` normalization) |
| `T2 / t2_order_ineq` | **`75`** | **`14`** | Strict (`<`) & non-strict (`<=`) `Int`/`Nat` product & scaling monotonicity |
| `T2 / t2_inductive_struct` | **`52`** | **`44`** | `List Int` maps, `BinTree` relabeling, & `foldl` accumulator induction (`generalizing acc`) |
| `T2 / t2_finsum_telescope` | **`40`** | **`22`** | Arithmetic/odd-square/sum-of-squares finite series, `Int` telescoping sums, & partial-sum monotonicity |
| `T3 / t3_inductive_list_tree_fsm` | **`73`** | **`6`** | Preserves R03 `T3` `24/30` strength (`BinTree.flip`, `List` weighted append, FSM mod fold `generalizing s`) |
| `T3 / t3_riccati_recurrence` | **`72`** | **`37`** | Discrete Riccati energy/norm recurrences & `<= 2048`-tok structured `K=2` repair traces |
| `T3 / t3_linear_matrix` | **`65`** | **`42`** | Exact 2x2 scaled Cayley-Hamilton, shear-conjugacy det/trace invariance, det multiplicativity, upper-tri subspace |
| `T3 / t3_exact_algebraic` | **`35`** | **`32`** | `GaussZ` norm multiplicativity, conjugate products, & exact difference-of-cubes identities |
| `T3 / t3_lattice_invariants` | **`24`** | **`7`** | Unimodular `SL2(Z)` double-shear det=1, hexagonal `A2` 6-fold rotation + positivity, checkerboard `D4` closure |
| `T3 / t3_orthogonal_hadamard` | **`23`** | **`20`** | Scaled orthogonal `O2` norm scaling, Walsh-Hadamard `H4` involution & Parseval inner-product conservation |
| **Total New Stage-4 Synthesized** | **`772` (`480 T2 + 292 T3`)** | **`428` (`284 T2 + 144 T3`)** | **`K=2` Error Classes:** `unsolved_goals=161`, `unknown_identifier=131`, `syntax_or_other=89`, `type_mismatch=25`, `rewrite_failed=22` |

---

## 3. Nebius Token Factory Spend Accounting (`$2.8323 <= $4.00` Hard Cap)

API key loaded strictly in-memory via `utf-8-sig` from `$HOME/Documents/aletheia/setup/chabi/nebius.txt` (`0` key bytes printed, logged, or persisted). Full per-call token/USD ledger recorded at `$HOME/Projects/expedition/scratch/wc_spec_stage4_corpus/nebius_spend_ledger.jsonl`.

| Model / Stage | Calls (`OK / Total`) | Prompt Tokens | Completion Tokens | Spend (`USD`) |
|---|---:|---:|---:|---:|
| `deepseek-ai/DeepSeek-V4.1-Flash-1017-fast` (`$0.20 / $0.80` per 1M) | `3,383 / 3,450` | `5,379,745` | `905,829` | `$1.8006` |
| `zai-org/GLM-5.4` (`$0.60 / $2.20` per 1M) | `692 / 692` | `603,925` | `295,153` | `$1.0117` |
| Pre-run 5-model API probe conservative allowance | — | — | — | `$0.0200` |
| **Total Nebius Token Factory Spend** | **`4,075 / 4,142`** | **`5,983,670`** | **`1,200,982`** | **`$2.8323 <= $4.00`** |

---

## 4. Independent Deterministic Verification (`3x -I -B` Bit-Identical & `100%` Live Lean `4.36.0`)

Executed independent verifier `$HOME/Projects/expedition/scratch/wc_spec_stage4_corpus/scripts/verify_stage4_corpus.py`:

- **`3x -I` Bit-Identical Static Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):** **PASS** — all 3 runs bit-identical (`sha256:2579b985834319603205e6e6bd3ff8efada33f371e7f552eb4442eaa2bf9b973`), `9/9` gates `true`.
- **Full Independent Live Lean `4.36.0` Audit (`python3 -I -B verify_stage4_corpus.py --live-lean --lean-workers 4`):** **PASS (`10/10` gates `true`, `overall_pass = true`)** (`sha256:bdc634f91ed4d8803631fda10abccdffbd3cfeb7c9d14981f0ae48124a8f3ae9`):
  - **`2,205 / 2,205` (`100.0%`) live re-compiled `RC=0`** (`base_standalone_clean_sft = 1,005`, `t2_gold = 480`, `t3_gold = 292`, `k2_repair = 428`, **`0` failures**).
  - **`428 / 428` (`100.0%`) `K=2` Turn-1 failed attempts independently confirmed FAIL** on live Lean `4.36.0` (`0` false passes).
  - **Strict Pure-`Init` `#print axioms`:** `observed_axioms = {"propext": 1947, "Quot.sound": 1598}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `forbidden_axioms_total = 0`).
  - **Anti-Cheat & `P385` Zero-Escape:** `14/14` `R5` adversarial attacks caught, `3/3` direct kernel tripwires caught, `r5_zero_escape_suite_passed = true`, `p385_fail_count = 0`, `mathlib_mentions = 0`, `broken_fragment_count = 0`.
- **Zero-Leak Proof vs `120` Unseen Eval (`fp=5cf85359603e9b0c...`):** Across **all `6/6` JSONL shards** (`base_standalone_clean_sft`, `t2_gold_verified_sft`, `t3_gold_verified_sft`, `k2_repair_traces_sft`, `stage4_train_tasks`, `stage4_combined_sft`):
  - **`0`** exact string matches
  - **`0`** alpha-normalized AST matches
  - **`0`** 13-gram token overlaps on `theorem_signature`, on full `prelude + signature + proof`, on full `vs eval_prelude + eval_signature`, AND on formatted chat `messages`!

---

## 5. Modal Persistent Volume Upload (`wc-spec-scale-cache:/corpus_stage4/`) & SHA-256 Digests

Verified live via `modal volume ls --json wc-spec-scale-cache /corpus_stage4` (`$0.00` Modal GPU spend; exact remote byte match on `7/7` files):

| File on `wc-spec-scale-cache:/corpus_stage4/` | Rows | Bytes (Local == Modal) | `SHA-256` |
|---|---:|---:|---|
| `base_standalone_clean_sft.jsonl` | `1,005` | `6,722,262` | `4124cce8579ad6b7ba2ecdd0487526df05bb75f70fa72a1134685977a012e55b` |
| `t2_gold_verified_sft.jsonl` | `480` | `2,797,786` | `bf22ec2242d8070038bfefc1adf0ea16f2281cc51c2c702d033698d4cebf759c` |
| `t3_gold_verified_sft.jsonl` | `292` | `1,684,583` | `3ac46733c2c489ba8ce7c43db73cc19e9756ffb0d3283f0daafff03c59752487` |
| `k2_repair_traces_sft.jsonl` | `428` | `3,485,909` | `b2981ff2406657bcf6e3c91823ec4140497c0ecf40602a987c3f45339fa30a68` |
| `stage4_train_tasks.jsonl` | `1,112` | `1,118,574` | `8228e4f099cea0a544d9ce1ef43d8d80a786a62d5f01d16a9749174d0b412229` |
| `stage4_combined_sft.jsonl` | `2,205` | `14,690,540` | `eef42fc895fe0bb452cee6ed8c2bdf490809d77f4b30d4346d4b5b7ea4151565` |
| `manifest.json` | `1` | `15,884` | `ae1f8a6cb7fcf444da450c62b82a7566d4ea7903d3b5151f4c5a604d7a54bcf4` |
