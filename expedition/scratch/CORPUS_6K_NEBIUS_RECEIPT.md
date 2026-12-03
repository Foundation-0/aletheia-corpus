# Receipt: `CORPUS_6K_NEBIUS` — Stage-3 Zero-Leak `8,459`-Theorem Pure-`Init` Lean `4.36.0` Corpus + Nebius Frontier Teacher & `K=2` REPL-Repair Traces (`SOP-17`)

- **Timestamp (UTC):** `2026-12-03 11:02Z`
- **Agent / Execution Policy:** `corpus-6k-nebius` (CPU-only locally, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` local GPU usage, **`$0.00` Modal GPU spend**, `0` edits to `$HOME/Projects/wc-spec` verified clean via `git status --short`, `0` secrets printed/logged/committed)
- **Live Lean Kernel:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Held-Out Eval Anchor (Read-Only):** `120` unseen Pure-`Init` theorems (`seeds=[42, 1337, 2026]`, `T1–T4` x `30`, `fp=5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`)
- **Persistent Modal Volume Target:** `wc-spec-scale-cache` -> **`/corpus_stage3/`** (`$0.00` GPU upload via `modal volume put`, verified via `modal volume ls`; mountable at `/wc_cache/corpus_stage3/` or `/wc_scale/corpus_stage3/` for `google/gemma-4-31B-it` Stage-3 Big Run 2)
- **Local Staged Pack:** `$HOME/Projects/expedition/scratch/corpus_6k_stage3/stage3_pack/` (`9` LF-only ASCII-safe artifacts, `0` host paths)

---

## 1. Headline Verified Stage-3 Corpus Counts

| Artifact / Split | Verified Count | Tier Breakdown (`T1 / T2 / T3 / T4`) | Live Lean `4.36.0` & Zero-Leak Status |
|---|---:|---|---|
| **Base Pure-`Init` Corpus (`base_corpus_6k.jsonl`)** | **`8,459`** | `655 / 2,779 / 2,257 / 2,768` | `1.98x` Day-1 (`4,266`); `0` Mathlib / `0` sorry / `0` AST & `0` 13-gram vs `120` eval |
| **Base SFT Chat (`base_sft_chat.jsonl`)** | **`7,756`** | `631 / 2,652 / 1,967 / 2,506` | Clean `build_chat_messages` format (`703` equation-split records cleanly skipped) |
| **Standalone Base RLVR Pool (`base_standalone_verified_tasks.jsonl`)** | **`268`** | `34 / 137 / 69 / 28` | `268/410` (`65.4%`) **live-verified** standalone (`R1–R5`, `0` forbidden axioms) |
| **Fresh Train-Only `T2–T4` Tasks (`train_only_t2_t4_tasks.jsonl`)** | **`300`** | `0 / 100 / 100 / 100` | `seeds [101..120]`, `15` brand-new families, `300/300` **live soundness verified**, `0` overlap |
| **Nebius Gold `T2–T4` Teacher SFT (`teacher_t2_t4_sft.jsonl`)** | **`504`** | `0 / 196 / 214 / 94` | **`504/504` (`100.0%`) live re-verified** (`R=1.0`, `0` forb. ax.; `313` DeepSeek + `191` GLM-5.4) |
| **Nebius `K=2` REPL Repair SFT (`teacher_k2_repair_sft.jsonl`)** | **`200`** | `0 / 83 / 64 / 53` | **`200/200` (`100.0%`) live re-verified** (`R=1.0`, `0` forb. ax.; `103` DeepSeek + `97` GLM-5.4) |
| **Server-Free `OfflineGRPO` Pack (`teacher_offline_grpo_pack.jsonl`)** | **`298` groups (`827` rollouts)** | Mixed-verified `T2–T4` | `server_free=True`, `ADAPTERS_OFF`, `298/298` mixed-verified, `verified_dominance_ok=True` |
| **Combined Stage-3 SFT (`stage3_combined_sft.jsonl`)** | **`8,460`** | **`631 / 2,931 / 2,245 / 2,653`** | Ready-to-train merge (`7,756` base + `504` teacher + `200` `K=2` repair) |

---

## 2. Public `Foundation-0/ground0` & Sibling Repository Breakdown (`8,459` Unique Pure-`Init` Theorems)

All repositories were verified **`isPrivate == false`** via `gh api` prior to harvesting; `0` third-party `license:null` repos (`kolinhuang0427/open-math-results`) and `0` private repos (`[REDACTED_EXCLUDED:peer_doc]`, `aletheia-corpus`) were touched. Remote `Foundation-0/ground0` `PROVENANCE_MANIFEST.json` (`2026-12-03T00:42:26Z`, `92` entries, `6,043` indexed decls across `continuum`, `math0`, `formal-claims-audit`) guided full PR/wave harvesting (`518` unique Pure-`Init` `.lean` files across `74` packages; `800` Mathlib-dependent package files excluded; `1,711` cross-wave AST duplicates dropped; `14` impure decls rejected; `0` eval collisions quarantined). `Foundation-0/fractals` was audited across all branches and confirmed to contain `0` `.lean` files.

| Public Repository (`isPrivate == false`) | License / Provenance | Unique Pure-`Init` Theorems |
|---|---|---:|
| `Foundation-0/continuum` (`main` + PRs `#33–#40` + local waves) | MIT / Apache-2.0 (per-package, `ground0` indexed) | `3,959` |
| `Foundation-0/math0` (`main` + Pure-`Init` PRs `#42,#43,#48,#60–#66,#76`) | `Apache-2.0` | `2,356` |
| `Foundation-0/aletheia` (`s168` / `s160` Pure-`Init` certs) | `Apache-2.0` | `913` |
| `Moissanite-Labs/holosphere` (`ground0` indexed, Day-1 allowlist) | `Apache-2.0` | `230` |
| `Moissanite-Labs/siliquant` (`ground0` indexed) | `Apache-2.0` | `228` |
| `Moissanite-Labs/weft-loom` (`ground0` indexed) | `Apache-2.0` | `215` |
| `Foundation-0/formal-claims-audit` (`boltzmann-lumpability-metashield`) | `Apache-2.0` | `211` |
| `Moissanite-Labs/holoemit` (Day-1 allowlist, `ground0` indexed) | `Apache-2.0` | `65` |
| `Foundation-0/bayt-al-hikma` (`main` + PR `#23` + Lean studies) | `Apache-2.0` | `63` |
| `Foundation-0/quotient-lp-bounds` (`ground0` indexed) | Public `Foundation-0` | `62` |
| `Foundation-0/project-asma` (`ground0` indexed) | Public `Foundation-0` (`LICENSE`) | `49` |
| `Foundation-0/gravity` (`ground0` indexed) | Public `Foundation-0` | `30` |
| `Foundation-0/point-charges` (`ground0` indexed) | `Apache-2.0` | `29` |
| `Foundation-0/cave-expedition` (`ground0` indexed) | `Apache-2.0` | `27` |
| `Foundation-0/f0` (`ground0` indexed) | Public `Foundation-0` | `9` |
| `Foundation-0/virtual-human` (`ground0` indexed) | Public `Foundation-0` | `7` |
| `Foundation-0/incentre-lattices` (`main` + Maraldi study) | Public `Foundation-0` (`LICENSE`) | `4` |
| `Moissanite-Labs/silikernels` (`ground0` indexed) | `Apache-2.0` | `2` |
| `Foundation-0/fractals` (all branches audited) | `Apache-2.0` | `0` |
| **Total Deduplicated Pure-`Init` Base Corpus** (`fp=7b62985176368688...`) | **`18` contributing public repos** | **`8,459`** |

*(Note: `Moissanite-Labs/transverse-interp` `polymer-lean`/`gl-gauge-theory` theorems deduplicated cleanly under `Foundation-0/continuum` PR `#36/#38`.)*

---

## 3. Nebius TF Frontier Teacher (`DeepSeek-V4.1-Flash` & `GLM-5.4`) + `K=2` Live Compiler-Repair Breakdown

- **Task Pool (`534` hard `T2–T4` Pure-`Init` tasks):** `300` clean-room train-only `T2–T4` tasks (`seeds [101..120]`, `15` new families: `FracQ` convex/monotone, `2D` Cauchy-Schwarz & sum-of-squares, bilinear lower bounds, `List.filter`/`reverse`/tail-rec induction, `TreeN` mirror-transform, modular automata, `Mat2Z` double-shear det, scaled trace commutativity, unnormalized `orth2` norm scaling, lower-triangular subspace iteration, `2x2` adjugate identity) + `234` live-verified standalone `Foundation-0` `T2–T4` tasks (`137 T2, 69 T3, 28 T4`).
- **Unique Tasks Solved Live on Lean `4.36.0`:** **`387 / 534` (`72.47%`)** -> **`T2 = 159/237`**, **`T3 = 162/169`**, **`T4 = 66/128`**.
- **Anti-Truncation Discovery:** Probing Nebius TF before bulk generation showed `chat_template_kwargs: {"enable_thinking": false, "thinking": false}` unlocks fast, zero-truncation direct generation on both `DeepSeek-V4.1-Flash` and `GLM-5.4`, allowing Stage `E` to reserve deep thinking (`max_tokens=3840`) strictly for the hardest remaining `T2–T4` failures (where `GLM-5.4` thinking rescued **`23/32` = `71.9%`** of non-truncated calls, including **`17` hard `T2`** theorems!).

| Stage | Model | Turn | Jobs | OK | Live Lean PASS | Pass Rate | `T2 / T3 / T4` Pass | In / Out Tokens | Cost (`USD`) |
|---|---|---:|---:|---:|---:|---:|---|---:|---:|
| `A_deepseek_t1_direct` | `DeepSeek-V4.1-Flash` (direct) | `1` | `534` | `534` | `202` | `37.8%` | `77 / 97 / 28` | `466,219 / 66,329` | `$0.1463` |
| `B_deepseek_t2_repair` | `DeepSeek-V4.1-Flash` (repair) | `2` | `332` | `332` | `87` | `26.2%` | `35 / 25 / 27` | `380,220 / 84,144` | `$0.1434` |
| `C1_glm54_t1_direct` | `GLM-5.4` (direct) | `1` | `534` | `533` | `140` | `26.2%` | `53 / 67 / 20` | `452,298 / 161,910` | `$0.6276` |
| `C2_glm54_t2_repair` | `GLM-5.4` (repair) | `2` | `393` | `393` | `65` | `16.5%` | `20 / 25 / 20` | `468,450 / 120,534` | `$0.5462` |
| `D1_glm54_repair_ds` | `GLM-5.4` (cross-repair) | `2` | `204` | `204` | `10` | `4.9%` | `3 / 6 / 1` | `239,673 / 97,423` | `$0.3581` |
| `D2_deepseek_t1_temp06` | `DeepSeek-V4.1-Flash` (`T=0.6`) | `1` | `194` | `194` | `8` | `4.1%` | `5 / 1 / 2` | `154,803 / 34,724` | `$0.0587` |
| `D3_deepseek_t2_temp05` | `DeepSeek-V4.1-Flash` (repair) | `2` | `186` | `186` | `16` | `8.6%` | `8 / 5 / 3` | `214,321 / 54,614` | `$0.0866` |
| `E_glm54_think_repair` | `GLM-5.4` (thinking `3840`) | `2` | `170` | `32` | `23` | `13.5%` (`71.9%` non-trunc) | `17 / 3 / 3` | `253,810 / 577,820` | `$1.4235` |
| **Pre-run API probes** | `DeepSeek` + `GLM-5.4` (incl. retried pre-fix run) | — | — | — | — | — | — | conservative allowance | `$0.1400` |
| **Total Nebius TF Spend** | **Cap: `<= $4.00` (Guard `$3.75`)** | — | **`2,547`** | **`2,408`** | **`551` raw (`504` dedup SFT / `200` `K=2`)** | — | — | **`2,629,794 / 1,197,498`** | **`$3.5304`** |

- **Per-Model Pipeline Totals:** `DeepSeek-V4.1-Flash-1017-fast`: `1,246/1,246` ok, `$0.4350`; `GLM-5.4`: `1,300/1,301` ok, `$2.9555`; plus `$0.1400` conservative probe allowance = **`$3.5304 <= $4.00`**.

---

## 4. Independent Zero-Leak, `R1–R5` Anti-Cheat & Live Lean `4.36.0` Verification Proof

- **`R5` Adversarial Oracle Self-Check:** **`14/14` R5 attacks caught (`0.0%` false-pass) + `3/3` direct kernel `#print axioms` tripwires (`sorryAx`, `Classical.choice`, `native_decide`) caught**.
- **Independent Live Lean `4.36.0` Re-Verification (`package_stage3_corpus.py`):** **`704 / 704` (`100.0%`)** of all packaged Gold teacher SFT (`504`) and `K=2` REPL repair (`200`) proofs re-verified live on cold Lean `4.36.0` processes with **`0` failures** and **`0` forbidden axioms** (`observed_axioms = {'propext': 622, 'Quot.sound': 433}`, strictly inside Pure-`Init` allowlist `['propext', 'Quot.sound']`).
- **Zero-Contamination Proof vs `120` Held-Out Eval Theorems (`seeds=[42, 1337, 2026]`, `fp=5cf85359603e9b0c...`):**
  - `base_corpus_6k` (statements, `n=8,459`): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
  - `base_corpus_6k` (full context+stmt+proof, `n=8,459`): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
  - `train_only_t2_t4_tasks` (`n=300`): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
  - `teacher_t2_t4_sft` (`n=504`): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
  - `teacher_k2_repair_sft` (`n=200`): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
  - `teacher_offline_grpo_pack` (`n=827` rollouts across `298` groups): **`0` exact AST / `0` 13-gram** (`zero_leak_pass=True`)
- **Hygiene & Isolation:** `0` CRLF, `0` host paths, `0` secret strings across all `9` packaged artifacts; `$HOME/Projects/wc-spec` untouched (`git status --short` empty).

---

## 5. Persistent Modal Volume Upload (`wc-spec-scale-cache` `/corpus_stage3/`) & Artifact SHA-256 Digests

Verified live via `$HOME/.local/bin/modal volume ls wc-spec-scale-cache /corpus_stage3` (`$0.00` GPU spend):

| File on `wc-spec-scale-cache:/corpus_stage3/` | Records | Size (Bytes) | `SHA-256` |
|---|---:|---:|---|
| `base_corpus_6k.jsonl` | `8,459` | `25,128,657` | `a80542b01b1d5078119ff100b957c7b9c35b8b065884f479d7f995935a0d0a52` |
| `base_sft_chat.jsonl` | `7,756` | `25,677,145` | `8db40a2ab5760672d946701d19ca389929047ab04fc4d8b2ca26dc2e3f3669e8` |
| `base_standalone_verified_tasks.jsonl` | `268` | `907,177` | `da7080317f0bb85fea0881b6ecf832b6e3112216011e223a111f205af1db5d3d` |
| `train_only_t2_t4_tasks.jsonl` | `300` | `278,744` | `ba8b205ddf11f62092ae8cd022b09b3bc06dc1aef4866130644eefa2394fee6a` |
| `teacher_t2_t4_sft.jsonl` | `504` | `2,655,079` | `781ec1548b4c29821625e011c031a7f85d570c81526e77475bca7040b3a59f8c` |
| `teacher_k2_repair_sft.jsonl` | `200` | `987,301` | `74180969de2c0ed5fabf9b396418b001eb4d8d7002e660e8882c2988351ae664` |
| `teacher_offline_grpo_pack.jsonl` | `298` groups | `2,712,160` | `ddc90c220c0e0a5fe5737879e4e2f682a39ad4269226bbca0d2785861b1f77a6` |
| `stage3_combined_sft.jsonl` | `8,460` | `26,543,700` | `e1630c1a1f13fc8c8b8a7cf5b9792442d686f3ac10a174d4817329bc8043bbd7` |
| `manifest.json` | `1` | `13,654` | `938ba7a16eb4a838943f621e3971d76906ac6601ec36a52d7cb1616823d363f3` |

- **Audit Gate:** Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/CORPUS_6K_NEBIUS_RECEIPT.md" --safety-scan --include-host-hygiene` -> **PASS (`0` findings)**.
