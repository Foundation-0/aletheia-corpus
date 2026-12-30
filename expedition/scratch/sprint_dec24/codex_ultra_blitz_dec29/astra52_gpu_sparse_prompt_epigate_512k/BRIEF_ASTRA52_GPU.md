# Research Brief: Two-Stage Sparse Compositional Epistemic Graph Cascade through 512K Tokens (`ASTRA-52-GPU`)

## 0. Scientific Motivation (SOP-25 Expectation-Mismatch Inversion of `ASTRA-48-GPU`)
`ASTRA-48-GPU` (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra48_gpu_biaffine_multilayer_epigate_512k/`) proved that a frozen `Qwen2.5-1.5B-Instruct` bounded-memory graph architecture runs bit-identically flat at **3,361.13 MiB** peak PyTorch allocation (`4,304 tok/s`, `+0.74%` VRAM overhead) through **512K (524,288) tokens** — **10.28x beyond** the model's exact Full-KV OOM cliff (**50,987 tokens** on this 8 GiB RTX 3080 Laptop GPU).

However, `ASTRA-48-GPU` exposed two sharp, diagnostic accuracy bottlenecks:
1. **The Linear-Probe XOR / Compositional Polarity Wall (`G1a`):** Every linear probe (`ML-EPIGATE`) across all 4 frozen backbones scored **`0/72`** on double-negative contrasts (`"It is false that X lacks the role Y"`), **`0/72`** (`1/82` live) on `"formerly"` retractions on `Qwen2.5-1.5B-Instruct`, and **`53/72`** false assertions on `"fantasy"` counterfactuals. **Hypothesis:** A linear classifier on bare-clause hidden states sums lexical polarity features additively, so two negative cues sum to `-2` (strong `NON_ASSERT`) instead of flipping sign (`XOR`), and unseen temporal/modal adverbs like `"formerly"`/`"fantasy"` are misread without invoking the frozen transformer's own compositional self-attention + `lm_head` semantics.
2. **The Operand Extraction Ceiling (`G1b`):** Final-subtoken-only `BIAFFINE-PTR` capped clean directed-triple extraction at **`88.80%` (`4,092/4,608`)**, causing `14/16` of the flagship `512K` clean retrieval misses (`56/72 = 77.78%`).

**Architectural Breakthrough Hypothesis (Two-Stage Sparse Cascade):**
In a `512K` document stream (`~4,000+` prose + task clauses), `>98%` of clauses are background prose (`0/6,004` prose false proposals in `ASTRA-48`). Therefore, we can separate:
- **Stage 1 (Every clause — O(1) VRAM, fast batched encoding):** Frozen `Qwen2.5-1.5B-Instruct` clause encoder + upgraded multi-subtoken **Span-Attention Biaffine Proposal Head (`SPAN-PTR`)** that filters out background prose (`0/6,004`) and emits candidate `(src, rel, dst)` triples ONLY on relation-bearing clauses (`<2%` of a `512K` stream!).
- **Stage 2 (Sparse — ONLY on Stage-1 candidate clauses, reusing the EXACT SAME ALREADY-LOADED FROZEN `Qwen2.5-1.5B-Instruct` weights with ZERO extra model parameters!):**
  1. **`PROMPT-EPIGATE` (Zero-Shot / 3-Param Calibrated Compositional `lm_head` Gate):** Wrap ONLY the candidate clause in a short, strictly **domain-general** epistemic classification prompt asking whether the statement asserts a *current* fact (`A`), states that a previous fact has *ended / ceased* (`R`), or is *negated / hypothetical / fictional / merely attributed* (`N`), and score the frozen `lm_head` next-token log-probabilities for the 3 option letters (plus optional 2-way log-prob margins for current-truth vs past-cessation, calibrated strictly on the `ASTRA-48` validation split with `<= 6` scalar parameters!).
  2. **`PROMPT-DIR-CHECK` (Sparse Direction & Triple Disambiguator):** On Stage-1 candidate writes (or when Stage-1 margin is below a validation-selected threshold), optionally query the same frozen `Qwen2.5-1.5B-Instruct` `lm_head` with a generic 2-choice direction check (`(src -> rel -> dst)` vs `(dst -> rel -> src)`) to eliminate passive-voice / reversed-operand errors without touching any held-out template string!

Because Stage 2 runs ONLY on `<2%` of clauses (e.g., `~30–80` short clauses per `512K` prompt), it reuses the already-resident frozen `Qwen2.5-1.5B-Instruct` weights with **O(1) flat VRAM (`<= 3,500 MiB`)** and **`<5%` amortized `512K` latency/energy overhead**, while unlocking the full 28-layer transformer's compositional reasoning (double negation XOR, unseen temporal cessation `"formerly"`, unseen modal counterfactuals `"fantasy"`).

## 1. Strict Quarantine & Anti-Leakage Mandate (`G0`)
- Reuse the **EXACT** `ASTRA-48-GPU` 3-way disjoint splits (names, prose, task frames, width1/width3 masked skeletons, `45` train / `13` val / `37` held-out OOD marked cues — `0` pairwise overlaps!) and chronological local seal chain (`PREREGISTRATION.json` -> `LOCK.json` -> `TEST_OPEN.json`, `registered_ns < locked_ns < opened_ns`).
- **CRITICAL NEW ANTI-LEAKAGE AUDIT (`PROMPT_AUDIT.csv`):**
  - Your Stage-2 generic prompt template(s) MUST be **preregistered BEFORE opening held-out test banks** and audited programmatically to contain **ZERO** of the `37` held-out OOD marked cue words (explicitly ZERO occurrence of `"formerly"`, `"fantasy"`, `"lacks"`, `"false"`, `"double"`, `"ended"`, `"no longer"`, `"used to"`, etc. — inspect the exact `37` held-out cues from `ASTRA-48`'s `SPLITS.csv`/`CUES.csv` ONLY AFTER designing purely abstract prompt wording, OR enforce a hard automated check that `set(prompt_words) & set(held_out_marked_cues) == empty` AND zero held-out template frames appear in the prompt!).
  - Do NOT tune prompt wording on held-out OOD test splits! You may compare at most `<= 3` candidate abstract prompt phrasings strictly on the **validation split** before locking `LOCK.json`, then evaluate the single locked winner ONCE on the held-out test banks.
- **Controlled 4-Way Scientific Ablation on the EXACT Same Held-Out Banks (3 seeds `24017, 24043, 24089`):**
  1. `BASELINE-LINEAR` (`ASTRA-48` bare-clause `ML-EPIGATE` linear probe on `Qwen2.5-1.5B-Instruct` and `Qwen2.5-1.5B` base),
  2. `NONLINEAR-MLP` (2-layer GELU / bilinear-XOR probe on the EXACT same bare-clause hidden states — isolating whether pure nonlinearity breaks double-negation XOR without prompting!),
  3. `PROMPT-EPIGATE` (frozen `Qwen2.5-1.5B-Instruct` `lm_head` compositional gate, calibrated strictly on validation — ALSO test on `Qwen2.5-1.5B` base to measure how much instruction tuning helps zero-shot prompted epistemic reasoning vs bare linear probes!),
  4. `HYBRID-CASCADE` (validation-selected fusion of `PROMPT-EPIGATE` + `ML-EPIGATE`, if validation beats `PROMPT-EPIGATE` alone; locked BEFORE `TEST_OPEN.json`!).

## 2. Upgraded Stage-1 Operand Extractor (`SPAN-PTR`) + Stage-2 Direction Check
- Upgrade `BIAFFINE-PTR` from final-subtoken-only to **full-span representation** (concatenation of first-subtoken + mean-subtoken + last-subtoken across the upper tapped blocks) + richer relation-context pooling, trained ONLY on the `ASTRA-48` training split (`0` held-out frames/cues).
- Measure `SPAN-PTR` alone AND `SPAN-PTR + PROMPT-DIR-CHECK` (generic 2-way `lm_head` direction check on proposed edges) on:
  - Clean grid (`4,608` occurrences), OOD plain (`504`), Retraction (`288`), `"ended"` (`72`), Update (`144`), and Prose proposals (`0/18,012` across 3 seeds / `0/6,004` distinct clauses!).
- Verify **unmemoized end-to-end direct-byte replay** (`G2b` direct raw bytes without clause memoization, fixing the unmemoized agreement check from `ASTRA-48`!).

## 3. Preregistered Decision Gates (`G0`–`G5`) — Report Honest PASS/FAIL on Every Gate
- **`G0` Quarantine & Chronology:** 0 split overlaps, **0 overlap between Stage-2 prompt vocabulary and the 37 held-out OOD cues**, strict `PREREGISTRATION < LOCK < TEST_OPEN`, verified frozen `safetensors` SHA-256 digests (`HF_HUB_OFFLINE=1`).
- **`G1a` OOD Epistemic Gate (Locked Winner):**
  - `OOD AUC >= 0.985`, above all 4 surface controls,
  - `Conditional FPR <= 3.0%`,
  - **`Contrast recall >= 92.0%`** (explicitly report Double-Negative `A` count out of `72`!),
  - **`Retraction F1 >= 0.90`** (explicitly report `"formerly"`, `"ended"`, `"longer"`, `"used"` out of `72` each!),
  - `"fantasy"` false assertions explicitly reported out of `72`,
  - `Delete plain <= 1.0%`, `Delete update = 0`, `N -> R <= 1.0%`.
- **`G1b` Exact Directed Triples (Locked Winner):**
  - `Clean grid >= 95.0%`, `OOD plain >= 95.0%`, `Retraction >= 92.0%`, `Prose proposals = 0/6,004`.
- **`G2` End-to-End Retrieval & Live Edits through `512K` (NO memoization cheating; direct-byte replay verified!):**
  - **`512K` Clean >= `90.0%` (`>= 65/72`)**,
  - **`512K` Poisoned (3 same-key decoys) >= `90.0%` (`>= 65/72`)**,
  - **`512K` Varied Attacks >= `85.0%` (`>= 61/72`)**,
  - Strict multi-hop subset reported explicitly,
  - **Live Deletion >= `85.0%`**, **Live Overwrite >= `92.0%`**, **`0` collateral damage** across all lengths (`16K`–`512K`),
  - **100% unmemoized direct-byte slot/read/answer agreement** (exact check!).
- **`G3` Hardware `512K` `O(1)` VRAM, Throughput & NVML Energy (RTX 3080 8 GiB, BF16):**
  - Confirm `O(1)` flat peak PyTorch allocation (`<= 3,550 MiB`) from `16K` through **`512K` (`524,288` tokens)** for the full Two-Stage Sparse Cascade (`CASCADE-512K`), compared directly against `LOCAL` and `ASTRA-48`'s `50,987`-token Full-KV OOM cliff!
  - Measure real NVML board power (`W`, `tok/s`, `tok/J`, `J/prompt`) with explicit NVML board-power disclaimer, and verify Stage-2 sparse overhead at `512K` (`< 5%` time/energy overhead vs `LOCAL` on realistic sparse fact streams!).
- **`G4` Causal Cuts & Python/CUDA Parity:** Exact counterfactual prefix cuts (`0` diffs) and exact Python/CUDA ledger parity (`0` diffs).
- **`G5` Verification, Mutation & R4 Parity:**
  - Pure-stdlib zero-GPU verifier (`verify_study52.py`), adversarial mutation suite (`mutate_study52.py`, `>= 250` mutations, `100%` kill rate, `0` survivors, `0` crashes), `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, `0` stderr, byte-identical stdout) recorded in `R4_PARITY.json` + `SHA256SUMS`.
  - **GPU Hygiene:** Use `$HOME/.venvs/aletheia-gpu/bin/python3` (`HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`), init `cuda:0` cleanly, release all tensors & empty cache before teardown so `nvidia-smi` returns `< 50 MiB` (`<= 5 MiB` idle), and delete any temporary `.pt`/`.npy` checkpoints not needed for verification (`WEIGHTS=0` in final shipped bundle; keep report + CSVs + SVG clean!).

## 4. Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra52_gpu_sparse_prompt_epigate_512k/ASTRA52_GPU_REPORT.md` with:
- Complete `G0`–`G5` Decision Table (honest `PASS`/`FAIL` on every gate!),
- 4-way controlled ablation table (`BASELINE-LINEAR` vs `NONLINEAR-MLP` vs `PROMPT-EPIGATE` [base & instruct] vs `HYBRID-CASCADE`),
- Exact failure-anatomy table (`Double negative`, `Fantasy`, `Ended`, `Formerly`, `Longer`, `Used`, `R F1`, `Exact octets`),
- Exact `SPAN-PTR` vs `SPAN-PTR + PROMPT-DIR-CHECK` operand extraction table,
- Exact `16K`–`512K` retrieval, varied attacks, live deletion/overwrite, collateral damage, and unmemoized direct-byte replay verification,
- Exact `G3` `O(1)` VRAM, `tok/s`, `W`, `tok/J`, and Stage-2 sparse overhead table + clean summary SVG plot (`SPARSE_PROMPT_EPIGATE_512K.svg`).
