# Frontier GPU ML/Architecture Strike (`ASTRA-47-GPU`): Grafting the `O(1)`-VRAM Deterministic Graph-Memory Co-Processor (`SPANCONF-32` + 3-Way `EPIGATE`) onto a Frozen Pretrained Transformer (`SmolLM2-360M`) Through `256K`

## Scientific Motivation (`SOP-25` Causal Inversion of `ASTRA-44-GPU`)
In `ASTRA-44-GPU` (`../astra44_gpu_epistemic_polarity_256k/ASTRA44_GPU_REPORT.md`), we proved a sharp, rigorously audited negative result on the frozen `2.24M` byte-level ComplexSpinor backbone:
- Clean `SPANCONF-32` (`640 B`/seq) held `95.31% / 95.40% / 95.57% / 93.92%` (`16K / 64K / 128K / 256K`),
- **BUT** a frozen linear/MLP epistemic probe over `2.24M` ComplexSpinor hidden states achieved only `OOD AUROC = 0.628–0.766` (matching raw clause length `0.7073`!), `OOD conditional FPR >= 63.02%` even at an oracle post-hoc threshold, committed `4,520/4,520` adversarial decoys, and collapsed from **`93.92%` -> `27.95%` at `256K`** under adversarial key-poisoning (and `0/288` on learned retractions).

**THE CORE CAUSAL HYPOTHESIS TO TEST (AND TRY HARD TO FALSIFY!):**
Was `ASTRA-44-GPU`'s epistemic failure a defect of the **`O(1)`-VRAM deterministic graph-memory co-processor architecture**, OR was it a **backbone semantic-capacity bottleneck** (`2.24M` byte-level LM never learned generalizable English modality/negation/attribution/retraction)?

Test directly whether grafting the **EXACT SAME tiny `O(1)`-VRAM deterministic graph-memory co-processor** (fixed `640 B`/seq `32`-slot graph ledger + `SPANCONF-32` priority + tiny frozen-hidden-state **3-way epistemic gate: `ASSERT` vs `NON_ASSERT` vs `RETRACT`**) onto a **100%-FROZEN real pretrained Transformer** (`HuggingFaceTB/SmolLM2-360M`, already cached locally at `$HOME/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M`, run strictly offline with `HF_HUB_OFFLINE=1`, BF16 `~720 MiB` VRAM!) using **ONLY an `O(1)` bounded clause/sliding window (ZERO `256K` KV cache!)**:
1. **Breaks `ASTRA-44-GPU`'s unseen OOD epistemic barrier** on strictly **syntax-disjoint, width-1 AND width-3 cue-masked-skeleton-disjoint** unseen negation, hypothetical, attribution, counterfactual, retraction, AND positive-contrast cues (fixing `ASTRA-44-GPU`'s `G0` structural caveat completely!),
2. **Defeats length-matched minimal pairs AND surface confounders** (`clause length`, `train-only unigram log-odds`, `bag-of-keywords`) by a massive margin (`OOD AUROC >= 0.92`, target `>= 0.95`; `OOD conditional FPR <= 10%` at `>= 95%` plain TPR AND `>= 90%` contrast TPR!),
3. **Unlocks genuine zero-shot / OOD LEARNED RETRACTION** (`RETRACT` deletes the matching `(X, R)` edge from the `32`-slot graph ledger on **strictly unseen retraction templates** without deleting genuine updates `"Y is now X's R"`!), AND
4. **Holds `>= 90%` multi-hop state-tracking retrieval through `16K / 64K / 128K / 256K` on BOTH clean AND adversarially key-poisoned streams in `O(1)` VRAM**, while comparing head-to-head against:
   - `SmolLM2-360M` **Full-KV Attention** (documenting exact context length where 8 GB RTX 3080 VRAM OOMs or degrades in latency/energy!),
   - `SmolLM2-360M` **Sliding-Window Only** (`O(1)` VRAM, no graph layer — collapses beyond window!),
   - `SmolLM2-360M + FIFO-32` Graph Co-Processor (collapses at `64K–256K` prose eviction & key poisoning!),
   - `SmolLM2-360M + SPANCONF-32` Graph Co-Processor (holds clean `256K`, collapses under key poisoning!),
   - **`SmolLM2-360M + EPIGATE-3WAY-SPAN-32`** (`O(1)` sliding-window + `640 B`/seq graph ledger + frozen-layer 3-way epistemic gate + `SPANCONF` priority!).

*(Bonus secondary backbone check if wall-clock allows cleanly within 40 min: run the exact same Gate G1 OOD epistemic & retraction probe on a second locally cached frozen pretrained backbone such as `LiquidAI/LFM3-1.7B` or `Qwen2.5-0.5B` if present offline — proving cross-architecture generality! Keep `SmolLM2-360M` as the primary full-stack `16K–256K` + CUDA-serving study!)*

## Mandatory Experimental & Scientific Gates (`G0`–`G6`)

0. **Gate G0 — Strict Preregistration & Zero-Overlap Syntax/Skeleton Separation (`0` Caveats!):**
   - Seal `PREREGISTRATION.json` (SHA-256) BEFORE fitting any probe; seal `LOCK.json` (layer choice, architecture, thresholds, hyperparameters selected strictly on validation) BEFORE opening OOD test (`TEST_OPEN.json`)!
   - Enforce **STRICT ZERO OVERLAP** between `{train, val}` and `{OOD test}` on ALL FIVE axes:
     1. Disjoint entity names (`X`, `Y`) and reserved WikiText prose pools (`0` shared normalized strings),
     2. Disjoint marked epistemic words (`0` shared cues),
     3. **Disjoint width-1 AND width-3 cue-masked syntactic skeletons (`0` shared masked skeletons — explicitly closing `ASTRA-44-GPU`'s `G0` caveat!)**,
     4. **Length-matched minimal-pair test bank** (same entity names, same relation, matched character/token length +/- 2 tokens across `PLAIN`, `CONTRAST`, `NEGATION`, `HYPOTHETICAL`, `ATTRIBUTION`, `COUNTERFACTUAL`, `RETRACT`, `UPDATE` — proving the probe CANNOT cheat via clause length!),
     5. Prove `SmolLM2-360M` weights are **100% frozen** before & after (SHA-256 hash of weight tensors in `FREEZE.csv`).

1. **Gate G1 — Layer-Wise Epistemic Tomography & Strict OOD Generalization (`3` Independent Seeds / Splits):**
   - Extract clause-level hidden states from ALL `32` layers of frozen `SmolLM2-360M` (`BF16` forward pass, `HF_HUB_OFFLINE=1`, chunked clause-local context `<= 256` tokens — strictly `O(1)` memory!).
   - Compare simple **linear probe** (`961` params/class) vs compact **1-hidden-layer MLP** on validation ONLY; select best layer + head + operating thresholds strictly on validation (recording full layer-wise depth curve `L = 0..31` in `LAYERS.csv` — showing WHERE epistemic polarity emerges in depth!).
   - Report **ID AND strict OOD** metrics (AUROC, AUPRC, TPR plain, TPR positive-contrast, conditional FPR on `NON_ASSERT`, `RETRACT` recall & false-delete rate on `UPDATE`/`PLAIN`, AND length-matched minimal-pair exact discrimination accuracy!), compared directly against:
     - Clause length baseline,
     - Train-only unigram log-odds baseline,
     - Train-only bag-of-keywords baseline,
     - Historical `ASTRA-44-GPU` frozen `2.24M` ComplexSpinor baseline (`OOD AUROC 0.63–0.76`, `OOD FPR 92.06%`).
   - Pass target for `G1`: **OOD `ASSERT` vs `NON_ASSERT` AUROC `>= 0.92`** AND **OOD conditional FPR `<= 10%`** at **`>= 95%` plain TPR AND `>= 90%` contrast TPR** AND **OOD `RETRACT` F1 `>= 0.85`** (or if any sub-category fails, report exact per-cue failure breakdown & minimal counterexamples honestly!).

2. **Gate G2 — End-to-End Hybrid Extraction + `O(1)`-VRAM Graph Co-Processor (`16K / 64K / 128K / 256K` Clean + Adversarially Key-Poisoned + Retraction Streams):**
   - Construct the **clean, transparent, strictly causal `O(1)`-VRAM graph co-processor** attached to frozen `SmolLM2-360M`:
     - Clause boundary trigger (`. ! ? \n`, zero lookahead, strict causal byte/token stream),
     - Frozen `SmolLM2-360M` bounded clause/window encoder (never retaining KV beyond a fixed window `W <= 256` tokens -> strictly **`O(1)` VRAM at `256K`!**),
     - Learned lightweight clause-to-triple extractor / pointer + `SPANCONF` margin scorer trained ONLY on train split (zero test name/frame leakage!) OR exact paired comparison of:
       - **(a) End-to-End Learned Extractor + 3-Way `EPIGATE-SPAN-32`** (both triple extraction AND epistemic authorization come strictly from frozen `SmolLM2-360M` hidden states, zero hardcoded test rules!), AND
       - **(b) Controlled Shared-Extractor Causal Ablation** (feeding the EXACT `ASTRA-44-GPU` `16K / 64K / 128K / 256K` clean & poisoned prompt streams so we directly compare frozen `2.24M` ComplexSpinor gate [`27.95%` poisoned at `256K`] vs frozen `360M` `SmolLM2-360M` gate on the **exact same `4,032` attacked prompts + `5,184` clean prompts**!!).
     - **DO BOTH (a) AND (b)!** `(b)` gives an exact apples-to-apples causal verdict on `ASTRA-44-GPU`'s exact benchmark, and `(a)` proves full end-to-end `SmolLM2-360M + O(1) Graph Layer` retrieval (multi-hop `16K -> 64K -> 128K -> 256K`, clean + poisoned + live retractions & updates) with ZERO oracle shortcuts!
   - Pass targets for `G2`:
     - Clean `16K / 64K / 128K / 256K`: **`>= 92%`** (parity with `SPANCONF-32`),
     - **Adversarially Key-Poisoned `16K / 64K / 128K / 256K`**: **`>= 85%` (target `>= 90%`)** on BOTH all tasks and strict multi-hop (vs `SPANCONF-32`'s `27.95%` collapse!),
     - **Unseen OOD Retraction & Update benchmark**: **`>= 85%`** accurate edge deletion on unseen retractions + **`>= 85%`** accurate overwrite on genuine updates (`0` spurious deletions of untouched facts!).

3. **Gate G3 — Real RTX 3080 VRAM, Throughput, & NVML Energy Scaling (`4K -> 16K -> 32K -> 64K -> 128K -> 256K`):**
   - Measure **actual RTX 3080 8 GB VRAM peak (`MiB`), wall-clock throughput (`tok/s`), latency (`ms/clause` or `us/tok`), and real board-wide NVML energy (`W`, `tok/J`, `J/prompt`, with explicit disclaimer)** comparing:
     1. `SmolLM2-360M Full-KV` (measure at `2K, 4K, 8K, 16K, 32K...` until exact OOM boundary on 8 GB VRAM — proving `O(L)` KV blowup!),
     2. `SmolLM2-360M Sliding-Window (W=256)` (`O(1)` VRAM, fails multi-hop retrieval!),
     3. **`SmolLM2-360M + EPIGATE-3WAY-SPAN-32` (`O(1)` VRAM sliding-window + `640 B`/seq graph ledger + 3-way frozen-layer epistemic gate!)** measured all the way to **`256K`** — proving **flat `O(1)` VRAM from `4K` to `256K`** AND quantifying exact graph-layer overhead (`< 5%` latency/VRAM overhead over sliding-window alone!).

4. **Gate G4 — Causality, Parity, & Determinism:**
   - Verify **strict prefix causality** (`>= 200` suffix-perturbation cuts: altering tokens after byte/token `t` produces `0` bit diffs in graph actions/writes/retractions up to `t`!),
   - Verify **exact discrete action parity (`0` diffs)** between GPU batched streaming execution and an independent pure-stdlib Python CPU graph-ledger + gate reference replay over saved hidden features!

5. **Gate G5 — Host Guard, Clean Teardown, Pure-Stdlib Verifier, `>= 150` Mutations, & `3x R4`:**
   - Wrap EVERY GPU worker serially via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 9 --require-gpu-idle`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`, `torch.cuda.memory_allocated() == 0`, fresh post-exit `nvidia-smi <= 5 MiB`.
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` ONLY for GPU/PyTorch workers; keep the verifier (`verify_astra47_gpu.py`) and negative mutation harness (`mutate_astra47_gpu.py`, **`>= 150` distinct semantic/CSV/split/leak/manifest attacks, `100%` kill rate, `0` survivors, `0` bare `assert`s**) **100% pure system Python stdlib (`python3 -I -B`)**!
   - Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on BOTH scripts: exit `0`, `0` stderr, byte-identical stdout, sealed in `R4.json` and `SHA256SUMS` (`sha256sum -c` OK).
   - Render a publication-grade SVG summary figure (`PRETRAINED_GRAPH_EPIGATE_256K.svg`: layer-wise OOD epistemic emergence curve + clean/poisoned `16K–256K` retrieval curves + `O(1)` VRAM vs Full-KV OOM scaling!).
   - Write the complete, brutally honest report to **`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md`**.
   - **HONESTY RULE:** If even frozen `SmolLM2-360M` fails on specific OOD categories (e.g., subtle attributions, double-negation contrasts, or unseen retractions), report exact per-category & per-cue failures and minimal counterexamples with total candor — never tune thresholds after opening OOD test!
