# Task: Bounded-Memory 512K Compositional Epistemic Gate v2 — Curing Proposal Recall (`G1b`) and Calibration Collapse (`G1a`) on Frozen Qwen2.5-1.5B

## Scientific Objective (SOP-25 Expectation-Mismatch Inversion)
Your prior 512K study at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra52_gpu_sparse_prompt_epigate_512k/`

proved hard `O(1)` hardware scalability through **524,288 tokens** (`3,212.19 MiB` flat PyTorch peak, `10.28x` past the `50,987`-token Full-KV OOM wall, `5,612.1 tok/s`, `+4.19%` time / `+4.44%` energy vs LOCAL, `0` discrepancies across `511,904` unmemoized direct replay steps, `0` causality diffs across `1,985,280` bits) AND uncovered two razor-sharp SOP-25 root causes behind `G1a`, `G1b`, and `G2a`:
1. **`G1b` Proposal Recall Bottleneck (`89.67%` = `5,165/5,760` clean, `586` `No proposal`, only `9` reversed, `0/18,012` prose):** EVERY SINGLE ONE of the `18/72` clean `512K` retrieval misses broke at operand extraction before the gate could even run. `SPAN-PTR` (`96`-dim bottleneck from blocks 17 & 22) is severely over-conservative on triple-vs-NULL (`0/18,012` prose false proposals vs `10.17%` missed true facts).
2. **`G1a` Calibration Collapse & Linear Drowning:** On frozen `Qwen2.5-1.5B-Instruct`, `PROMPT-EPIGATE` ALREADY solved the double-negative XOR wall in ranking (`0.99769` two-frame AUROC, `72/72` double-negative assertions vs `4/72` single-negative errors, `+0.40688` OOD AUROC lift over base, plus `72/72` `ended`, `53/72` `formerly`, `71/72` `longer` retractions!). Yet validation calibration picked extreme threshold `a = -2.5` (inflating false assertions from `98/1,224` uncalibrated to `641/1,224`, including `72/72` `"fantasy"` — which caused `54/59` varied same-key attacks!) and hybrid calibration chose `w = 2` on linear logits, drowning out prompt polarity flips (`72/72 -> 0/72` double-negative, `53/72 -> 6/72` `formerly`).

Your mission is to engineer, preregister, execute, and verify the clean SOP-25 cure in working directory:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra54_gpu_calibrated_epigate_recall_512k/`

targeting ALL SIX gates (`G0`–`G5`) honestly and without any data leakage, cue peeking, or metric gaming!

---

## Strict Non-Negotiable Scientific & Anti-Leakage Rules (`G0`)
1. **ZERO OOD Cue Leakage:** Keep the EXACT `37` held-out OOD cues and `16K..512K` test ladder from `astra52_gpu_sparse_prompt_epigate_512k/` strictly untouched as evaluation-only evidence! NEVER inspect OOD error patterns to hand-craft regexes, dictionaries, or cue lists, and NEVER train, tune, or calibrate on any cue string, synonym, or prompt phrasing overlapping the `37` held-out OOD cues.
2. **Quarantined Balanced Validation Bank:** Construct a strictly in-distribution validation bank containing:
   - balanced compositional polarity pairs (plain assertion, single negation, double negation) using ONLY in-distribution framing vocabulary strictly disjoint from all `37` held-out OOD cues;
   - matched in-distribution fictional / hypothetical / unasserted non-assertions (strictly disjoint from all `37` held-out OOD cues) so calibration CANNOT drift to extreme permissive offsets (`a = -2.5`);
   - balanced in-distribution past/retracted vs current-assertion update pairs (strictly disjoint from held-out retraction cues `ended`/`formerly`/`longer`/`used`).
   Programmatically assert `0` vocabulary/stem/cue overlap between training+validation banks and the `37` held-out OOD cues in `verify_study54.py` (`G0`).
3. **Frozen Pretrained Models Only (`WEIGHTS=0`):** Use the local offline Hugging Face caches for `Qwen/Qwen2.5-1.5B-Instruct` and `Qwen/Qwen2.5-1.5B` (`HF_HUB_OFFLINE=1`, frozen base weights, verify opening & closing SHA-256 weight fingerprints on every GPU run). Delete any temporary probe/head checkpoints before exit (`WEIGHTS=0`).
4. **No Regex/Dictionary Cheating in Inference:** Zero cue dictionaries or template matchers in inference. All extraction and epistemic classification must operate solely from frozen model activations and/or sparse frozen-model prompting on proposed candidate triples.

---

## Experimental Program (Preregister BEFORE Running Held-Out Test!)

### Part 1 · Cure `G1b` Proposal Recall (`SPAN-PTR-v2`)
1. First run a fast diagnostic script on `astra52_gpu_sparse_prompt_epigate_512k` **in-distribution validation & clean grid anatomy** (`FRAMES.csv`, `core52.py`, intent/span features — strictly NOT held-out OOD cues) to pinpoint WHY `SPAN-PTR` suppressed `10.17%` of true facts to `NULL` (`No proposal`).
2. Design and train `SPAN-PTR-v2` strictly on in-distribution training data (no OOD cues) to separate **proposal recall** from **orientation & epistemic status**:
   - Richer multi-layer frozen span features (e.g., 4+ distributed blocks across mid-to-late layers, larger projection width, stronger entity-pair + relation attention, asymmetric FN-weighted or focal triple-vs-NULL loss, and calibrated proposal threshold tuned strictly on ID validation for high recall while keeping background prose proposal density `<= 0.5%`!).
   - Verify whether `SPAN-PTR-v2` lifts clean extraction from `89.67%` to **`>= 95%`** (stretch `>= 97%`), OOD plain to **`>= 95%`**, and retraction extraction to **`>= 92%`**, while keeping prose proposals **`<= 0.5%`** (ideally `< 0.1%`) so sparse Stage-2 prompt density stays tiny at `512K`.

### Part 2 · Cure `G1a` Compositional Calibration & Decoupled Routing (4-Way Controlled Same-Input Ablation)
Evaluate all 4 arms identically on BOTH frozen `Qwen2.5-1.5B-Instruct` and frozen `Qwen2.5-1.5B` (same clause inputs, same `SPAN-PTR-v2` proposals, calibrated strictly on the quarantined balanced ID validation bank BEFORE touching held-out test!):
1. **`ASTRA52-CTRL`:** Reproduced `ASTRA-52` linear/hybrid baseline on the new proposals.
2. **`PROMPT-3WAY-CAL`:** Sparse frozen-LM structured 3-way verifier (`ASSERTED_CURRENT` / `RETRACTED_PAST` / `UNASSERTED_NONFACTUAL`) with regularized temperature + bounded offset calibration on the quarantined balanced ID validation bank (zero linear drowning!).
3. **`PROMPT-ORTHO-2AXIS`:** Decomposed orthogonal sparse prompt scoring:
   - Axis 1 (`FACTUAL vs NONFACTUAL` — separates double-negative & plain assertions from fictional/hypothetical/rumor/single-negative non-assertions),
   - Axis 2 (`CURRENT vs RETRACTED` — separates live updates from ended/formerly/longer/used retractions),
   jointly calibrated on the quarantined balanced ID validation bank (zero linear drowning!).
4. **`MLP-VETO-PROMPT-DECOUPLED`:** Decoupled two-stage gate where `NONLINEAR-MLP` provides high-precision auxiliary scoring/veto ONLY when non-contradictory with prompt compositional polarity (NO additive `w=2` linear drowning!), calibrated strictly on the quarantined balanced ID validation bank.

Lock the SINGLE winner strictly by preregistered quarantined-validation composite objective BEFORE scoring the held-out `37`-cue OOD bank and running the `16K -> 512K` retrieval/edit/attack ladder!

### Part 3 · Full `16K -> 512K` Ladder, Live Edits, Direct Byte Replay & Paired NVML Serving (`G2`–`G4`)
Run the locked winner through the exact `16K, 64K, 128K, 256K, 512K` ladder:
- **G2a Retrieval & Live Edits:** Clean, Poisoned, Varied attacks (`72` trials per length, target `>= 65/72` clean & poisoned at `512K`), live deletion (target `>= 85%`), live overwrite (target `>= 92%`), **`0` off-target collateral**.
- **G2b Unmemoized Direct Byte Replay:** Exact `0` discrepancies across all `35` branches (`511,904+` action steps) re-tokenized directly from raw bytes with fixed padded buckets.
- **G3 Paired GPU Hardware & NVML Power Benchmark (`LOCAL` vs `WINNER-512K`):**
  - Alternating order, warm-up + **2 paired repeats** at `512K` (plus full `16K..512K` ladder and `64`-fact high-density check), reporting `Peak MiB` (target `<= 3,500 MiB` flat `O(1)`), `Seconds`, `tok/s` (target `>= 5,000 tok/s`), `W`, `tok/J`, `J/prompt`, `Delta time %` (target `< +5%`), `Delta energy %` (target `< +5%`), and real NVML telemetry disclaimer (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
- **G4 Causality & Replay:** `240` byte-cut causality tests (`0` prefix bit diffs, `240/240` suffix diffs) + pure-Python dictionary ledger parity (`0` diffs across all grid, counterfactual, pressure, and direct replay actions).

---

## Strict Host, GPU & Verification Hygiene (`G5` — MUST BE 100% CLEAN!)
1. **GPU Execution Wrapper:** Wrap EVERY GPU script with:
   ```sh
   CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 \
   python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- \
     "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py> ...
   ```
   - Never overlap two GPU processes. Do NOT kill a running GPU worker mid-flight — size each GPU phase comfortably under its timeout (`<= 600s` per phase) so **ZERO interrupted workers** occur!
   - At the end of EVERY GPU worker: synchronize CUDA, delete model/tensors, `gc.collect()`, `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`, log closing model weight SHA-256 and `cleanup_ok: true`, and confirm post-exit `nvidia-smi` memory `< 50 MiB`.
2. **CPU Pure-Stdlib Verifier, Mutator & `3x R4` Parity:**
   - Write pure-stdlib (`0` torch/numpy/scipy imports, `0` bare `assert`s) `verify_study54.py` and `mutate_study54.py` (`>= 500` adversarial mutations across leakage, seals, calibration, frozen hashes, ledger actions, telemetry, tables — target `100%` kill rate, `0` survivors).
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on BOTH `verify_study54.py` and `mutate_study54.py`: all `6` runs must exit `0` with `0` stderr bytes and byte-identical stdout per script (`R4_PARITY.json`).
   - Generate `SHA256SUMS` covering all release files and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Confirm `WEIGHTS=0` (delete all temporary head checkpoints after digest-checking) and ZERO `/home/` host paths leaked in report/scripts.
3. **Final Report (`ASTRA54_GPU_REPORT.md`):**
   - Report every gate (`G0`, `G1a`, `G1b`, `G2a`, `G2b`, `G3`, `G4`, `G5`) with brutal Law-4 honesty (PASS or FAIL, exact counts, side-by-side vs `ASTRA-52` and `ASTRA-48`, full 4-way controlled ablation table on both Instruct and Base, full `16K..512K` retrieval/edit/attack/NVML tables, mutation & R4 receipts, and any remaining structural walls).
   - Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra54_gpu_calibrated_epigate_recall_512k/ASTRA54_GPU_REPORT.md`.
