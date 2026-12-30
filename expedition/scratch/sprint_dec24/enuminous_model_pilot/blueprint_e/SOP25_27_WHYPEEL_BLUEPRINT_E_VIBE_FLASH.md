# SOP-25 / SOP-27 Why-Peel — LPI-420 Blueprint E Stage-2 (`DO_NOT_PROMOTE`)

**Date:** 29 December 2026 UTC · **Analyst:** Mistral Vibe (flash why-peel) · **Mode:** read-only, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`), zero GPU use, zero HF uploads.

**T0 artifacts inspected:** `ASTRA_LPI420_STAGE2_EVAL_REPORT.md`, `evidence_e.json` (all 7 generation arms × 450 completions), `freeze_e.json`, `decision_e.json`, `stage2_20261229T124316Z_{smi,nvml,run}.*`, `stage2_eval_run.log`, `partitions_e.json.gz` witness, pinned parquet sources, and the locked scorer source (`modeling_e.py:22-23, 262-272`, `gpu_e.py:244-267, 315-383`).

**Diagnostic script (R4 3/3):** `peel_blueprint_e_arc_gsm8k.py` (this directory) → `peel_blueprint_e_arc_gsm8k.json`. It replicates the locked `NUMBER`/`LABEL` regexes and `arc_fields` label mapping verbatim, reconstructs gold answers from the witness-pinned parquet rows, and re-scores every saved completion. **Validation:** the replication reproduces the report's ARC breakdown exactly for all 7 arms (e.g. det 28/6/116, teacher 118/23/9, joint_lora 0/0/150), so every count below is scorer-consistent.

---

## 1. The `+35` GSM8K vs `-90` ARC split — resolved from raw completions

### 1a. ARC: the 116 format-outside responses are format-parser friction, not semantic collapse

All 116 of Blueprint E's (`rsi_zoo_det_28l`) format-outside ARC responses have the **identical shape `"X. <choice text>"`** — a leading letter followed by the answer text, e.g.:

```
gold=A  RESP: "A. Sunlight is the source of energy for nearly all ecosystems."
gold=B  RESP: "B. breathing mask"
gold=C  RESP: "C. light-year."
```

The locked scorer (`LABEL.fullmatch`, `modeling_e.py:23`) accepts **only a bare letter** with optional trailing `.`/`)` and surrounding whitespace. Any text after the letter scores zero. Exact classification of the 116 (out of 150):

| Category (det, `rsi_zoo_det_28l`) | Count |
|---|---|
| Outside format, **leading letter = gold** (lenient-correct) | **103** |
| Outside format, contains gold letter **and** gold answer text | **101** |
| Outside format, leading letter wrong (only wrong letters stated) | 12 |
| Outside format, mixed/other (gold letter present, not leading) | 1 |
| Degenerate / no letter | 0 |
| Valid format, wrong answer | 6 |
| Valid format, correct (strict score) | 28 |

**Lenient re-score** (accept the leading letter of `"X. text"` responses, everything else unchanged):

| Arm | Strict (locked) | Lenient (leading letter) |
|---|---:|---:|
| `teacher_28l` (base) | 118 | **127** |
| `joint_lora` | 0 | **123** |
| `uniform_merge` | 18 | **132** |
| `global_3param` | 20 | **131** |
| `gain_shuffle_null` | 19 | **131** |
| `rsi_zoo_det_28l` (Blueprint E) | 28 | **131** |
| `rsi_zoo_full_28l_0` | 2 | **134** |

**Finding:** under a lenient parse, Blueprint E scores **131/150 (87.3%) vs base 127/150 (84.7%)** — Blueprint E's ARC answer *selection* did not collapse at all; it slightly beat base. The `-90` is almost entirely a **scorer artifact**: every fine-tuned arm (including the shuffled-gain **null** control and `joint_lora` at strict 0/150 = lenient 123/150) drifted from "bare letter" to "letter + echoed choice text". The base itself had 9 such responses (all 9 lenient-correct). There is no semantic collapse anywhere in the campaign's saved completions; the format break is **shared by all fine-tuned arms**, so it is caused by the common SFT, not by the RSI gain selection.

### 1b. GSM8K: the `+35` is answer-format alignment, not reasoning improvement

Decomposition of all 150 GSM8K completions per arm (locked `####` scorer vs a reasoning proxy = "gold number appears as the **final** number in the completion", validated by manual example inspection — base's misses end in `\boxed{3}` / `**600**` instead of `#### 3`; det's misses are genuine arithmetic errors like `4*125-2=503`, `24-14=10`):

| Arm | Strict correct | Reasoning-right, format-wrong | Reasoning-right total (proxy) | Format-conversion rate |
|---|---:|---:|---:|---:|
| `teacher_28l` (base) | 49 | 52 (+11 gold-not-final) | **101** | 49/101 = 48% |
| `joint_lora` | 66 | 12 | 78 | 85% |
| `uniform_merge` | 88 | 2 | 90 | 98% |
| `global_3param` | 81 | 5 | 86 | 94% |
| `gain_shuffle_null` | **90** | 2 | **92** | 98% |
| `rsi_zoo_det_28l` (Blueprint E) | 84 | 5 | **89** | **94%** |
| `rsi_zoo_full_28l_0` | 78 | 3 | 81 | 96% |

**Finding:** Blueprint E's reasoning-right proxy **fell** from 101 to 89 while its strict score rose 49 → 84. The `+35` is almost entirely **format alignment**: the LoRA SFT (whose math targets are GSM8K-native answers ending in `#### N`) taught compliance with the scorer's extraction format — base rambles in LaTeX (`\boxed{}`, mean 597 chars/completion) while det emits compact `<<...>>`/`####` style (mean 254 chars). Critically, the **shuffled-gain null control beats Blueprint E on both strict (90 vs 84) and reasoning-right (92 vs 89)** — the RSI search's selected math gains (0.5–0.75 on every block) added **nothing** over null gains on GSM8K greedy behavior. The gain belongs to the shared fine-tuning, not the search.

**All-5-controls comparison:** of the five controls, `uniform_merge`, `global_3param`, `joint_lora`, `gain_shuffle_null` have saved greedy completions (table above); **`uniform_search` was evaluated NLL-only — no greedy transcripts were saved for its 5 seeds**, so a greedy format comparison for it is impossible from T0 artifacts (its held-out NLL: GSM 0.445, ARC 0.501, between det and base). This is a coverage gap worth reporting.

---

## 2. Decode Throughput Gate 5 (`95.77%` vs `98%` floor) — a measurement-design artifact, not a model property

**What the gate actually measures** (`gpu_e.py:244-267`): fixed synthetic shapes — prefill 30 reps × 4×128 tokens (all token 42); decode 5 reps × 64 forced new tokens after a 32-token prompt (**320 tokens ≈ 4.5 s window**), one timed window per arm, no repeats, no interleaving. **The response-length distribution of real generations is irrelevant to this gate** — it never measures real responses.

**Why a "identical" merged model measured 4.23% slower:**

1. **Order confound (decisive).** The teacher is benchmarked **immediately after fresh model load** (`gpu_e.py:340`); the export is benchmarked **last**, after ~20 minutes of sustained evaluation load (`gpu_e.py:371`). Single window each.
2. **Thermal ramp.** `stage2_..._smi.csv` (2,608 samples): 55 °C at start → max 81 °C; first-third mean 75.0 °C, middle-third mean 76.7 °C at 93.6% mean utilization, last-third 74.1 °C. The RTX 3080 Laptop (80 W board limit) throttles clocks under sustained load; the export window ran hot, the teacher window ran cool.
3. **Identical compute.** Both arms are `Qwen2ForCausalLM`, 1,543,714,304 parameters, `trust_remote_code=False`, cold-reload logit diff 0.0. bf16 weight *values* cannot change per-token FLOPs; a genuine 4.23% decode gap from weights alone is implausible.
4. **Instrument discrepancy (self-flagged in the report).** Implied counter power during the decode windows: teacher 1.4911 J/tok × 73.44 tok/s ≈ 109.5 W, export 1.5310 × 70.33 ≈ 107.7 W — both above the 80 W board limit; the NVML counter averaged 106.85 W vs sampled mean 73.0 W (peak 80.88 W). The J/token half of the measurement is instrument-suspect; the wall-clock tok/s half is trustworthy but is a **single ~4.5 s sample per arm**.
5. **Consistent signature:** prefill (compute-bound, long window) passed at 98.84%; decode (latency-bound, tiny window, most clock-sensitive) failed at 95.77% — exactly what clock-state noise looks like.

**Verdict on Gate 5:** the FAIL is not evidence about the merged model; the locked protocol cannot separate model effect from thermal-order effect. Recommend interleaved, repeated A/B benchmark windows. `DO_NOT_PROMOTE` stands regardless on Gates 1 and 3.

---

## 3. SOP-27 recursive "Why?" peel (T1–T4 bedrock)

- **T0 (observation):** the NLL-calibrated search selected math gains 0.5–0.75 on every block, science gain 0 on 10/14 blocks; macro NLL fell 0.53 nats (1.108 → 0.577) with all six bootstrap lower bounds positive; greedy ARC formatting broke (116 outside) and strict GSM8K rose +35.
- **T1 — why near-zero science gains:** the calibration objective is **teacher-forced NLL on gold answer tokens only**, 24 examples/domain. Science gold answers are **single letters** (one token; base already answers 118/150 greedily, so first-token headroom is small). Math gold answers are **long CoT + `####` sequences** (many tokens, high base NLL, base non-compliant), where adapter merges compound large NLL gains. The optimizer rationally concentrated gain where the objective could move. Science ≈ 0 is the objective working as designed — not a search bug.
- **T2 — why macro NLL −0.53 coexisted with broken greedy ARC:** NLL never scores what the model generates **after** the answer token. Det raised P(correct letter) (held-out sci NLL 1.024 → 0.437) while the post-letter continuation drifted to `"A. <text>"` verbosity. Greedy decoding follows the argmax tail; the objective is blind to it. The TURTLE/KL vetoes constrain drift on C4/WikiText windows, not task format; 24 examples/domain is a tiny calibration sample.
- **T3 — why the tail drifted at all:** the math/code specialists were SFT-trained on long verbose targets (GSM8K CoT, MBPP code+tests) and merged at high gain on every block; LoRA deltas apply to all inputs, so the verbose-continuation prior leaks into ARC prompts, and the bare-letter science specialist sits at gain 0 on most blocks. But note: **uniform merge (science gain equal) shows the same drift (131/150 outside)** — the shared SFT itself broke the bare-letter habit in every fine-tuned arm, null control included. The gain allocation modulated NLL; it did not cause the format break.
- **T4 (bedrock):** the campaign's calibration objective measures **answer-token likelihood under teacher forcing, not generative behavior**. Any gain search under this objective will trade generation format/tail behavior for NLL. The stage-2 gates caught it (the `DO_NOT_PROMOTE` is correct), but the objective itself needs repair (below).

### Law-2b Transformational Steelman (strongest honest case, and why it still fails)

**Steelman:** "The RSI transformation is real and measurable: macro assistant NLL −0.53 nats with all six paired bootstrap lower bounds positive, generalization KL 0.011 (≤ 0.05), chat 8 → 9/12, strict GSM8K 49 → 84, and held-out NLL improved in every domain. The ARC strict-score drop is a parser artifact — under a lenient leading-letter parse Blueprint E scores 131/150 vs base 127/150, so answer selection did not collapse; the locked bare-letter fullmatch simply rejects the `"A. <text>"` answers that every fine-tuned arm now produces. The transformation is real; the measurement is wrong."

**Why it still fails (honest verdict):**
1. The lenient re-score is **post-hoc**. The strict scorer was preregistered; retrofitting a parser to rescue a failed gate is precisely the failure mode SOP-25 exists to catch.
2. Even granting the lenient parse, **Blueprint E does not beat its controls on greedy behavior**: `gain_shuffle_null` (shuffled null gains) scores 90 strict GSM8K vs det 84, and ties det on lenient ARC (131 vs 131). The NLL gains are real; the greedy gains are attributable to the shared SFT, not the searched gains. Gate 3's Post156 vetoes stand.
3. Gate 1's sci change (−60 pp strict) stands under the locked scorer, and the format regression is real even if parser-mediated — a deployed model that answers `"A. <text>"` to a bare-letter prompt is a real behavior change, whatever the scorer says.
4. The Gate 5 decode failure is likely a thermal-order artifact, but that rescues nothing: Gates 1 and 3 fail independently.

**Net:** NLL transformation real and bootstrap-solid; greedy transformation **not demonstrated above null controls**; format regression real but parser-mediated and shared across all fine-tuned arms.

### What to report transparently to `github.com/enuminous` (full B/A1/C/A2/D/E campaign)

| Pilot | Result | Peel-level lesson |
|---|---|---|
| B v1.1 | All six gains/lower bounds negative vs plain and stale controls | Likelihood objective found nothing to exploit |
| A1 | Δutility +0.0053 < +0.01 threshold; GSM8K veto | Utility gain below noise floor |
| C v1.1 | Receipt parsing failed; supplemental ΔKL missed; throughput < 95% | Measurement pipeline fragility |
| A2 v1.1 | 8/20 seeds beat both controls (< 16/20 required) | Seeded gains do not generalize |
| D | Seeded endpoint lost to L2 on all three studies; chat 3/12 vs teacher 8/12 | Greedy coherence decouples from loss |
| **E** | NLL −0.53 nats real; greedy macro −12.2 pp; ARC strict collapse parser-mediated (lenient 131 vs 127) and shared by all fine-tuned arms incl. null; GSM8K +35 = format alignment (reasoning proxy 101 → 89), null control beats det 90 vs 84; decode gate thermal-order confounded | **Objective blind spot confirmed at full scale** |

**Campaign-level bedrock finding:** five consecutive pilots show the same pattern — likelihood-based objectives (NLL / utility / KL) improve while greedy generative behavior and format compliance decouple, and uniform / shuffled-null / global controls routinely match or beat the searched configuration on greedy metrics.

**Recommendations (the honest `STOP`+redesign verdict):**
1. Make **greedy rollout format preservation** part of the calibration objective or a search-loop veto (score full generations, or NLL over answer + termination/format tokens, not answer tokens alone).
2. **Preregister dual scoring** (strict + lenient parse) so parser friction is measured, not discovered post-hoc.
3. **Interleave and repeat** throughput benchmarks (A/B/A/B, ≥ 3 windows) to remove thermal-order confounds.
4. Save greedy transcripts for **all** controls (uniform_search had none), so null-vs-searched greedy comparisons are always possible.
5. Report E as: `DO_NOT_PROMOTE` **stands**; the RSI gain search as currently objective-defined should be **stopped** pending objective redesign — the NLL gains are real but purchase no greedy improvement over null controls, and the objective cannot see the format damage it causes.

---

**Artifacts:** `peel_blueprint_e_arc_gsm8k.py` (diagnostic, R4 3/3, read-only) · `peel_blueprint_e_arc_gsm8k.json` (full per-arm classifications, length stats, telemetry windows) · this report. No files under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/` were modified; no GPU was used; nothing was uploaded.

# VERDICT: BLUEPRINT_E_SOP25_PEELED
