# Auto-SOP25 × SOP27 Why-Peel: Strike 2 (Act 5 Confound Control + Gauge-Safe L2 + Act 6 PY-Gauge)

You are an independent adversarial research auditor executing a **mandatory SOP-25 (Expectation-Mismatch Inversion) + SOP-27 (Recursive "Why?" Peeling with T1–T4 False-Bedrock Sieve)** on the just-completed NVIDIA L4 Cloud GPU experiment:
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/`
- Primary artifacts to inspect: `SUMMARY_STRIKE2_ACT6_PYGAUGE.md`, `STAGE1_VERDICT.json`, `logs.json` (IMPORTANT: `logs.json` is large — NEVER read it raw! Run ONE short `python3 -I -B` one-shot script to print schema keys, per-seed BPB means/SDs, per-document paired t-test/Wilcoxon, active-token counts, and cache swap decomposition, then read only the compact `.py` files!), and the exact training/evaluation/tokenization Python files inside `strike2_act6_pygauge/`.

## What Happened (Empirical Ground Truth — Do NOT Change Numbers)
- Overall Verdict: **FAIL (2 PASS / 2 FAIL)** across 60 fits on NVIDIA L4 (`366.163 s`, `~$0.081`, 3 seeds `17/29/43`, `1,509,760` params, `WEIGHTS=0`).
- **Gate 1 PASS (Beyond-Window MTF Confound Control):**
  - Sliding `Static_8192` minus `DocScope_MTF_L2` = `+0.239594` (English) / `+0.359905` (CPython) BPB; removing older entries cost `+0.317007 / +0.212100`; blocks with distant hits gained `+0.267226 / +0.383420`.
  - Equal-byte unrelated-cache swap collapsed the sliding advantage (`-0.367407 / -0.144427`; slot-matched `-0.371696 / -0.167052`), **BUT** swapped caches still beat *empty* caches by `+0.069093 / +0.166058` BPB.
- **Gate 2 PASS (Gauge-Safe L2 Resolved the CPython Sign Flip):**
  - `NoL2 - orig L2`: `+0.103862 / -0.076613` (reset), `+0.059817 / -0.033248` (doc).
  - `NoL2 - safe L2`: `+0.092894 / +0.062057` (reset), `+0.059781 / +0.021656` (doc).
- **Gate 3 FAIL (`PY-Gauge` Cold-Start):**
  - `PY-Gauge` scored `2.959481` (English, **FAIL** vs `2.7236` ceiling, `+0.236` worse) and `2.353567` (CPython, **BEAT** `2.4565` ceiling by `-0.103` BPB!).
  - Tied `V=2,048` (`263,040` embedding params, `19.5930%`); dense training positions matched, active token counts differed.
- **Gate 4 FAIL (`PY-Gauge` Full Documents):**
  - `PY-Gauge` scored `2.414488 / 1.975461`, **BEATING BOTH** sliding `Static_8192` (`2.696496 / 2.408358`, gain `+0.2820 / +0.4329` BPB!) **AND** `DocScope_MTF_L2` (`2.477856 / 2.078653`, gain `+0.0634 / +0.1032` BPB!).
  - Missed ceilings (`2.373 / 1.971`) by `0.0415` English / **`0.00446` CPython**, and failed `p < 0.001` on two-sided paired **3-seed (`df=2`, `t_crit=31.60`)** tests (`p=0.00131/0.00659` vs sliding; `0.0182/0.0303` vs MTF).

## Required Analysis (Strict Law 2 / Law 4 / Law 5 / SOP-25 / SOP-27)
Inspect the actual code and `logs.json` in `strike2_act6_pygauge/` (read-only analysis — do NOT modify Strike 2 outputs or launch GPU jobs!) and peel EVERY ONE of these 4 structural mysteries down to T1–T4 bedrock:
1. **Mystery 1 (Gate 2 Sign-Flip Mechanism):** What exact mathematical operator difference between `orig L2` and `safe L2` turned CPython from `-0.0766 / -0.0332` to `+0.0621 / +0.0217` while preserving English `+0.0929 / +0.0598`? Write the exact equation + code line citations.
2. **Mystery 2 (Gate 1 Residual Swap Gain `+0.069 / +0.166`):** Decompose `L_empty - L_unrelated` vs `L_unrelated - L_correct` from `logs.json`. Is the `+0.069 / +0.166` residual pure generic-corpus compression / bytes-per-token warmup (domain prior) vs true document-specific memory?
3. **Mystery 3 (Gate 3 Cold-Start English-vs-CPython Asymmetry — `2.9595` FAIL vs `2.3536` PASS!):** Inspect the exact Pitman-Yor parameters (`d`, `theta`, vocabulary `V=2048`, bytes/token ratio, active tokens trained per 300 updates, embedding capacity `19.6%`, cold-start cache table size). Quantify how much of the `+0.236` English regression is:
   - **T1 (artifact/budget/hyperparam):** e.g., active-token count mismatch (fewer effective bytes seen in 300 dense-position updates, or Pitman-Yor discount `d` tuned for bursty code rather than flat English),
   - **T2 (basis/representation):** e.g., `V=2048` tied table vs `Static_8192` static BPE vocabulary on high-entropy English cold-start,
   - **T3/T4 (genuine rate-distortion / Pitman-Yor cold-start tax):** exact information-theoretic cost of an unadapted Chinese Restaurant Process table on 160-byte cold resets.
4. **Mystery 4 (Gate 4 Full-Document Win Yet Ceiling/p-Value Fail):**
   - Compute per-seed means/SDs AND per-document paired statistics (paired t-test, Wilcoxon / sign test across all test documents in `logs.json`!) to separate the **`df=2` (`t_crit=31.60`) statistical-power artifact** from true effect size!
   - Quantify the exact gap (`0.0415` English / `0.0045` CPython) to the ceilings and check whether `PY-Gauge` vs `DocScope_MTF_L2` win (`+0.0634 / +0.1032 BPB`) holds across document lengths (`<2KB`, `2-8KB`, `>8KB`).
5. **Actionable Verdict & Next Minimal Experiment / `Moissanite-Labs/weft` PR Guidance:**
   - Classify the Strike 2 overall failure cleanly into **T1 / T2 / T3 / T4** percentages with exact evidence.
   - Recommend whether to: (a) ship Strike 2 honestly as-is (2 PASS / 2 FAIL, highlighting Gauge-Safe L2 + MTF Confound Control + `PY-Gauge` document wins + cold-start English trade-off) into `Moissanite-Labs/weft`, AND/OR (b) specify the exact minimal 1-variable follow-up (`Strike 2b`) if a T1 fix could cleanly close English cold-start + doc ceilings.

## Deliverables
Write ONE compact, evidence-backed Markdown report (zero fluff, verbatim numbers + exact `file:line` citations, explicit T1–T4 sieve table, `<=120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/SOP27_WHY_PEEL_STRIKE2_PYGAUGE.md`
Do NOT modify any existing Strike 2 receipt or JSON files.
