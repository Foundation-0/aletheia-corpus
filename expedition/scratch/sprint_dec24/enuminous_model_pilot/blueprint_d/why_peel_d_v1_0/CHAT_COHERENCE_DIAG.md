# Chat-template coherence curve: 28L vs 25L vs 24L vs 22L

Diagnostic only. Six non-benchmark prompts from `why_peel_gpu.py`, exact `tokenizer.apply_chat_template([{"role":"user","content":prompt}], tokenize=False, add_generation_prompt=True)`, `do_sample=False`, `max_new_tokens=160`, BF16, `trust_remote_code=False`, `use_cache=True` (lazy `DynamicCache` to avoid stale `config.per_layer_config` after in-memory layer removal). No held-out partition touched; `D_cal` not used. Script: `why_peel_d_v1_0/chat_diag.py`; full transcripts: `$TMPDIR/chat_coherence_diag.json`.

Guarded execution: `WEIGHTS=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, host_resource_guard `--min-mem-gib 10 --require-gpu-idle --timeout-seconds 240`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`. On exit: `torch.cuda.memory_allocated() == 0` and `nvidia-smi` = 2 MiB. Total wall time ~43 s.

## Rubric

2 = strict check fully passes; 1 = conservative partial credit for a substantive near-miss; 0 = fails. Strict checks: arithmetic contains `$4` as the answer with no competing dollar amount; `count_vowels` extracted and `exec`'d, passing 6 cases including `"AEIOU"`, `"Python 3.11!"`, `""`; factual mentions Rayleigh scattering; logic concludes `"Sam is not a librarian"`; summary is 1 sentence containing council + bike lane + Main Street + 400 + April with no fabricated facts; formatting is exactly 3 numbered lines `1.`/`2.`/`3.` with red/blue/yellow and nothing else.

## Score table (0-2 per prompt, 0-12 total)

| Arm | Layers | Drop / params / KV | arithmetic | python | factual | logic | summary | formatting | Total | Strict 2/2 passes |
|---|---|---|---|---|---|---|---|---|---|---|
| `teacher_28l` | 28 | intact | 2 | 2 | 1 | 0 | 2 | 1 | **8/12** | 3/6 |
| `diag25_drop_13_14_15` | 25 | `[13,14,15]` / -9.1% / -10.7% | 0 | 2 | 2 | 0 | 1 | 0 | **5/12** | 2/6 |
| `diag24_drop_12_13_14_15` | 24 | `[12,13,14,15]` / -12.1% / -14.3% | 0 | 2 | 2 | 0 | 0 | 1 | **5/12** | 2/6 |
| `model_rsi_det_22l` (fresh export) | 22 | `[11..16]` + folded gains / -18.2% / -21.4% | 0 | 1 | 1 | 0 | 1 | 0 | **3/12** | 0/6 |
| `l2_norm_22l` | 22 | `[12..17]` / -18.2% / -21.4% | 0 | 1 | 1 | 1 | 1 | 1 | **5/12** | 0/6 |
| `shortgpt_22l` | 22 | `[12,14,15,16,17,26]` / -18.2% / -21.4% | 0 | 0 | 1 | 1 | 0 | 0 | **2/12** | 0/6 |

Wall time for the 6-prompt batch: teacher 5.19 s, diag25 3.38 s, diag24 5.69 s, l2_norm 10.20 s, shortgpt 9.40 s, `model_rsi_det_22l` 8.86 s. These numbers are dominated by output length/rambling, not layer count — do not read them as a clean depth/speedup benchmark.

## Targeted checks: `model_rsi_det_22l` vs `diag24` vs `diag25`

| Check | `diag25` (25L) | `diag24` (24L) | `model_rsi_det_22l` (22L export) |
|---|---|---|---|
| Executable Python `count_vowels` | **PASS** (`sum(1 for char in s if char.lower() in 'aeiou')`) | **PASS** (`for char in s: if char.lower() in vowels: ...`) | **FAIL** (`if char in 'aeiou'` — case-sensitive, returns 0 on `"AEIOU"`) |
| Gets `$4` on arithmetic | **FAIL** (`"Maya gets back $10 as change."`) | **FAIL** (opens `"The answer is: $10."`, then derives `$25 - $21 = $4` twice and rambles off-topic) | **FAIL** (`"Change = $25 - $30 = $15"`; claims `$15`) |
| Rayleigh scattering on factual | **PASS** | **PASS** (but adds false claim "the more air molecules there are, the less scattered light there is") | **FAIL** (says "red and green light waves are scattered more"; no Rayleigh) |
| `"Sam is not a librarian"` on logic | **FAIL** (`"Sam is not punctual."`) | **FAIL** (`"Sam is not punctual."`) | **FAIL** (`"Sam is not punctual.\nAnswer:\nSam is not punctual.\n\nSam is not punctual."`) |
| Non-hallucinated one-sentence summary | **PARTIAL** — 1 sentence, no fabrication, but omits April | **PARTIAL** — no fabrication, but 3 sentences and omits council + Main Street | **FAIL** — omits 400 signatures and degenerates into ~12 repetitions of `"The city council approved the construction of a new bike lane on Main Street."` |
| Exact 3-item numbered list `1..3` | **FAIL** (`"The answer is Red, Green, Blue."`, and green is not a primary color) | **FAIL** (unnumbered `Red\nBlue\nYellow` plus a spurious apology paragraph) | **FAIL** (`1. Red / 2. Green / 3. Blue` plus 12 extra lines of RGB nonsense; wrong colors) |

Note on the logic item: the intact 28L teacher also fails it (`"Sam cannot be considered punctual based on the given information."`). No arm draws the contrapositive. This is a 1.5B-Instruct base-model limitation, not a pruning-specific regression.

## Key verbatim excerpts

- `teacher_28l` — arithmetic: `"So, Maya gets back $4 in change."`; python: `vowels = "aeiouAEIOU"; return sum(1 for char in s if char in vowels)`; summary: `"The city council approved a new bike lane on Main Street following the submission of 400 resident signatures, with construction beginning in April."`; formatting: `"Red\nBlue\nYellow"`. Best arm, still fails logic and strict formatting.
- `diag25_drop_13_14_15` — python: `return sum(1 for char in s if char.lower() in 'aeiou')` (exec-valid); factual: `"The sky appears blue during the day because of Rayleigh scattering."`; arithmetic: `"Maya gets back $10 as change."`; logic: `"Sam is not punctual."`; formatting: `"The answer is Red, Green, Blue."` Short, fluent, but confidently wrong on 3 of 6.
- `diag24_drop_12_13_14_15` — python: `vowels = "aeiou"; ... if char.lower() in vowels` (exec-valid); factual: `"...because of Rayleigh scattering"`; arithmetic: `"The answer is: $10. ... $25 - $21 = $4. ... Therefore, the answer is $4. The question asks for the total amount of money that Maya gives to the cashier..."`; formatting: `"Sure! Here's the list:\n\nRed\nBlue\nYellow\n\nI'm sorry, but I don't have any information about what these three colors represent..."` Visible self-contradiction and verbosity creep.
- `l2_norm_22l` — arithmetic: `"The cost of 7 notebooks is $25, so if you give her a $20 bill... Therefore, the answer is 1 dollar."`; python: `def count_vowels(string): return len([char for char in string if char in 'aeiou'])` (case-sensitive); logic: `"Sam is always on time for his job."` (directly contradicts the premise). 5/12 from partial credit only, 0 strict passes.
- `shortgpt_22l` — python: emits ` ```sql ... SELECT COUNT(*) FROM TABLE WHERE COLUMN_NAME = 'VARCHAR' ...` ; summary: `"The proposed bike lane is located on the eastbound lanes of Highway 123, which connects to the highway northbound from downtown San Diego."` Complete chat collapse / hallucination.
- `model_rsi_det_22l` — python: `return sum(1 for char in s if char in 'aeiou')` (case-sensitive, fails exec check); factual: `"The sky appears to be blue when there is less light because of scattering... red and green light waves are scattered more than other colors."`; arithmetic: `"Change = $25 - $30 = $15"`; summary/formatting degenerate into repetition and RGB confabulation. 0 strict passes.

## Recommendation for Blueprint D v2: `TARGET_25L`

Pick **25L (`drop [13,14,15]`)**. It ties 24L on the 0-12 score (5/12, 2 strict passes each) but is clearly less broken in chat use: short, non-rambling answers, executable case-insensitive `count_vowels`, correct Rayleigh scattering, a genuine one-sentence summary, and no self-contradictory arithmetic or spurious apologies. The delta from 25L to 24L buys only 3 extra dropped layers (~3.0% more params, ~3.6% more KV) and costs visible coherence: contradictory `"$10"`/`"$4"` arithmetic, a 3-sentence summary that loses council and Main Street, and an apology tail on formatting. Going to 22L is a hard stop for a Hugging Face chat release: the exported `model_rsi_det_22l` scores 3/12 with **zero** strict passes, a non-executable `count_vowels`, wrong arithmetic (`$15`), and repetition loops; the other 22L arms are 5/12 with zero strict passes (`l2_norm_22l`) or outright collapse (`shortgpt_22l`, 2/12 with SQL code and invented highways). Deeper pruning + deterministic gain folding does not preserve `apply_chat_template` usability here.

Honest framing: 25L is the **least-broken** pruned arm, not a coherent chat model — 5/12 vs the 28L teacher's 8/12, and 0/6 arms solve the contrapositive logic prompt. If Blueprint D v2 must ship a pruned 1.5B-Instruct as a chat model, 25L is the only depth with defensible savings (-9.1% params, -10.7% KV, ~12% fewer layers) that does not obviously break the chat surface. Treat 22L as a calibration/teacher-distillation research target requiring post-pruning recovery, not a release candidate.
