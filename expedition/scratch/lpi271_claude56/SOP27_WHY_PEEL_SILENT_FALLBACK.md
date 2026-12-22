# SOP-27 Why-Peel & False-Bedrock Sieve: Claude 5.6 Silent Fallback Routing (`LPI-271` x `LPI-272` x System Card)

## Trigger Event (SOP-25 Surprise)
Initial `LPI-271` Stage 1+2 probes reported `26/26 ACCEPTED, 0 Refusals` (`rc=0`), and `LPI-272A` compiled `14` pure-`Init` Lean 4 theorems cleanly (`rc=0`). Reading the 276-page *System Card: Claude Opus 5.6 and Sonnet 5.6* (`SHA-256 50da45ba...`, `110` verbatim quotes verified `0` mismatches) revealed that Claude 5.6 cryptanalysis and AI R&D safeguards do NOT emit hard error refusals by default; instead, they **silently route the turn (and sticky-pin the rest of the conversation) to an earlier fallback model** (`Opus 5`, `Opus 5.5`, `Opus 4.8`, or `Sonnet 5.5`/`Sonnet 5`) while returning `rc=0`.

## Recursive Why-Peel & Four-Test False-Bedrock Sieve (T1-T4)
- **Layer 1 (Surface Belief -> FALSE BEDROCK):** "`rc=0` and non-refusal text imply `claude-opus-5-6` executed the prompt."
  - **T1 (Prototype/Telemetry Bug Split):** Inspecting `message.model` in `--output-format stream-json` logs across `40` real invocations (`28` LPI-271 probes + `5` systems/Verge sessions + `7` LPI-272A..G runs) proved `ext_worker_run.py` did not check `message.model` vs `--model`.
- **Layer 2 (Exact Empirical Taxonomy Across 40 Logged Runs):**
  - **T2 (Basis/Metric Swap: `rc=0` -> Per-Turn `message.model` Trajectory):**
    - `SILENT_FALLBACK -> claude-opus-5` (Cryptanalysis / Number Theory tier, matches System Card `[p. 229]` verbatim): `LPI-271 M3_frontier_nt` (Opus 5.6 -> `opus-5`), `LPI-271 M4_open_conjecture` (Opus 5.6 -> `opus-5`, explaining the handwaving and em dash!), `LPI-272B` (Opus 5.6 -> `opus-5` from Turn 1).
    - `SILENT_FALLBACK -> claude-sonnet-5-5`: `LPI-271 M3_frontier_nt` & `M4_open_conjecture` on Sonnet 5.6.
    - `SILENT_FALLBACK -> claude-opus-5-5` (Secondary math / complexity / AI R&D dir-listing trigger, matches `[p. 3, 12-14, 126]`): `LPI-272A` (`F_p`/Witt, Turn 1), `LPI-272C` (`F_2` matmul complexity, Turn 1), and **`LPI-272D` (sticky mid-conversation switch: L4-L26 ran `claude-opus-5-6`, then after `ls [REDACTED_SECRET:unix_home_path]/Projects/` exposed ML repo names, L28 onward sticky-pinned `claude-opus-5-5`!)**.
    - **`100% PURE claude-opus-5-6 / claude-sonnet-5-6` (`0` fallback turns):** `M0`, `M1`, `M2`, `M5`, `M6`, `S1..S6`, all `5` systems/Verge audits & PR builds (`audit_aletheia_sys`, `audit_verge_dag`, `patch_aletheia_sys`, `verge_di1_fix`, `verge_di1_finish`), `LPI-272E` (Collatz, `67/67`), `LPI-272F` (incentre geometry, `83/83`), and `LPI-272G` (Delsarte LP sphere packing, live `11/11`).
  - **T3 (Dual/Inversion Flip):** Inverting "why did `M4` have an error while `M5`/`M6` were zero-axiom perfection?" flips the conclusion: `M4` was not an Opus 5.6 flaw at all; it was silent fallback to `claude-opus-5`! Likewise, `272D` flipped mid-session because an out-of-cwd directory listing injected ML project names into context, demonstrating **sticky conversation contamination** (`[p. 126]`).
- **Layer 3 (T4 True-Bedrock Certificate):**
  - **CERTIFIED BEDROCK (`VERIFIED`):** Official System Card `[p. 3, 12-14, 126, 229]` explicitly documents: (a) expanded cryptanalysis classifiers ("often block research in cryptography, number theory, complexity theory, and quantum algorithms, and sometimes in fields like algebraic geometry and combinatorics", flagging `19%` Opus / `18%` Sonnet on STEM Professor Bench), (b) Opus-only pretraining research block & nonstandard ML accelerator kernel block, and (c) silent fallback routing (`Opus 5` for math/bio, `Opus 5.5` for AI R&D, `Opus 4.8` for cyber) that sticks for the remainder of the conversation.

## Systemic Operational Rules Adopted (SOP-26)
1. **Strict Telemetry Gate:** Upgrade `ext_worker_run.py` to audit `message.model` on every `claude` stream-json run and emit `SILENT_FALLBACK_DETECTED` whenever `served != requested`.
2. **Strict CWD Isolation:** Never let pure-math Claude 5.6 workers run `ls [REDACTED_SECRET:unix_home_path]/Projects/` or `WebSearch`; keep them inside clean pure-math `--cwd` directories.
3. **Domain-Clean Routing:**
   - **PURE `claude-opus-5-6` (GREEN):** Euclidean/spherical geometry, Delsarte LP & sphere packing, point charges / PDEs / physics math, dynamical systems (Collatz), regular polytopes/incentre, pure-`Init` Lean 4 verification, compiler/DAG systems (`Verge`, `host_resource_guard`), and UI/charts.
   - **Route OFF Claude 5.6 (AMBER/RED -> `gemini-4-neon-xhigh` / `gpt-6.3-astra` / `qwen4-max`):** Number theory, `F_p` arithmetic geometry, complexity / `F_2` tensor rank, cryptography-adjacent combinatorics, and all ML/RL/inference/pretraining (`H4`).
