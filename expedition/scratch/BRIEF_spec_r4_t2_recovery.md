# Brief: `spec-r4-t2-recovery` — `Foundation-0/wc-spec` Round 04 (`google/gemma-4-31B-it` `T2` Recovery + SFT-vs-Online-GRPO Push toward `65+/120`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<350K` (`rg -n` + `<=120L` slices). Strict `H4`: ZERO Claude models/tools. Run all GPU workloads remotely on **Modal `1x H200`** (`CUDA_VISIBLE_DEVICES=""` locally).

## Mission
Build directly on our Blinded R2 PASS Round 03 (`main@dfaac9edc93d`, `40/44/53/55` out of `120` unseen Pure-`Init` Lean 4.36.0 theorems; `T1=16, T2=1 [-5!], T3=24/30 [80%], T4=12/30 [40%]`; SFT diag `p@1=42/120`) to execute **Round 04 (`experiments/round_04_t2_recovery/`)** on **Modal `1x H200`** (`<= $4.50` cap, reusing `wc-spec-scale-cache` at `$0` re-download!).

## STRICT IMMUTABILITY RULE
- **DO NOT modify anything inside `experiments/round_01_*`, `round_02_*`, or `round_03_gemma31b_stage3/`** (all sealed & R2 PASS!).
- **DO NOT touch `wc-spec-scale-cache:/hf_cache` or `/corpus_stage3/`** — write new Round-04 adapters ONLY to `/stage3_runs/round_04_t2_recovery/`.

## Steps
1. **Diagnose Round-03 `T2` Collapse (`1/30` vs `6/30` zero-shot) & Lock Preregistration:**
   - Read `$HOME/Projects/wc-spec/experiments/round_03_gemma31b_stage3/REPORT.md` (`<=120L` slices) and the `T2` failure taxonomy in `results.json` (plus inspect why `T2` dropped `6 -> 1` — e.g., SFT prompt/tactic over-specialization toward `omega`/`simp`, `T2` representation weight in `/corpus_stage3/`, `rstation_p40` hints for `T2` algebraic/induction/list/prop goals, or `149`-step overfitting where loss fell to `0.0615`!).
   - Also inspect the Round-03 `G6 HALT_GOODHART` (`ent=0.0` at GRPO step 3 on static SFT rollouts) and design a clean, non-collapsing fix (e.g., **(a)** early-stopped / `T2`-balanced SFT checkpoint with lower LR / higher `T2` mixing weight + `T2`-aware Pure-`Init` prompt cues, AND **(b)** true **online temperature-sampled `T=0.7` rollout GRPO** or KL-regularized policy step ONLY on non-zero-entropy live rollouts — falling back cleanly to the best verified SFT checkpoint if `G6` triggers!).
   - Commit `experiments/round_04_t2_recovery/PREREGISTRATION.md` with explicit kill gates (`T2 >= 10/30`, overall `pass@1 >= 46/120`, `Riccati K=2 >= 60/120`, `0` forbidden axioms, `100%` Modal+local parity, `0` AST/13-gram eval leakage vs `fp=5cf85359603e9b0c...`, `Law 4: N0`, qualified `1-turn` vs `2-turn K=2` frontier comparison!).
2. **Modal `1x H200` Execution (`<= $4.50`):**
   - Run **Phase A:** First evaluate the EXISTING saved Round-03 pure SFT checkpoint (if saved on `/stage3_runs/round_03_gemma31b/`) OR train the `T2`-balanced, properly-regularized `GaugeWhitenedActGRA` SFT LoRA (incorporating the post-R03 `actgra_lora.py` FP64 fix!) on `/corpus_stage3/` (`T2` upweighted, zero eval leakage verified live!).
   - Run **Phase B:** Optional short online `T=0.7` live-Lean `R_lex` GRPO phase (with `AntiGoodhartGate` `G6` active and entropy floor `> 0.05` so zero Goodhart collapse!). Keep the best verified checkpoint by held-out validation or honest pre-selected rule (never cherry-pick on test!).
   - Run **Phase C (Full Held-Out `120`-Theorem Live Lean 4.36.0 Eval):** Measure `pass@1`, `pass@4`, `Riccati K=2`, and `p@4 | K=2` across ALL `120` unseen theorems (`T1-T4`, 3 seeds) with `P382` `graph_init_guard`, `P390` anti-doom, `P385` zero-escape (`100%` Modal + local Lean 4.36.0 parity, `0` forbidden axioms), real NVML energy, and `WEIGHTS=0` in git!
3. **`weft-loom` Bundle, `100%` `mutate` `verify.py`, Push & Signpost:**
   - Commit `experiments/round_04_t2_recovery/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` + update `experiments/INDEX.md` and root `README.md` (`R01 -> R02 -> R02b -> R03 -> R04`, keeping all frontier comparisons strictly apples-to-apples!).
   - Build `verify.py` from Day 1 to our R2-PASS standard (re-derives all rates/CIs/ID-sets/NVML/spend/gates/table parity, runs live R5 suites, passes `3x -I` bit-identical + `audit-check --scripts` `r4=1/1` + high `aletheia mutate`!).
   - Verify `gh repo view Foundation-0/wc-spec --json isPrivate` (`true`), push to `main` (standalone `git -C ... push`), post ONE crisp 5-8 line link-only update on `Foundation-0/wc-spec#1`.
4. **Receipt & Handoff:** Write `$HOME/Projects/expedition/scratch/WC_SPEC_ROUND4_T2_RECEIPT.md`. Close via `post_message` (`<=8L`, `<=1500 B`, `[done]`, `p@1`/`p@4`/`K=2` + `T1/T2/T3/T4` + spend + commit SHA + receipt SHA-256) AND `swarm_wait(since=5942)` in the same turn.
