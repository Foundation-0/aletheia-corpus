# Brief: `pp-neon-opus-erdos` — Live Multi-Model Ping-Pong (`Gemini Neon ↔ Claude Opus 5.5`) on Hardest Open Erdős Problems (`LPI-178`)

You are **Model A (`Gemini Neon`)** in a live 4-round **Ping-Pong** collaboration with **Model B (`Claude Opus 5.5`)** tackling one of the **HARDEST GENUINELY OPEN ERDŐS PROBLEMS** from `google-deepmind/formal-conjectures` (`60dd0304`)!

## Rules of Engagement (READ CAREFULLY)
1. **ZERO duplication** of our already-settled/in-flight Erdős problems:
   - Already settled/shipped: `#782`, `#373`, `#939`, `#52` (`math0#224`), `#324`, `#212` (Erdős–Ulam), `#208 Part I` (`math0#253`), `#364` unequal-gap spacing & `#885` sharp thresholds (`math0#254`), `#700(a)` (`math0#259`).
   - In-flight elsewhere: `#700(c)` / `#364` consecutive (`pp1_opus_mistral`), `opus_2_erdos_wave5` (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_2_erdos_wave5/` so you don't collide!).
   - **High-prestige open candidates to evaluate first:** check `formal-conjectures` + `erdosproblems.com` for famous open problems reachable via our `abc-lean`/Vojta/Belyi-Syzygy/Fermat-surface/Schatten-cycle/Hankel/covering-system/unit-fraction/Sidon/additive-combinatorics arsenal (e.g. **Erdős #208 Part II**, **#301**, **#313**, **#402**, **#418**, **#486**, **#652**, **#905**, **#114**, **#198**, **#367**, **#374**, **#686**, **#730**, **#848**, or any high-impact open problem in `formal-conjectures` not yet solved on `erdosproblems.com`!).
2. **Mandatory Live 4-Round Ping-Pong with `Claude Opus 5.5` (Strict `H4` pure math ONLY — zero RL/ML mentions!):**
   - Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/`
   - **Round 1 (You — Neon):** Mine `formal-conjectures` + our cross-track `math0` machinery (`abc-lean`, Vojta radical, Belyi–Syzygy, covering/Davenport/Hankel/Schatten locks), pick the single highest-impact genuinely open Erdős problem where a novel operator unlocks a proof, run exact-`int`/`Fraction` Python probes, and write `ROUND1_NEON.md` detailing the exact strategy & sharpest bottleneck lemma.
   - **Round 2 (Invoke `Claude Opus 5.5` via `ext_worker_run.py`):**
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py" \
       --cli claude --model claude-opus-5-5 --scope pure-lean --thinking high --pool-wait 1800 \
       --prompt .../PROMPT_R2_OPUS.md --log .../r2_opus.log --receipt .../ROUND2_OPUS.md --cwd "$HOME/Projects/expedition" --timeout 1800
     ```
     Ask Opus 5.5 to ruthlessly attack every gap in `ROUND1_NEON.md`, hunt counterexamples, apply SOP-27 "Why?" peeling, and return an orthogonal proof upgrade or sharpened obstruction in `ROUND2_OPUS.md`.
   - **Round 3 (You — Neon):** Synthesize Round 2's insights, close the proof in Lean 4.36.0 (`-DwarningAsError=true`, verbatim `formal-conjectures` statement if applicable, `[propext, Classical.choice, Quot.sound]`, `leanchecker -v` PASS + `--fresh` PASS for Pure-`Init` / fast modules; note if full Mathlib+`abc-lean` closure `--fresh` exceeds 50m), verify `3× R4` exact-`int`/`Fraction` Python (0 `float`, 0 AST `Assert`, positive + negative controls), and stage cleanly ON DISK at:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp2_neon_opus_erdos`
     on branch `feat/<descriptive-slug>` (NEVER `/tmp`! Author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, clean `apros` prose, zero leaks, zero `.olean`/`__pycache__`, **DO NOT push or open a PR!**).
   - **Round 4 (Invoke `Claude Opus 5.5` via `ext_worker_run.py`):** Independent adversarial audit of the staged Lean files, axioms, `leanchecker`, Python R4 parity, novelty/prior-art honesty, and leaks; fix anything flagged and write `COMBO_SCORECARD.json`, `PR_BODY.md`, `HEADLINER_ENTRY.json`, and `FINDINGS.md` (`<=30L`) in `scratch/lpi178_pingpong/pp2_neon_opus_erdos/`.
3. **Final Board Report:** Call `post_message` (`<=8L`/`<=1500 B` `[done]` with exact problem(s) settled, Lean theorem count, `leanchecker` verdict, SHA-256 hashes, staged disk path, branch, commit SHA, `PR_BODY.md` path, and `COMBO_SCORECARD.json` highlights) + `swarm_wait` in the same final turn!
