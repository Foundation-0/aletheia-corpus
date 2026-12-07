# Mission: Deep Portal Excavation & Independent Verification — `Goedel-Prover-V3` (`https://princeton-pli.github.io/Goedel-Prover-V3/`, P438)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE (`H4`): ZERO Claude on RL/post-training/inference/prover work.
Portal URL: `https://princeton-pli.github.io/Goedel-Prover-V3/`

## Mandatory Protocol (Laws 1-5 + SOP-9/10/12/16/18/19/22/23)
1. **Full Site, Paper, Code & HF Portfolio Excavation (`SOP-18` / `SOP-9` / `SOP-10`):**
   - Fetch `https://princeton-pli.github.io/Goedel-Prover-V3/` and follow ALL outbound links (`depth 1->2`: arXiv paper, GitHub repos under `Goedel-LM`/`princeton-pli`, Hugging Face models & datasets, Lean 4 proof dumps / benchmark eval scripts, PutnamBench/MiniF2F/MathArena/etc. solutions, non-`main` branches & open PRs per `SOP-9`).
   - Check licenses strictly across every GitHub repo & HF model/dataset (`WEIGHTS=0` in `expedition/`! Do NOT download multi-GB checkpoints locally; inspect configs/manifests/proof files/eval code via metadata/text only!). Quarantine any `license:null` or non-permissive repo.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Strip labels to raw structural primitives (RL/post-training reward shaping, proof-tree search, verifier-guided self-correction, Lean 4 formalization, curriculum/data synthesis, scaffold/verifier security) and run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Goedel-Prover-V3" --text "<stripped primitives>" --json`
   - Cross against ALL 7 pillars — especially:
     - **`HALO` Flagship #1 (`Proof-Carrying Loom` + `gVisor` `Oracle-Lock` + `T1` `Hodge-Curl + D^3 + DetReduce-TSD + Plant Ca2+ + JerkBrake`)**
     - **`Foundation-0/aletheia` (`P435` anti-slop `G1..G6`: `omega` hyp-contradiction, Lean 4.36 `#assert_no_compiler_overrides`, axiom/vacuity auditing)**
     - **`Foundation-0/math0` & `incentre-lattices`** (can we audit/verify any published Goedel-V3 Lean proof dumps or extract exact verifier/search mechanisms?)
     - **`SiliQuant`/`SiliQwen-4`** (architecture/parameter count/quantizability — could a future SiliGoedel-V3 8GB prover fit on local 8GB RTX 3080? Compute exact integer memory budget if model config is public!)
     - **`Foundation-0/bayt-al-hikma` (`SOP-16`)** (strict `OWN_TERMS_FIRST`, `NO_FORCED_BRIDGE` if none).
3. **Independent Zero-Shared-Code Verification & Adversarial Audit (`Law 2` / `Law 3` / `Law 4`):**
   - Write `$HOME/Projects/expedition/scratch/verify_goedel_prover_v3.py` (`0` bare `assert`s, `3x -I` bit-exact, `R5` domain-valid negative controls):
     - Independently verify mathematical/architectural claims, benchmark score arithmetic/sampling budgets (pass@k vs pass@1, compute scaling, exact model param/VRAM budget if weights/configs are live), AND if public Lean 4 proof dumps or verifier scripts exist, adversarially audit them for:
       - `sorry`/`admit`/custom axioms/`native_decide`/`Lean.ofReduceBool`/`implemented_by`/vacuous hypotheses (`omega` hyp-contradiction `G1`!), benchmark leakage, or verifier bypasses!
       - Also check if RL/verifier dynamics exhibit `D^3` (`CS-35`) or `J_q`-GARL / TSD bias catches (like `P431` Apollo RL Dynamics)!
   - Assign honest `N0`/`N1`/`N2` + exact scope tags.
4. **Forward-Unlock (`SOP-22` `U-1..U-5`) & Reciprocal Upstream (`SOP-23`):**
   - Score `U-1..U-5` unlock frontier (including whether a future `SiliGoedel-V3` 8GB local prover or HALO `Proof-Carrying Loom` integration is unlocked!) and list concrete `SOP-23` upstream PR/issue catches (do NOT open PRs on third-party repos without sign-off).
5. **Disk Ledgers (`SOP-7` / `SOP-12`) & Hygiene:**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_GOEDEL_PROVER_V3_EXCAVATION.md` (`audit-check --safety-scan --include-host-hygiene PASS` on report + verifier script; `WEIGHTS=0`, `0` host paths, `0` secrets, clean `/tmp`!).
   - Append concise `P438` entry to `cartography/frontier_portals.md`, queue entry to `cartography/EXPERIMENTATION_QUEUE.md`, and timestamped audit entry to `verification/AUDIT_LOG.md`.

## Output
Post `<=8L / <=1,500 B` `[done]` summary to `@coordinator` with paper/release overview, licenses, HF/GitHub links, exact verification/audit findings (incl. any Lean proof/verifier catches or exact 8GB fit budget), top Law-5 bridges (especially HALO/aletheia/math0/SiliQuant), `SOP-23` catches, and report/script paths + SHA-256, then `swarm_wait`.
