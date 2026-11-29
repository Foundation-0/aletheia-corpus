# Wave-24a Scout (`p259-resid-rl-loop-scout`) — Portals `P259a`, `P259b`, `P259e` (CPU-Only)

## Mission & Strict Protocols (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
Excavate and cross-pollinate these 3 public portals against ALL **Moissanite-Labs** (`SiliQuant`, `SiliQwen 2.0`, `SiliGemma`, `Silqing`, `SiliSphere`/`HoloSphere`, `SiliKernels`, `SiliTrain`/`Track S200`, `SiliLoop`/`jasontitus/loopedqwen#1`, `SiliSense`, `OptiFab`) AND **Foundation-0** (`aletheia`, `math0`, `quotient-lp-bounds`, `incentre-lattices`, `fractals`, `point-charges`, `continuum`, `cave-expedition`, `bayt-al-hikma`) pillars:
1. **`P259a`**: `https://research.google/blog/supercharging-transformer-residual-connections/`
2. **`P259b`**: `https://zanette-labs.github.io/rl-rollouts/`
3. **`P259e`**: `https://huggingface.co/buckets/burtenshaw/qwen-arc-loop/tree/eval`

## HARD RULES
- **CPU-ONLY:** ZERO GPU allocations, ZERO PyTorch/multi-GB weight downloads (`hf` metadata / lightweight text/JSON inspection only — NEVER download multi-GB safetensors/checkpoints!), ZERO Claude models/CLIs (`HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE`!).
- **Public-Only & Zero Bypass:** Respect any 403/CAPTCHA/auth gate strictly (never bypass); verify `isPrivate == false` / `private == false` on EVERY GitHub repo & HF artifact before citing.
- **Do NOT edit** `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, `VALUE_CAPTURE_LEDGER.json`, or any `track-s*` files (a dedicated Wave-24 weaver will register them cleanly once both scouts finish).
- **Keep worker context `< 280K`** (bounded `<=120L` slices, compact JSON/HTML parsing via clean script, zero raw HTML dumps into chat).

## Mandatory Execution Checklist
1. **Recursive Nested-Link Excavation (`SOP-18`):** Fetch each portal's public HTML/text/API metadata (for `P259e` inspect `hf buckets` CLI or public HF bucket API + README/eval tree listing cleanly without downloading multi-GB weights!), extract ALL outbound links (papers, arXiv, GitHub repos, HF models/datasets/buckets/spaces, companion blogs), and follow high-signal nested links (`depth 1 -> 2 -> ...`, cycle-safe) until incremental value is exhausted. Save the full cycle-free link DAG to `$HOME/Projects/expedition/scratch/p259_resid_rl_loop_link_dag.json` (`cycle_free=True`, node/edge counts verified).
2. **Full-Branch, Open-PR & Symmetric GH+HF Author-Portfolio Audit (`SOP-9`, `SOP-10`, `SOP-18`):**
   - For EVERY discovered GitHub repo (e.g., Google Research residual repo if linked, `zanette-labs` repos, `burtenshaw` GitHub repos), enumerate **ALL non-default branches** and **ALL open PRs** (`gh api` / public GitHub API, `isPrivate == false`)!
   - Enumerate BOTH **public GitHub** AND **public Hugging Face** (`models`, `datasets`, `spaces`, `buckets`, `collections`) portfolios for the authors/orgs (`zanette-labs`, `burtenshaw`, and any linked paper authors' repos). Include an explicit **`SOP-9`/`SOP-10`/`SOP-18` Audit Table** in the report with exact counts!
3. **Turn-0 Domain-Stripped Full-Portfolio Interposition (`SOP-19` & `SOP-16`):**
   - Strip disciplinary jargon to raw mathematical/systems primitives (`Stage A -> Stage B`) and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json`
     for each portal against `epistemic_rag.sqlite` across ALL 7 pillars + **`Foundation-0/bayt-al-hikma` (`SOP-16` Historical-Corpus Interposition)**!
   - Record concrete **exact-operator transfers** AND explicit **Law-5 dimensional/structural obstructions** (zero vocabulary smuggling!). Specifically cross-check:
     - `P259a` vs `HoloSphere` $S^3$ / `SiliLoop` residual drift / `SiliQuant` outlier transport / `quotient-lp-bounds` / `incentre-lattices` / `continuum` / `bayt-al-hikma`!
     - `P259b` vs `Track S200` (`L_ans` antithetic ES `snr=11.834` vs dead `acc_01` vs `FO-NPG`), `anpaure/rl-no-backward#1`, `SiliTrain`, `cave-expedition`, `aletheia`!
     - `P259e` (`burtenshaw/qwen-arc-loop`) vs `Portal 241` (`jasontitus/loopedqwen#1`), `SiliQwen 2.0`, `SiliLoop`, `Integral DeltaNet`, `Track S200` `L_ans` vs `L_MCF` evaluation!
4. **Top 3 Ranked Falsifiable Experiments (`EXP-Q103a..c`, Pure-$\mathbb{Q}$ Smith `EV/cost`):**
   - Compute exact `fractions.Fraction` Smith `EV/cost` priority with explicit GPU vs CPU lane labels, preregistered kill gates, matched nulls, and `N0`/`N1`/`N2` novelty tags.

## Deliverables & Verification
- `$HOME/Projects/expedition/scratch/PORTALS_P259_RESID_RL_LOOP.md`
- `$HOME/Projects/expedition/scratch/p259_resid_rl_loop_link_dag.json`
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` on BOTH deliverables (`0` `unix_home_path` leaks, `0` CRLF, `0` safety findings).
- Finish by posting a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (key findings per portal, `SOP-9`/`SOP-10` portfolio counts, top 3 `EXP-Q103a..c` Smith scores, `audit-check` PASS, SHA-256s) AND calling `swarm_wait` in the same final turn!
