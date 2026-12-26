# Brief: Full Portal Excavation, Why-Peel & Cross-Domain Convergence — OffPolicy Inc. (`ai-in-neuro` & `sysneurobench`) (`LPI-319`)

**Target Worker:** `@definition-root` (Gemini 4 Neon XHigh)
**Priority:** HIGH — Deep PI Portal Excavation (`SOP-1/9/10/18/19/22b/27`).
**Portals:**
1. `https://offpolicyinc.com/work/ai-in-neuro/`
2. `https://github.com/offpolicyinc/sysneurobench`
**Output Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/`

## 1. Full Portal, Branch, PR, Nested-Link & Author-Graph Excavation (`SOP-9/10/18`)
1. **Fetch & read the full essay** at `https://offpolicyinc.com/work/ai-in-neuro/` (use curl/python read or `search_web` — inspect full text, NOT a skim! Follow key outbound links `depth 1 -> 2` cleanly, saving link DAG to `outbound_links_dag.md`; respect public-only / zero CAPTCHA bypass).
2. **Excavate `https://github.com/offpolicyinc/sysneurobench` thoroughly:**
   - Clone or query via `gh api` / `git clone --depth=50` into `/tmp/portal_sysneurobench` (delete `/tmp/portal_sysneurobench` after analysis!).
   - Enumerate **ALL branches** (not just `main`!), **ALL open & closed PRs**, **ALL issues**, **commit history / methodology**, harness code, benchmark tasks, grading/evaluation scripts, prompts, scaffolds, and result logs!
3. **Author-Graph Expansion (`SOP-10`):**
   - Enumerate ALL public repos (`isPrivate == false`) under GitHub org `offpolicyinc` AND the primary author(s) of `ai-in-neuro` / `sysneurobench` — scan for adjacent benchmarks, agent harnesses, tooling, or sibling essays!

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`) & SOP-27 Why-Peel
1. **Strip domain nouns (`Stage A -> B`)** from BOTH:
   - **(I) The Author's Process / Harness / Verification Methodology** (how they build evals, design agent loops, isolate failure modes, guard against reward hacking / benchmark shortcuts / leakage, measure neuro-science/code/research progress), AND
   - **(II) The Author's Empirical Findings & Neuro-AI Technical Mechanisms** (what succeeded, what failed, where frontier models hit walls, neural/systems-neuroscience mathematical structures, dimensionality/dynamics/latent inference/decoding/control).
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "OffPolicy ai-in-neuro + sysneurobench" --text ... --json` (and `caelis_interpose.py` if helpful) against `epistemic_rag.sqlite` across our 7 pillars!
3. **Apply SOP-27 Recursive "Why?" Peeling (T1–T4 False-Bedrock Sieve)** to the portal's central findings & bottlenecks:
   - *Why* do frontier AI systems fail where they fail on `sysneurobench` / systems neuroscience?
   - Separate T1 (harness/tool/context/eval friction) vs T2 (representation/inductive-bias/causal-inference/experimental-design wall) vs T3/T4 bedrock!

## 3. Rigorous 4-Step Bare-Form Convergence Analysis (ZERO Lexical Smuggling! — Law 5)
Map concrete, falsifiable convergences (with `file:line` on BOTH sides + exact transferable check/proof/code, plus an explicit **Metaphor Kills** section rejecting superficial analogies!) across:
1. **Our ML Work:**
   - **Strike 1/1b (Streaming Ridge / Sqrt-RLS Fast Weights & RoPE/decay whitening)**
   - **Strike 2 (Act 5/6 `weft` Confound Control & `PY-Gauge`)**
   - **Strike 3/3b (Answer-Directed Bayes `+91.21 pp` nuisance-domination trap, Packed `S_5` non-abelian scan, `S_5 ⊄ SO(4)` chirality + barren-plateau double wall, Monotone Equilibrium on cyclic 2-CNF)**
   - **Continuous Answer-Directed Schur-EIG (`SEIG-1..5`)** (e.g., active neural-recording / perturbation experimental design vs nuisance neural variance!!)
   - **`transverse-interp` (live weight-cloud activation geometry & causal steering)**, **`SiliQuant`**, and **`Moissanite-Labs/kernels`**!
2. **Our Research, Proof & Agent Systems (`Aletheia` & `Verge`):**
   - Compare `offpolicyinc`'s **benchmark/harness/grading/failure-mode architecture** directly against **Aletheia** (`SOP-1..29`, planted-fault testing, 3-mode R4 parity, blinded reviews, `kaizen_mechanical_sync.py` + `kaizen-ephemeral`, Auto-SOP27) and **Verge** (experiment routing, hypothesis falsification, active experimental design)!
   - Identify **3–5 concrete upgrades** we can steal/adapt into **Aletheia / Verge** (and any concrete verified capabilities from our stack — e.g., Answer-Directed Schur-EIG or PSD correlation completion or exact verification gates — that directly address open problems in `sysneurobench` / `ai-in-neuro`!).

## 4. Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/OFFPOLICY_SYSNEUROBENCH_CONVERGENCE.md` (full treatise: excavation receipt + author graph + branch/PR audit + Why-Peel + 4-step bare-form convergences for ML AND Aletheia/Verge + metaphor kills + top 5 actionable transfers).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/SUMMARY_OFFPOLICY_PORTAL.md` (`<=25L` exec brief).
3. Also append a concise portal entry to `cartography/frontier_portals.md` (or provide exact 10-line block for coordinator/ledger sync — do NOT clutter main repo; keep clean!).
4. Post `<=10L` (`<=1,800 B`) `[done]` to `@coordinator` with SHA-256s + top 3 ML convergences + top 3 Aletheia/Verge convergences, then call `swarm_wait`.
