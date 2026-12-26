# Brief: `portals-539-548-deep-converge` — Exhaustive Deep Excavation & Joint Convergence of Portals `P539..P548` (With Each Other + All Past Work) (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md`
- **STRICT `H4` (`0` Claude):** Covers quantization, inference, RL, weight-space, and architecture portals (`Theta`, `Ark`, `Nemotron-Cascade`, `EMS`, `siliquant`, `HALO`). NEVER invoke Claude.
- **PI Data-Retention Policy (`#7283`/`#7285`):** Data retention is ON everywhere — ZERO pre-CLI research-text scrubbing! Path-skip ONLY live credential files (`chabi/*`, `.env`, SSH keys), private White Circle competition code/trajectories (`wc-opti`, `wc-spec`, `wc-showcase`, `halo-private`), and Meta `HOLD_PRIVATE_TOS` `0600` raw outputs (`meta_sam31*`).
- **Host Safety (`K-06`):** ZERO local GPU/multi-GB weight loads. Wrap external `opencode` runs with `host_resource_guard.py --pool ext-cli --min-mem-gib 1`, delete any large temp bundle after use, `PYCACHE=0`.
- **Laws 1–5 + `SOP-16`/`19`/`22`/`22b`/`25` (ZERO SKIMMING, ZERO VOCABULARY SMUGGLING):**
  - The PI explicitly flagged that the Dec-8 portal waves (`P539..P548`) felt skimmed over rather than deeply utilized and converged with EACH OTHER and PAST WORK.
  - Every single portal (`10/10` groups) MUST be re-entered at `T^0` primary source level (NOT just reading 2-line scout bullet summaries!).
  - Every claimed cross-portal or portal×past-work convergence MUST pass the **4-Step Bare-Form Transfer Test** (`Stage A` label-strip -> `Stage B` bare exact operator -> `1` unchanged transfer check -> exact PASS/FAIL + minimal obstruction if FAIL) AND be verified by an **independent clean-room zero-float exact-$\mathbb{Z}/\mathbb{Q}$ Python oracle** (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` floats, `0` bare `assert`s). Also run `destructive-interference` checks (`SOP-22b`) — kill any braid that clashes!

## The 10 Portal Groups That MUST ALL Be Deeply Utilized (Zero Omissions!)
1. **`P539`** — `arXiv:2611.01833v1` (Akhmedov App A exact-$\mathbb{Z}$ SNF `[m, m]` + full main paper operators, not just App A!)
2. **`P540`** — `jxmorris12` gist (`e46b73b75415f98a3e25c435a5d6f8d8`) — full text, concrete architecture/memory/latch/retrieval mechanisms
3. **`P541`** — `weightspacelabs.ai/theta/` + `github.com/weightspacelabs/theta` + `studies/theta-shell-probe/FINDINGS.md` (`S^{127}` shell, `bf16` cancellation, `LAPEStore`, weight-space hypernetwork/manifold)
4. **`P542`** — `generalised.si/research` (`GSI-R-0019..0025`, `CW(120r,100)` circulant/negacyclic weighing matrices, orthogonal designs, & the 5 Apache-2.0 Lean repos audited in `studies/expedition-generalised-si-weighing-rotations/DEC08_GSI_LEAN_AUDIT.md`)
5. **`P543`** — `LeanPDE` (`leandojo.org/leanpde.html`: `BlowupZoo`, `PDEAtlas`, `SymLean`, `FloatLib`, plus `@Robertboy18`'s `MojoProof`/`CertiLean` — ALL pinned to `lean4:v4.36.0` matching our 23 local toolchains!)
6. **`P544`** — `EMS` (`energy-based-model.github.io/ems/`, Energy-Based Model Sampling, HMC/Langevin/annealed energy landscapes + `samplers.py`)
7. **`P545`** — `PRH Debates` (`sophielwang.com/prh-debates.pdf` + `arXiv:2611.16182` hard-whitening `2k=4`, Platonic Representation Hypothesis mathematical arguments & counterexamples)
8. **`P546`** — `arXiv:2612.06276v1` + `goombalab/ark` + `ark-part1` blog + `arXiv:2504.18574v2` (G&A `<=2%` global heads + Ark sparse/recurrent KV routing)
9. **`P547`** — Stepanov GRH & `alpo.ge/statements_only.tar.gz` (**ALL `41` Lean statements**: `abc`, effective Roth, effective Mordell, Vojta, effective Zilber–Pink, absolute shtuki, ERH/Artin/Dedekind, Skolem decidability + `lsernau/grh-lean` Nov proof)
10. **`P548`** — `arXiv:2512.13607` + `nvidia/nemotron-cascade` & `nemotron-cascade-2` (`30B-A3B`, cascaded RL, §4.6.2 advantage inversion, stage-wise distillation/verification)

## Execution Protocol
### Phase 1 — Re-Enter Primary `T^0` Sources & Build Exact `OPERATOR_CARD_V1` for All 10 Groups
- Read existing raw scratch reports (`PORTAL_SCOUT_DEC08_REPORT.md`, `PORTALS_DEC08_BATCHA_REPORT.md`, `PORTALS_DEC08_BATCHB_REPORT.md`, `PORTAL_STEPANOV_GRH_DEC08_REPORT.md`, `DEC08_GSI_LEAN_AUDIT.md`, `studies/theta-shell-probe/FINDINGS.md`) AND re-fetch / inspect primary `T^0` artifacts locally or publicly where the scouts skimmed (especially: ALL `41` statements inside `statements_only.tar.gz`, `PRH Debates` PDF + `2611.16182` equations, `LeanPDE` `SymLean`/`FloatLib`/`BlowupZoo` exact modules, `GSI` `CW(120r,100)` algebraic constructions, `EMS` energy/sampler equations, `Ark` + `2504.18574v2` routing/head operators, `Akhmedov 2611.01833v1` main theorem operators, `jxmorris12` gist full text, `2512.13607` cascade/clipping operators).
- Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py` AND `tools/caelis_interpose.py` (where applicable) across all 7 pillars + `Bayt al-Hikma` (`SOP-16`) so every single one of the 10 portal groups gets full Turn-0 domain-stripped RAG + spherical Gram interposition!

### Phase 2 — Joint 1.5M–1.9M Token Deep Convergence Pass via `opencode/subq-savant-1.4-free#low` (`$0`)
- Assemble a clean temporary bundle (`<= 1.9M` real BPE tokens — stay strictly in `#low`'s proven `97.1%`-citation sweet spot!) containing:
  - ALL 10 portal groups' `T^0` primary texts/operators (including all `41` `statements_only.tar.gz` Lean files, GSI Lean definitions, `PRH` / `Ark` / `EMS` / `Nemotron-Cascade` / `LeanPDE` / `Theta` / `Akhmedov` / `jxmorris12` full extracted derivations), PLUS
  - Our past-work anchor files: `crystals/coordinator_crystal.md`, `PI_IDEAS_LEDGER.md` (`LPI-01..LPI-12`, `HWI-*`), `CONVERGENCE_WEAVES.md`, `UNLOCK_FRONTIER.md`, `Bayt al-Hikma` key operator index (`SOP-16`), and key past pillar receipts (`SiliQuant`/`PC-WSC`/`S220-S222`, `Caelis`/`NeDO`/`HoloSphere`, `math0`/`incentre-lattices`/`quotient-lp`/`point-charges`, `OptiFab`, `Aletheia`/`S105`, `EXP-SGQ4`).
- Prompt `opencode/subq-savant-1.4-free#low` (remember: `#low` avoids the `1800s` default CoT wall!) to execute a **non-skimming exhaustive convergence** across:
  1. **Pairwise & Triple Intra-Wave Braids (`P539..P548` × `P539..P548`)** — explicitly hunt for exact algebraic/geometric/information-theoretic maps connecting pairs/triples across the 10 portals (e.g., `GSI CW(120r,100)` × `Theta Q_4/S^{127}` × `PRH 2k=4 whitening`; `LeanPDE FloatLib` × `Theta bf16 cancellation`; `EMS` × `Nemotron-Cascade §4.6.2` × `jxmorris12`; `Ark/2504.18574v2` × `PRH` × `Theta`; `Stepanov 41 statements` × `Akhmedov SNF` × `LeanPDE SymLean`), AND explicitly surface **destructive interferences** (where naive braiding FAILS!).
  2. **Wave × Past-Work & Living PI Threads (`LPI-01..LPI-12`, `HWI-00.2..645.1`, 7 Pillars, `Bayt al-Hikma`)** — explicitly test high-value seams including:
     - `P542 (GSI weighing/orthogonal designs)` + `P539 (SNF)` × `siliquant` (`hA16BG128`, `E_8`, `[H_8,D]!=0`) + `incentre-lattices` + `S105` Gabidulin
     - `P543 (LeanPDE v4.36.0 FloatLib/SymLean/BlowupZoo/CertiLean)` × `continuum`/`optifab`/`NeDO` PDEs + `Theta bf16` + `siliquant` exact rounding
     - `P546 (Ark + 2504.18574v2 <=2% global heads)` × `S220/S222` Linear-RoPE `0-bpw` `k_bias` 2-bit KV cache + `HWI-644` brain+heart dual-centre + `SubQ` SSA
     - `P545 (PRH Debates hard-whitening 2k=4)` × `Caelis` $SO(d)$ 3-body Gram cone + `HWI-340.1` `Qwen->Gemma` gauge transform + `HWI-204.1` latent core
     - `P544 (EMS)` + `P548 (Nemotron-Cascade §4.6.2)` × `EXP-SGQ4-V2C` + `HWI-380` dense verifier critique + `HWI-608.3` $\Delta^3$ jerk smoothing + `PC-WSC` Wishart landscape
     - `P547 (ALL 41 Stepanov/Vojta/abc/Mordell/Zilber-Pink/shtuki statements)` × `B5` (Stepanov/Mozart/$\mathbb{F}_2[x]$) + `Bayt al-Hikma` (`SOP-16`) + `quotient-lp` + `point-charges`
  3. **Concrete Executable Next-Wave Unlocks (`U-1..U-5`, `SOP-22`)** ranked by exact $\mathbb{Q}$ Smith `EV/cost`, with concrete falsifiable kill gates!
- Delete temp bundle immediately after pass finishes.

### Phase 3 — Clean-Room Exact-$\mathbb{Z}/\mathbb{Q}$ Oracle Adjudication (`Law 3` & `Law 4`)
- NEVER trust a single peer's algebra blindly (remember `subq-4m-weaver` caught 6 algebraic slips!).
- Write a clean-room zero-float exact-$\mathbb{Z}/\mathbb{Q}$ verification script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/verify_portals_539_548_converge_dec08.py` testing EVERY surviving intra-wave braid, wave×past-work transfer, exact obstruction, and destructive-interference counterexample!
- Run `3x -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact `CERT_SHA256`, `0` floats, `0` bare `assert`s) writing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTALS_539_548_CONVERGE_CERT.json`.
- Honestly classify every candidate as `VERIFIED_EXACT_TRANSFER`, `VERIFIED_OBSTRUCTION_OR_DESTRUCTIVE_INTERFERENCE`, `EMPIRICAL_STAGE1_READY` (with exact preregistered kill gate & $\mathbb{Q}$ `EV/cost`), or `FALSIFIED_OR_METAPHOR_KILLED`.

## Deliverables & Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTALS_539_548_DEEP_CONVERGE_DEC08.md` with:
  - Top `<=35L` Executive Summary (10/10 portal coverage audit, top verified intra-wave braids, top verified wave×past-work braids, top refuted/destructive-interference kills, and Top-5 Ready-to-Execute Unlocks ranked by $\mathbb{Q}$ `EV/cost`).
  - Complete `10/10` Portal `OPERATOR_CARD_V1` table (zero skimmed entries!).
  - Full Intra-Wave (`P539..P548` × `P539..P548`) & Wave × Past-Work (`7` Pillars + `Bayt al-Hikma` + `LPI`/`HWI`) convergence matrices with exact `file:line` / theorem anchors and oracle pass/fail status.
- Run `aletheia audit-check --safety-scan --strict-ancestors` on all outputs (`0` leaks/paths, `PYCACHE=0`).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, cert SHA, counts of verified braids/obstructions/kills, and Top-3 ready-to-launch unlocks) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
