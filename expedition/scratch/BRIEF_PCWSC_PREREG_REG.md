# Worker Brief: `pcwsc-prereg-reg` (Scientific Preregistration, Turn-0 Interposition & Repo Registration)

**Mission:** Formally map, preregister, interpose, and register the flagship scientific experiment **`EXP-PC-WSC-V1` (*Proof-Carrying Weight-Space Compilation: Braiding Nullspace-Projected Sparse-Gate Whitening with Zero-Extra-Bit Feistel-Hadamard Quantization and Machine-Checked Lean 4.36.0 Certificates*)** following the full rigor of the scientific method and Aletheia SOPs (`SOP-7`, `SOP-9`, `SOP-11b`, `SOP-12`, `SOP-14`, `SOP-15`, `SOP-16`, `SOP-19`, `SOP-22b`, `SOP-24`).

**Read Profiles First (Bounded):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (<=120L slices)
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (MANDATORY for all external/repo-facing prose!)

**Hard Hygiene & Guardrails:**
- NEVER run unbounded `grep -R` over `$HOME/Projects`, `expedition`, or `/tmp`. Use `rg` on narrow subdirectories only.
- NEVER read or print `chabi/*` or `credentials.toml`.
- NEVER push or open public issues on `isPrivate == false` repos without blinded audit `PASS` (`SOP-11b`, `SOP-14`, `SOP-15`).
- If the chosen canonical repo IS **private (`isPrivate == true`)**, you MAY register the preregistration doc on a clean branch/PR or open/update the repo's Breakthrough Tracker issue tagged `[PRE-AUDIT / TEAM-OPEN]` ONLY AFTER passing fast hygiene (`audit-check PASS`, `0` secrets, `0` `/home/` paths, `0` internal IDs in external prose, `apros` pass).
- If the chosen canonical repo is **public (`isPrivate == false`)**, DO NOT push or open an issue yet — stage the complete `apros`-vetted registration bundle + exact `gh` commands in `$HOME/Projects/expedition/studies/pc-wsc-v1/repo_registration_stage/` and mark `READY_FOR_BLINDED_AUDIT_BEFORE_PUBLIC_REG`.

## Deliverables (Execute All Steps Cleanly)

### 1. Full Org Repo Audit & Dedicated Repo Creation (`SOP-9`, `SOP-11b`, `SOP-14`, `SOP-15`)
PI guidance: **"it should be its own repo probably, unless there is something already fitting it in foundation-0 or moissanite-labs orgs."**
- Enumerate ALL existing repos in BOTH orgs via:
  - `gh repo list Foundation-0 --limit 100 --json name,isPrivate,description,url`
  - `gh repo list Moissanite-Labs --limit 100 --json name,isPrivate,description,url`
- Evaluate whether ANY existing repo in `Foundation-0` or `Moissanite-Labs` is already a dedicated fit for **Proof-Carrying Weight-Space Compilation** (not just quantization-only like `siliquant`, training-only like `silitrain`, or top-level manifest `silistack`).
- **Decision rule:**
  - If an existing repo is already an exact dedicated fit: register there (`isPrivate==true` -> branch `exp/pc-wsc-v1` + Breakthrough Tracker issue tagged `[PRE-AUDIT / TEAM-OPEN]`; `isPrivate==false` -> stage locally until blinded audit `PASS`).
  - **Otherwise (expected):** create a dedicated new **PRIVATE** repo **`Moissanite-Labs/pc-wsc`** (`--private`, description: `"Proof-Carrying Weight-Space Compiler: machine-checked Lean 4 algebraic weight edits, zero-extra-bit quantization, and spectral invariance."`) — or under `Foundation-0/pc-wsc` ONLY if the org audit shows `Foundation-0` already hosts the formal-compiler family. Clone it to `$HOME/Projects/pc-wsc`.
  - Initialize cleanly with:
    - `LICENSE` (Apache-2.0)
    - `README.md` (MANDATORY `apros` pass per `SOP-24`, zero internal IDs/host paths, tagged `[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`)
    - `docs/experiments/pc-wsc-v1/RESEARCH_PROTOCOL.md` (clean `apros`-vetted preregistration protocol + SHA-256 lock, zero internal IDs!)
    - `docs/experiments/pc-wsc-v1/prereg_pcwsc_v1.json` (canonical machine-readable preregistration + kill gates)
    - `.gitignore` (blocking `.lake/`, `__pycache__/`, `*.safetensors`, `*.bin`, `*.pt`, `*.gguf`, `*.slqw`, `*.npy`, `*.npz`, `*.pkl`, ELF binaries)
    - Check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` per `SOP-14` before adding any workflow.
  - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/pc-wsc" --safety-scan --include-host-hygiene` -> MUST PASS (`0` leaks/secrets/host paths/internal IDs)!
  - Push `main` (`isPrivate==true`, `[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`) AND open **Issue #1: Breakthrough Tracker (`SOP-15`)** registering the preregistered protocol, exact hypotheses `H1..H4`, kill gates `KG-1..KG-6`, and SHA-256 hash!

### 2. Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`)
Strip domain labels (`Stage A`) to raw mathematical primitives:
`orthogonal-nullspace projection, sparse causal coordinate mask, spectral covariance whitening, block Walsh-Hadamard isotropization, Gram-weighted error feedback, bijective Feistel bit-packing, analytic prune-vs-quantize distortion crossover, compositional rational error certificate`
- Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Proof-Carrying Weight-Space Compilation (PC-WSC v1)" --text "<stripped primitives>" --json` and save full output to `$HOME/Projects/expedition/studies/pc-wsc-v1/interposition_turn0.json` (never inline >40L!).
- Cross against `Foundation-0/bayt-al-hikma` (`SOP-16`) for exact-operator historical heritage (zero vocabulary smuggling, `OWN_TERMS_FIRST`).

### 3. Full Scientific-Method Preregistration (`studies/pc-wsc-v1/`)
Create TWO synchronized files BEFORE any Tier-2 empirical results exist (true scientific preregistration!):
- `$HOME/Projects/expedition/studies/pc-wsc-v1/PREREG_PCWSC_V1.md`
- `$HOME/Projects/expedition/studies/pc-wsc-v1/prereg_pcwsc_v1.json` (strict canonical JSON, sorted keys, no NaN/Inf)

Include EVERY rigorous element of the scientific method:
1. **Observation & Empirical Motivating Anomaly:**
   - `83.33%` failure disjointness between `Gemma-4-31B` Wave-1 (`3/37`, `27.03%` trunc) & Wave-2 `ckpt-256` (`4/37`, `2.70%` trunc) + `neg_kl_max +123%` post-step-256 instability.
   - `UnanchoredSum-SVD` leaking `60.27%` (`39.73%` retention) vs `OrthNull-SVD` (`100%` retention, exact `0` $\mathbb{Q}$-drift).
   - Representation collapse (`PR = 3.02–3.05`, `Margin@10 < 0`) recovered by whitening `W_white` (`PR -> 64`, `Margin@10 -> +0.119`).
   - Zero-extra-bit `D1_no_diag` (`Had.16.3 + ActGram-EF + Feistel`, `BLINDED_PASS 0|0`, `+7.15 dB` at 2-bit, `1.012x` C11) + `B1` analytic prune-vs-Feistel crossover $\rho^*$ (`91/91` experts `0 -> +5.435 dB`).
2. **Primary & Secondary Falsifiable Hypotheses (`H1`–`H4`) + Explicit Null Hypotheses (`H0_1`–`H0_4`):**
   - **`H1` (Joint Bit-Budget Dominance):** Under identical total `effective_bpw` (counting EVERY metadata bit), the full braided compiler `W_compiled = Q_{Feistel+Had16.3}^{rho*}(W_base + P_null(M_g ⊙ ΔW) W_white)` strictly outperforms naive sequential edit + PTQ on joint `(benign_drift, target_gain, quant_SNR/PPL)` across `>= 10` out-of-sample seeds AND real `SmolLM2-360M` held-out splits.
   - **`H2` (Destructive-Interference Cancellation `DI-1` — Whitening vs PTQ):** Standalone spectral whitening `W_white` *amplifies* quantization noise under unweighted RTN/Feistel (predicted degradation on low-bit PPL/SNR), whereas `Had.16.3 + ActGram-EF` cancels this destructive interference (`>= +2.0 dB` synthetic / `>= 5%` PPL recovery vs `White + RTN`).
   - **`H3` (Post-Quantization Nullspace Leakage Suppression `DI-2`):** Unweighted 2–3 bit quantization after an exact nullspace edit injects benign-subspace leakage ($\|\epsilon_Q X_{\text{benign}}\| > 0$). Weighting `ActGram-EF` by $G_{\text{benign}}$ cuts post-quantization benign output drift by **`>= 2.0x`** (and `>= 1.5x` on real `SmolLM2-360M` layers) vs unweighted Feistel/RTN at equal `effective_bpw`.
   - **`H4` (Non-Vacuous Machine-Checked Certificate Tightness):** The Lean `4.36.0` Pure-`Init` certificate (`leanchecker --fresh RC=0`, `0` sorry/admit, literal `[]` axioms) proves an exact rational upper bound $B_{\text{cert}}$ on post-compilation benign drift + distortion that holds on **`100%`** of compiled layers with median slack $B_{\text{cert}} / E_{\text{emp}} \le 3.0\times$ (falsifying vacuous loose bounds).
3. **Controlled $2^3 + \text{Nulls}$ Factorial Ablation Matrix (9 Arms):**
   - `A0`: Base unedited FP32/BF16 anchor
   - `A1`: Naive edit (`UnanchoredSum-SVD` + dense ΔW) + FP32
   - `A2`: Algebraic edit only (`P_null(M_g ⊙ ΔW)`) + FP32
   - `A3`: Algebraic edit + whitening (`W_white`) + FP32
   - `A4`: Naive sequential (`A3` + unweighted RTN/Feistel) — tests `DI-1` & `DI-2`!
   - `A5`: Matched-Null 1 (random orthogonal rotation instead of `Had.16.3`, equal `bpw`)
   - `A6`: Matched-Null 2 (random sparsity mask instead of causal `M_g`, equal sparsity)
   - `A7`: `PC-WSC` without `G_benign`-weighted `ActGram-EF` (isolates `H3`)
   - `A8`: **Full `PC-WSC v1` Braid** (`P_null(M_g ⊙ ΔW) · W_white` + `Had.16.3` + `G_benign`-weighted `ActGram-EF` + LUT-free `Feistel` + $\rho^*$ crossover + Lean `4.36.0` cert)
4. **Tiered Experimental Ladder (Zero Circularity):**
   - **Tier 0:** Exact-$\mathbb{Q}$ (`fractions.Fraction`) + Pure-`Init` Lean `4.36.0` (`leanchecker --fresh RC=0`) compositional proof (`PCWSCCompositionCert.lean`).
   - **Tier 1:** Multi-seed controlled synthetic benchmark (`12` held-out seeds, disjoint calibration vs evaluation matrices, R1–R5 adversarial controls including `> 10` planted-fault mutant checks).
   - **Tier 2a (Real Weights, Local Offline):** `HuggingFaceTB/SmolLM2-360M` (`local_files_only=True`, strict disjoint calibration vs held-out evaluation text, real activation Gram matrices, real PPL + benign drift + `PR` + `Margin@10` + emitted verifiable `.pcwsc` + `cert.lean` bundle).
   - **Tier 2b (Edge Scale-Up, K-06 Guarded):** `Qwen/Qwen2.5-1.5B-Instruct` & `google/gemma-4-E2B-it` (`local_files_only=True`).
   - **Tier 3 (Frontier Optional, PI-Gated):** Live `Gemma-4-31B` `OrthNull-SVD` W1+`ckpt-256` merge on HALO (`~$1.35`).
5. **Pre-Registered Kill Gates (`KG-1..KG-6`):**
   - `KG-1`: Any uncounted metadata bit (`effective_bpw > nominal_bpw`) -> HARD FAIL.
   - `KG-2`: `A8` fails to beat `A4` (naive sequential) on benign drift by `>= 1.5x` on Tier-2a real weights OR `>= 2.0x` on Tier-1 -> KILL `H3` (`FALSIFIED`).
   - `KG-3`: `A8` degrades vs `A7` or `A3` on whitening-induced noise without `Had.16.3` rescue -> log `DI-1` destructive interference & drop `W_white` from quantized branch (`SOP-22b`).
   - `KG-4`: `A8` fails to beat matched nulls `A5`/`A6` with `p < 0.01` (exact permutation / Wilcoxon across 12 seeds) -> `FALSIFIED`.
   - `KG-5`: Any Lean `leanchecker --fresh` failure, non-`[]` axioms, `sorry`/`admit`, or `1` single compiled layer violating `B_cert` -> HARD FAIL.
   - `KG-6`: Any `3x -I` non-determinism, non-zero stderr, R5 missed mutant, or `audit-check` hygiene leak -> HARD FAIL.
6. **Law-4 Novelty & Scope Accounting:** Default `N0` until full-text prior-art audit against `SmoothQuant`/`QuaRot`/`SpinQuant`/`GPTQ`/`Task Arithmetic`/`TIES`/`DARE`/`Chantless`/`uzu`/`latent-merger`/`deleting-weights`; exact oracle tags (`exact` / `sampled` / `anchor`) per tier.

### 4. Register in Ledgers & Target Repo
- Compute SHA-256 of `PREREG_PCWSC_V1.md` and `prereg_pcwsc_v1.json`.
- Append `EXP-PC-WSC-V1` to:
  1. `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`
  2. `$HOME/Projects/expedition/cartography/frontier_portals.md`
  3. `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md`
  4. `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (timestamped Preregistration Amendment + SHA-256 per `SOP-12`)
- Draft an **`apros`-crafted (`SOP-24`, zero internal IDs/host paths!)** external registration document (`RESEARCH_PROTOCOL.md`) and Breakthrough Tracker issue body (`ISSUE_PCWSC_V1.md`).
- Execute the Section 1 decision cleanly:
  - If creating the dedicated **private** repo (`Moissanite-Labs/pc-wsc`, or `Foundation-0/pc-wsc`), verify `isPrivate == true`, run `$HOME/.local/bin/aletheia audit-check` (`0` leaks/secrets/host paths/internal IDs), push `main` (`[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`), and open Issue #1 Breakthrough Tracker (`SOP-15`)!
  - If registering into an existing repo: `isPrivate == true` -> push dedicated branch `exp/pc-wsc-v1` (`[PRE-AUDIT / TEAM-OPEN]`) + Breakthrough Tracker issue; `isPrivate == false` -> stage cleanly in `$HOME/Projects/expedition/studies/pc-wsc-v1/repo_registration_stage/` (`audit-check PASS`, `0` public pushes/issues until blinded audit passes!).
- Run `$HOME/.local/bin/aletheia diagnose` on `frontier_portals.md` + `AUDIT_LOG.md` to confirm `HEALTHY 100.0`.
- Save concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V1_PREREG_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, target repo + visibility + registration status (branch/issue URL or staged path), `PREREG` SHA-256, `diagnose` score, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
