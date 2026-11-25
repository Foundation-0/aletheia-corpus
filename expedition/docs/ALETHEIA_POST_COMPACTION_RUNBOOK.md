# Aletheia Method — Mandatory Post-Compaction & Post-Restart Runbook

**Trigger:** Execute this 5-step re-grounding protocol **immediately after EVERY `/compact`, context truncation, or session restart** before launching new tracks, writing reports, or opening PRs. Context compaction preserves summaries but risks silent drift back into generic engineering habits (`CS-01` static-map trap, `CS-03` language smuggling, `CS-13` citation-trail search, `CS-14` one-sided verifier).

---

## Step 1 — Re-Load The Aletheia Method Ground Truth (Never Rely on Summary Memory)
1. Re-read:
   - The `aletheia-research` plugin skill file (`skills/aletheia-research/SKILL.md`)
   - The `aletheia-research` quick reference (`skills/aletheia-research/references/QUICK_REFERENCE.md`)
2. Re-verify active enforcement of all **5 Laws**, **`OWN_TERMS_FIRST`**, **Law 2b Transformational Steelman**, **`R1–R7`**, and **Cave-Shadow checks `CS-01..CS-14`**:
   - **Law 1 (Active Portal-Keeper Loop — anti-`CS-01`):** Update `cartography/frontier_portals.md` whenever any probe hits an anomaly, coincidence, counterexample, or sharpness wall — never park cartography after Round 1.
   - **Law 2 (Steelman Before Falsifying — anti-`CS-02` / `CS-14`):** Separate prototype friction from core mathematical/scientific structure; test the strongest repaired version before closing any inquiry.
   - **Law 3 (Adversarial Tomography $\mathcal{G}_{\mathrm{obs}}$ — anti-`CS-04` / `CS-05` / `CS-12`):** Zero-shared-code exact oracles (`int`/`Fraction`/`isqrt`/exact `SymPy`/Lean), 4-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`), `100%` live `aletheia v2.0.0 mutate --max-mutants 0`, `100%` AST `BoolOp`, `41/41` `S19c` Zone-B fuzzer (including `S21F-BUG-01..03`: `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` `S_ISREG` + capped `os.read` for `st_size==0` pseudofiles like `/proc/kallsyms`, `OSError` wrap for `chmod 000`, strict input container checks), and dual-continent verification (`@verifier`/`@verifier-2` + East-Asia `opencode-go/deepseek-v4.1-flash`).
   - **Law 4 (Honest Novelty & Scope — anti-`CS-07` / `CS-13`):** Default every finding to `N0`; perform live mechanism-first prior-art search across at least two neighboring fields before claiming `N1`/`N2`; tag unexecuted hardware/proof assistants honestly (`unexecuted_metal_source`, `uncompiled_source`); log every intermediate `FALSIFIED` and `PARTIAL/FRAGILE` audit permanently in `verification/AUDIT_LOG.md`.
   - **Law 5 (Exact-Operator Cross-Pollination — anti-`CS-03` / `CS-11`):** Strip disciplinary nouns and base-10/coordinate numerology (*Stage A*), distill coordinate-/unit-/radix-free exact invariants (*Stage B*), and state explicit obstructions wherever two domains do **not** commute (e.g., Borromean Abelian-vs-non-Abelian helicity obstruction).

## Step 2 — Re-Sync Persistent Local Documentation
1. Read `EXPEDITION_LIVING_LEDGER.md`, tail of `cartography/frontier_portals.md`, and tail of `verification/AUDIT_LOG.md`.
2. Update `EXPEDITION_LIVING_LEDGER.md` and `cartography/frontier_portals.md` after every milestone, new wave, shipped PR, or newly discovered obstruction so no knowledge exists solely in transient chat context.
3. Log pre-registered predictions in `verification/AUDIT_LOG.md` before executing new empirical/computational tests whenever applicable.

## Step 3 — Immediate-on-Suspected-Finding `Foundation-0/aletheia-corpus` Archival Sync
1. Check `Foundation-0/aletheia-corpus` live PRs (`#1` `corpus/bulk-initial-import`, `#2` `outside/pulse-check-prereg`, etc.) and compare the corpus cutoff seq/tracks against `EXPEDITION_LIVING_LEDGER.md`.
2. Trigger a staggered `@corpus-compiler` incremental update **immediately whenever a new finding, anomaly, obstruction, or candidate theorem is even suspected** (so raw reasoning traces and transcripts are saved immediately against crash/data loss), as well as at every closed track/wave:
   - Run `python3 -I -B tools/compile_aletheia_corpus.py` + `--verify-only` in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) + `sha256sum -c SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` (`0` live secrets remaining).
   - **Strict Privacy & Merge Hygiene:** NEVER include unrelated private-org data (`[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, or `private-publish/` such as `[REDACTED_SECRET:private_org_ref]`) or local secret/API-key files (`axiv.txt`, `.env*`, `*.key`, `*.secret`) in corpus pushes unless explicitly authorized; NEVER touch `outside/pulse-check/` (`PR #2`); verify `git merge-tree --write-tree RC=0` against `main` and all open PRs.

## Step 4 — Machine-Local Concurrency & Silicon Guardrail (Dedicated Exoskeleton `ahraz` — ASUS ZenBook Pro Duo `UX582HS`, Migrated `2026-11-24T11:10Z`)
- **Verified Hardware Envelope (`ahraz`, Omarchy `7.2.15-1-omarchy`):**
  - **CPU:** Intel Core i9-11900H (8C/16T @ 4.90 GHz, 24 MiB L3, full **AVX-512** incl. `avx512_vnni`/`vbmi`/`vpopcntdq`)
  - **Memory:** **`31 GiB` RAM** + **`62 GiB` swap** (`31 GiB` zram0 + `31 GiB` swapfile) | **NVMe:** `954 GiB` Samsung Btrfs (`~900 GiB` free) + `1.8 TiB` USB `ALETHEIA_DATA`
  - **GPU:** **NVIDIA GeForce RTX 3080 Laptop GPU** (`GA104M`, CC `8.6`, 48 SMs, `8 GiB` GDDR6 `356.6 GB/s` STREAM Triad, `17.15 TFLOPS` FP32, `41.29 TOPS` INT8 `dp4a`, CUDA `13.4`, `PyTorch 2.15+cu132` + `Triton 3.9.0` in `~/.venvs/aletheia-gpu`, Intel TigerLake-H iGPU driving both `eDP-1` `3840x2160` + `DP-3` `3840x1100` ScreenPad Plus -> zero desktop contention on dGPU!)
  - **Toolchains (`~/.local/bin`):** `mlos` (`Moissanite-Labs/ml-os`), `aletheia-py` (`~/.venvs/aletheia-gpu`), `lean`/`lake`/`elan` (**Lean `4.36.0` live kernel-checked!**), `rustc`/`cargo` (**Rust `1.100.0`**), `nvcc 13.4.92`, **`vibe 3.1.4`** (always pass `--model <ID>` explicitly using the verified live 4-tier catalog below!).
- **Raised Exoskeleton Concurrency Caps:**
  - **MAX `12–13` active swarm workers** (all `13` workers can run simultaneously with `> 12 GiB` RAM headroom; keep `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1` inside CPU worker tasks to avoid oversubscribing 16 logical threads).
  - **ZERO `@all` posts** on the board — `@mention` only the exact targeted workers.
  - **GPU Mutual Exclusion (Ring-0):** Wrap EVERY CUDA/PyTorch/Triton experiment in **`mlos gpu-lease --mode train`** (plus `mlos stamp-run --zone B` for provenance receipts); check `/sys/class/power_supply/AC0/online` before sustained >30s GPU sweeps (battery caps RTX 3080 TGP at `~55W` `SwPowerCap`; AC unlocks `80–110W`).
- **12-Family Multi-CLI Planetary Collaborator & Verifier Council (SOP-11 — Anti-Monoculture Mandate; User-Authorized Aggressive Deployment):**
  Never run an entire research or verification wave solely on one model family. Actively and liberally deploy across ALL 6 live CLI pathways & 12+ frontier model families (always exporting `PYTHONDONTWRITEBYTECODE=1` on read-only external CLI audits and cleaning `/home/shahid/.cache/aletheia-snaps/*` once durable verdicts are logged):
  | Channel / CLI | Verified Live Model IDs | Architecture / Family | Routed Strength & Role |
  |---|---|---|---|
  | **Native Swarm (Core)** | `gemini-4-neon-xhigh` / `gemini-4-hydrogen-xhigh` | Google Gemini 4 | Core swarm orchestration, multi-track builds, verification |
  | **Native Swarm + Claude Code** | `claude-opus-5-5-high`, `claude-sonnet-5-5-high`, `claude -p` (`2.1.332`, Opus) | Anthropic Claude 5.5 / Opus | **System design, clean architecture, elegant code & formal elegance** (native board + separate standalone CLI quota) |
  | **xAI Grok CLI (`1.0.92`)** | `grok -m grok-4.7 --reasoning-effort high`, `grok-4.7-build-fast` | xAI Grok 4.7 | **Hardcore physical, thermal, structural, manufacturing & bare-metal silicon engineering** (Tesla/SpaceX DNA $\to$ `optifab`, CFRP/trusses/venturi, PTX/C11/Rust) |
  | **OpenCode CLI (`v2.4.1`)** | `opencode-go/gpt-6-luna`, `deepseek-v4-pro`, `qwen4-max`, `kimi-k3.1-pro`, `minimax-m3`, `mimo-v2.6-pro`, `hy4` | OpenAI / DeepSeek Pro / Alibaba / Moonshot / MiniMax / Xiaomi / Tencent | Independent frontier cross-family proofs, Qwen-on-Qwen specialist review, GPT-6 & DeepSeek V4 Pro adversarial verification |
  | **CommandCode CLI (`1.93.3`)** | `thinkingmachines/inkling-2-mini` (+ `105` models) | Thinking Machines + OSS | Direct live looped-transformer collaboration (`M1-H1`/S96) & 105-model coding bench |
  | **Hermes Agent (`v0.23.4`)** | `hermes chat -q ... --oneshot -Q` (`nous` / `krea-3` / `moa`) | Nous Research | Autonomous multi-provider agent & Mixture-of-Agents (`moa`) |
  | **Vibe CLI (`3.1.4`, `$250` budget)** | Tier 1 `mistral-large-4-0`, Tier 2 `zai-glm-5-3`, Tier 3 `zai-glm-5-3-flash`, Tier 4 `deepseek-v4-1-flash-1017` | Mistral / GLM / DeepSeek Flash | Alternating frontier theory (`ML4`), heavy cross-family audit (`GLM 5.3`), smart fast PR/red-team (`GLM Flash`), superspeed bulk sweeps (`DS Flash`) |

## Step 5 — Live GitHub Safety, Early-Dissemination & Non-Bypass Checklist
- Before EVERY GitHub push/PR/review/comment: verify live `isPrivate`, `state`, `isDraft`, `headRefOid`, and `mergeable`.
- **Active Policy (2026-11-23):** Focus 100% on Aletheia evolution, compounding discoveries, and continuous raw GitHub pushes (NO alphaXiv PDF authoring — team handles that). Whenever a high-leverage connection or bug emerges that can boost active collaborator/Devin runs (e.g. `Moissanite-Labs/siliquant`, `Foundation-0/aletheia`, `Moissanite-Labs/weft*`), post the raw realization/hypothesis as a clearly tagged public GitHub issue/comment ASAP (marking pre-verification status honestly per Law 4) and follow through with dual-continent verified code/certificates!
- **Aletheia v2.2 Emerging Field Lens (`Foundation-0/aletheia#27`):** Actively enforce **`CS-15..CS-19`** (diagnosis-without-generalization, matched-gain Pareto, score-masked exploration & zero-sunk-cost kill-switches, mandatory `UNDETERMINABLE`/`NOT_SHOWN` + TOST equivalence, AST answer-key leak & simulator-health pre-gate) and the **Weight-Space Security Pillar** (`DPI` row-concentration/rank-1 reversal, `BWI` scale/overload spectra, `pass@k`/`pass^k` + completeness bellwethers, 3-channel $\Delta W$/$\Delta\mathrm{KV}$/$\Delta P_{\mathrm{data}}$ airlock, `token_embd` write-locks).
- Open verified PRs Ready-for-Review (**NO `--draft`**, **NEVER `--admin`**); `git commit -s` on `Moissanite-Labs/weft*`; NEVER add `.github/workflows/` to `Moissanite-Labs/warp-drive`; NEVER leak private-repo contents into public repos.
- **Persistent Portal-Discovery SOPs (`SOP-9` & `SOP-10`, Mandatory on Every Repo Portal):**
  1. **Always excavate non-`main` branches & open PRs:** Check all branches and open PRs (and ancestry vs. `main`) of every inspected repository so valuable unmerged work, datasets, and harnesses are discovered rather than missed or duplicated.
  2. **Always scan the repo author's other public repos:** Whenever auditing a high-signal repo `<owner>/<repo>`, inspect `<owner>`'s other public repositories (`isPrivate == false` verified live) to uncover adjacent codebases and sibling portals that compound into our epistemic web.
