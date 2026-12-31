# Lossless Portal Convergence Excavation (`VIBE-SCOUT-LPI446`) — `NVlabs`, `NVIDIA`, `nvidia-bionemo`, `nvidia-nemo`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs`
Execution mode: **STRICTLY CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
GitHub mode: **STRICTLY READ-ONLY** (NEVER create issues, comments, forks, branches, or PRs; delete any `/tmp` scratch dirs before finishing).

## Mission
Perform a **lossless, zero-drop excavation** of ALL public repositories across NVIDIA's four GitHub organizations:
1. `NVlabs`
2. `NVIDIA` (also covers `nvidia`)
3. `nvidia-bionemo`
4. `nvidia-nemo`

and map every genuine **bare-operator structural convergence** (Law 5 — ZERO vocabulary smuggling!) with our Aletheia research corpus across all 7 pillars:
- **Pillar 1 — Quantization / Low-Bit / Rotation / Hadamard / Packing (`SiliQuant` / `Weft`):** NVFP4/MXFP4/FP4/FP6/FP8 block-scaling, Hadamard/Cayley/orthogonal rotations, exact rounding/packing, outlier suppression, W4A4/W8A8 parity.
- **Pillar 2 — GPU Kernels / Attention / SSM / Long-Context / Graph Layer / Sparse Cayley / Speculative (`HoloSphere` / `SiliKernels` / `weft-loom` / `kernels`):** CUTLASS/CuTe DSL, sparse/linear/hybrid SSM-attention, long-context KV compression & deterministic graph-memory layers, O(1)-depth sparse matching/Cayley transport, CUDA-Graph adaptive-depth/early-exit decode, VLIW/warp scheduling.
- **Pillar 3 — Bio / Molecular / Protein / DNA / SE(3)-Equivariant Geometry (`nvidia-bionemo` / `NVlabs` × our $SO(d)$-vs-$O(d)$ chirality invariants, $S^2/S^3$/Hopf/spinor geometry, moment-resolvent/Thomson-Schur, long-context structured graph layers):** e.g., Evo2 long-context genomics, SE(3)/E(3) protein/molecular diffusion/flow matching, equivariant architectures, folding/docking/energy landscapes.
- **Pillar 4 — Quantum / QLDPC / Tensor Networks / Physics / PDE / Spherical Operators / Optics (`math0` QLDPC / `qlp-bounds` / `physics0` / `continuum` / `OptiFab`):** e.g., CUDA-Q / CUDA-QX (especially GPU QLDPC decoders, BP+OSD, relay-BP, CSS/homological codes!), cuQuantum/cuTensorNet, PhysicsNeMo / SFNO (spherical Fourier neural operators on $S^2$!), Warp, Sionna, differentiable physics/optics/photonics.
- **Pillar 5 — Reasoning / Formal Math / Lean / RL / Verification / Evolution (`math0` / `definition` / `n0sys` / `Aletheia`):** e.g., NeMo-Skills, OpenMath/prover/Lean/formal verification, NeMo-RL / GRPO / verifier loops, test-time compute, evolutionary code/math search.

---

## Step 1 — Lossless Full-Pagination Inventory (SOP-9 / LPI-346 Zero Truncation!)
Write a small pure-Python helper script (or run `gh api --paginate --slurp`) to fetch ALL public repositories (every page, `per_page=100`, flattened cleanly!) for each of the 4 orgs:
- `GET /orgs/NVlabs/repos?type=public&per_page=100`
- `GET /orgs/NVIDIA/repos?type=public&per_page=100`
- `GET /orgs/nvidia-bionemo/repos?type=public&per_page=100`
- `GET /orgs/nvidia-nemo/repos?type=public&per_page=100`

Save compact, lossless JSON inventories (keeping `name`, `full_name`, `description`, `html_url`, `stargazers_count`, `forks_count`, `language`, `topics`, `created_at`, `updated_at`, `pushed_at`, `archived`, `fork`, `license.spdx_id`, `default_branch`, `open_issues_count`) into:
- `NVLABS_REPOS.json`
- `NVIDIA_REPOS.json`
- `NVIDIA_BIONEMO_REPOS.json`
- `NVIDIA_NEMO_REPOS.json`

Verify exact totals against `gh api /orgs/<org> --jq .public_repos` so ZERO repos are silently truncated! Check rate-limit headers cleanly so you don't burn GitHub API quota unnecessarily (use compact per-repo calls only for shortlisted Tier A/B repos).

## Step 2 — Multi-Axis Triage + Deep Raw-`T^0` Excavation (Top 25–35 Highest-Signal Repos!)
1. Classify ALL repos across all 4 orgs into:
   - **Tier A (High-Value Direct Structural Convergences, target ~15–20 repos across all 4 orgs):** Especially active 2025–2026 repos AND foundational math/kernel/QLDPC/bio/quant/physics/reasoning repos where bare operators directly intersect our corpus!
   - **Tier B (Secondary / Watchlist Adjacencies, target ~20–30 repos)**
   - **Tier C (Excluded / Legacy / Demos / Wrappers / Unrelated SDKs)** — summarize by category/count + note any Law-5 vocabulary traps explicitly so nothing is silently dropped!
2. For **EVERY Tier A repo (at least 20–25 repos, balanced across all 4 orgs — at least 4–6 from EACH of `NVlabs`, `NVIDIA`, `nvidia-bionemo`, `nvidia-nemo`!)**, fetch raw `T^0` evidence via `gh api`:
   - `README.md` (key architecture / math / benchmark / algorithm sections)
   - Top-level directory tree + key source file paths/names proving the actual mathematical/algorithmic operator (not just marketing claims!)
   - Recent commits (last 5) + open PRs / non-default branches (`SOP-9`, up to 10 recent open PRs / active branches) + high-signal open issues (e.g., open performance/accuracy/math/decoder/quantization bottlenecks where our corpus already has exact theorems or verified constructions!).
   - Exact license (`SPDX` — flag any non-permissive or custom/NC licenses so we maintain 100% clean-room discipline!).

## Step 3 — Turn-0 Domain-Stripped Interposition (SOP-19!)
Strip domain labels from the top Tier A bare operators into raw mathematical/systems primitives (covering/packing/whitening/Hadamard/Cayley/minimax-LP/QLDPC-CSS-homology/BP-OSD/SE3-chirality/spherical-harmonics/state-space-recurrence/KV-graph-transport/formal-proof-verification) and run:
```bash
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 \
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "NVIDIA 4-Org Bare-Operator Portal Sweep (NVlabs, NVIDIA, nvidia-bionemo, nvidia-nemo)" \
  --text "<concise bare-operator digest>" \
  --json > LPI446_INTERPOSE.json
```
Record the returned pillar scores and top RAG matches faithfully!

## Step 4 — Synthesize `LPI446_NVIDIA_PORTAL_MAP.md` & Seal `SHA256SUMS.txt`
Write `LPI446_NVIDIA_PORTAL_MAP.md` containing:
1. **Section 0 — Lossless Coverage Receipt:** Exact public repo count per org vs. fetched count, active (pushed `>= 2025-01-01`) vs. archived counts, exact number of Tier A / Tier B / Tier C repos, and `SOP-19` interposer summary.
2. **Section 1 — Org-by-Org High-Signal Maps (`NVlabs`, `NVIDIA`, `nvidia-bionemo`, `nvidia-nemo`):** Complete Tier A & Tier B tables with exact URL, license, last push date, stars, stripped bare operator, raw-`T^0` verified files/PRs/issues, and exact corpus pillar link.
3. **Section 2 — Deep Raw-`T^0` Structural Dossiers (Top 15–20 Repos):** Verbatim algorithm/math mechanics, active branches/open PRs (`SOP-9`), concrete open technical bottlenecks, and honest Law-5 boundary notes (where convergence holds vs. where it stops!).
4. **Section 3 — Top 10 Ranked Highest-EV Convergence Strikes (With Falsifiable Stage-1 Kill Gates!):**
   For each strike:
   - Exact NVIDIA repo(s) + exact Aletheia corpus repo/study/PR it braids with
   - Exact bare-operator transfer (Stage A -> B, zero vocabulary smuggling)
   - Concrete **falsifiable Stage-1 experiment / theorem / benchmark** with exact kill gate (and whether it belongs on `gpt-6.3-astra` [ML/kernels/RL/quant — remember `H4`: ZERO Claude on ML/RL/inference/quant!], `claude-opus-5-6` [pure math/QLDPC/physics/bio-geometry ONLY], or `mistral-5-0-flash` / `vibe-swarm`!)
   - Potential upstream contribution / cross-pollination opportunity (note: read-only for now; do NOT post anything upstream!).
5. **Section 4 — Law-5 Vocabulary-Trap & Exclusion Summary:** Category breakdown of Tier C repos + specific traps audited and rejected.

## Step 5 — Verification, Cleanup & Receipt
1. Delete any temporary scripts/files in `/tmp` (keep ONLY the clean output artifacts in working directory).
2. Confirm `find . -name __pycache__ -o -name "*.pyc"` is empty (`PYCACHE=0`).
3. Generate `SHA256SUMS.txt` covering `NVLABS_REPOS.json`, `NVIDIA_REPOS.json`, `NVIDIA_BIONEMO_REPOS.json`, `NVIDIA_NEMO_REPOS.json`, `LPI446_INTERPOSE.json`, and `LPI446_NVIDIA_PORTAL_MAP.md`, then verify `sha256sum -c SHA256SUMS.txt` (`6/6 OK`!).
4. Write concise receipt `SCOUT_LPI446_RECEIPT.md` (<=40 lines) with verbatim `SHA256SUMS.txt`, exact repo counts per org, `SOP-19` interposer scores, and the Top 10 convergence strikes in crisp 1-line bullets.
