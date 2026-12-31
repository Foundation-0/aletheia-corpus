# VIBE-NANO-PORTAL-SPINORFLOW (`LPI-438` — `evaccorp/spinorflow`)

## Mission
Perform a complete, lossless `T^0` portal excavation, SOP-9/10/18/19 interposition, and exact-operator inventory of the public GitHub repository `https://github.com/evaccorp/spinorflow` (and check `evaccorp`'s public sibling repos for any newly pushed updates).

Write ALL files strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/` — **DO NOT** edit any files inside `cartography/` or `verification/` (another active worker is currently reconciling `cartography/` ledgers; the coordinator will merge your `LPI-438` ledger draft cleanly once it finishes!).

## Mandatory Steps
0. **CRITICAL LICENSE & QUARANTINE AUDIT FIRST (`LICENSE` is 5,183 B / `NOASSERTION` on GitHub!):**
   - Read `./repo/LICENSE` verbatim and classify its exact license type (permissive / copyleft / source-available / non-commercial / restrictive). State clearly whether clean-room-only mathematical extraction is required!
1. **Full Repository, Branch, Open-PR & Issue Excavation (SOP-9 & SOP-10):**
   - Clone `https://github.com/evaccorp/spinorflow` (default branch `master`, initial commit `3cb46d2b`, pushed `2026-12-31T04:07:18Z`, description: *"Cross-Platform Zero-Overhead Geometric Neural Compiler, Persistent-SMEM PTX / Blackwell sm_120a / AVX-512 & AVX-VNNI Codegen, and Multi-Scale Runtime"*) into `./repo/` with `--no-single-branch`.
   - Enumerate ALL branches, tags/releases, open/closed PRs, and issues via `gh api` (save compact raw JSON summaries to `./raw/`).
   - Inspect ALL subdirectories (`docs/`, `include/`, `reports/`, `tests/`, `tools/`, `README.md`, `Makefile`, `BUILD.bazel`, `build_win.ps1`) — extract exact compiler IR, Persistent-SMEM PTX / Blackwell `sm_120a` / AVX-512 & AVX-VNNI codegen mechanisms, geometric neural operators, multi-scale runtime, and benchmark claims in `reports/`!
   - Check `evaccorp`'s public sibling repos (`isPrivate == false`): `boardpack` (`2026-12-27`, `3052KB`), `MarsMV4` (`2026-12-25`, `23361KB`), `spinor_loop_transformer` (`2026-12-29`), and `HexODE` (`2026-12-29`) — fetch their READMEs/top-level trees via `gh api` into `./raw/author_graph/` and compare against our existing `ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` and `FLASH_WHYPEEL_SPINORFLOW_REPORT.md`!
   - Harvest outbound links (Hugging Face, papers, benchmarks, docs, external repos — SOP-18) into `./raw/outbound_links.md`.

2. **Exact Code-vs-Guide Audit (`T^0` Ground Truth):**
   - Inventory the entire `./repo/` directory tree (exact file sizes, languages — Zig/CUDA/NVRTC/Python/Lean/docs, license, build instructions, tests/benchmarks).
   - Verify **directly in raw source code (`file:line`)** which mechanisms from the peer's "Guided Capacity Expansion Guide for SpinorFlow AI" are actually implemented on disk vs doc-only / stubbed / missing:
     1. Pure-physics $S^2 / S^3$ Landau-Lifshitz-Gilbert (`LLG`) + `BAOAB` integrator (zero LayerNorm/RMSNorm/RoPE/MLP? verify in actual kernels!)
     2. Zero-shock isometric manifold embeddings: outgoing isolation, Seebeck-Faraday compensation (`a_h, b_h, theta_h`), Polar-Column Extension Theorem (`u_{:,r}=1`), Isometric Head-Prepend
     3. One-Way Active Channels (`active_new_channels`)
     4. Whole-system recalibration: Bessel $\rho$-melt ($K_{\text{new}} = \rho K_{\text{old}}, I_1/I_0$) & temporary D'Alembert $\mathcal{L}_{\text{eq}} = \lambda_{\text{eq}}(\|\mathbf{s}_K \times \mathbf{h}_{\text{eff}}\|^2 + \mu^{-1}\|\mathbf{v}_K\|^2)$
     5. Topological Hopf Lift ($S^2 \to S^3$) & Non-Abelian `SO(4)` Haar heads (`S_4 x Z_2` percolation)
     6. External `W_mem` + `.pbkc` memory cartridge + LSH + entity salience $\alpha_i$ + Wang-Isola alignment
     7. Live expansion triggers ($\nu_b$, `K_gap`, `cap5_long`, `tens`, `fp`/`eq`), CUDA-Graph Adaptive-`K` decode, `W8A8 INT8` quantization, and Differential-LR Birth Schedule (Trap 5 fix)
     8. Check whether the earlier `ASTRA-08` falsified claims (universal acceleration / Euclidean contraction on `spinor_loop_transformer` & `HexODE`) are addressed, revised, or repeated in `evaccorp/spinorflow`!

3. **Turn-0 Domain-Stripped Interposition (SOP-19, Stage A -> Stage B):**
   - Strip ALL physics/neuroscience/brand vocabulary (`SpinorFlow`, `Seebeck-Faraday`, `Glial`, `Bucket-to-Ocean`, `Zeeman`, `Kadanoff RG`) down to raw mathematical operators (sphere-manifold ODE/SDE flows, isometric subspace embeddings preserving forward output while keeping incoming gradients $O(1)$, rank-1 constant-column factored embedding extension, elastic stiffness decay via Bessel ratio, fixed-point residual regularization, decoupled external key-value spherical index, adaptive stopping).
   - Run the canonical interposition tool (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "evaccorp/spinorflow" --text "<domain-stripped summary>" --json`) and save the raw JSON output to `./raw/interpose_spinorflow.json`.
   - Map exact-operator convergences AND obstructions against our active pillars:
     * `SiliQuant`/`Weft`/`weft-loom#96` & `kernels#103` (external memory separation `W_mem` vs `n0sys` typed graph closure vs `ASTRA-76` context subtraction / `ASTRA-77` pairwise-blindness!)
     * `HoloSphere`/`SiliKernels`/`SiliSense`/`ClockGate` (adaptive-`K` settling / certified stopping / `BAOAB` `L_eq` vs `Door 62` exact graph-damping criterion!)
     * `continuum` (`#101/#102/#104`), `math0` (sphere manifolds / $S^2\to S^3$ Hopf lift / $SO(4)$ group composition), `aletheia`!

4. **Draft Clean `LPI-438` Ledger Block + Next-Strike Proposals:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md` containing:
     1. Exact repo metadata, branches, PRs, issues, license, commit SHA, author-graph diff (`evaccorp` sibling repos), outbound links.
     2. Exact Code-vs-Guide Verification Table (for every mechanism 1–8: `PRESENT_VERIFIED` / `PARTIAL` / `DOC_ONLY` / `ABSENT`, with exact `file:line` citations!).
     3. Stage A -> Stage B domain-stripped operator table + `portal_ingest_interpose.py` top hits + concrete Law-5 exact-operator transfers vs vocabulary-only non-bridges.
     4. Steelmanned falsifiable verification experiments + kill gates for a follow-up frontier strike (e.g., exact CPU/rational verification of the Polar-Column Extension Theorem, Seebeck-Faraday exact dilution cancellation, Bessel $\rho$-melt stability, or `W_mem` `37.2x` drift separation vs `ASTRA-76` context subtraction & `n0sys` closure — noting strict `H4`: ML/inference verification goes to `gpt-6.3-astra`/`mistral-5-0-flash`, NEVER Claude!).
     5. Ready-to-append compact `LPI-438` block (10 lines) for `PI_IDEAS_LEDGER.md` & `PI_INBOX.jsonl`.

Constraints: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, zero edits outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/`, zero GPU runs, zero git push / GitHub writes.
