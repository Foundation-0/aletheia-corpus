# Brief: hbri-paper-draft

Role: Research author & formal artifact packager building our standalone publishable technical paper + reproducible Lean 4 / Python release repo for our Plato's Key / HBRI mathematical-mechanism discovery (`local stage ONLY — do NOT push to GitHub/HF yet; blinded council runs next`).

## Required Inputs & Skills
- MUST read and follow `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory on ALL prose: `README.md`, `PAPER.md`, `paper/main.tex`!).
- Read `$HOME/Projects/expedition/scratch/PLATO_ADJACENT_PORTALS_REPORT.md` (`sha256:58ad38f4...`) for exact citations, novelty classification (`N0`/`N1`/`N2`), and positioning vs Plato's Key, Ladybug Memory, `2610.12871v1` (ROSETTA), `2611` (`ByTheirOwnMaking`), and `2612.05815v1` (`RSInfer`).
- Locate our blinded-PASS HBRI artifacts:
  - Stage-1 verification report/code (`AUDIT_HBRI_STAGE1_R3_DEC05.md` and its verified Python harness)
  - Formal Lean `4.36.0` proofs (`HBRIIntertwiner.lean` `353/353 []` Pure-Init in `Foundation-0/aletheia-frontier-specs`, `AUDIT_HBRI_LEAN4_R2_DEC05.md`).

## Tasks
1. Stage a clean, self-contained publication repository at:
   `$HOME/Projects/expedition/publish/hbri-platos-key/`
   (Target public repo: `Foundation-0/hbri-platos-key`, Apache-2.0 `LICENSE`).
2. **Write the Technical Paper (`paper/main.tex` + `paper/references.bib` + readable `PAPER.md` + `README.md`) in authentic `apros` voice:**
   - **Title & Core Thesis:** Unpack the underlying mathematical and geometric structures that explain *why* Plato's Key-style cross-model linear alignment exists, *when* it breaks, and *what* generalizes it:
     1. **Read-Observability vs. Unweighted Geometry (`HBRI` vs. PCA/CCA/VecMap/mKNN):** Exact derivation + `120/120` vs `<=2/120` empirical separation, explaining why `2610.12871v1` (ROSETTA) Theorem 1 retains a free `SO(K-r)` gauge ambiguity and read-null failure modes that read-weighted intertwiners collapse.
     2. **Constructive Bottleneck Holonomy Obstruction (`forall d_hub < d_true`):** Full statement & link to our machine-checked Pure-`Init` Lean `4.36.0` constructive Gaussian elimination proof (`HBRIIntertwiner.lean`, `353/353 []` zero-axiom theorems) + `8/325` multi-hop loop holonomy empirical measurements.
     3. **Sparse-Edit Non-Interference vs. Dense Spillover (CSR vs. Shared-Entity LoRA):** Exact CSR `0/21` non-interference proof & mechanism explaining both Ladybug Memory's locality and `ByTheirOwnMaking`'s (`2611`) shared-entity LoRA spillover, plus connection to `RSInfer`'s (`2612.05815v1`) sparse state units.
     4. **Honest Scope, Limitations & Falsification (`Law 4`):** Explicitly distinguish `N0` (unweighted whitening/OLS/sR algebra), `N1` (read-observability, constructive bottleneck holonomy, CSR non-interference, Arm 3D `+17.8-78.8%` KL lift with honest reporting of `KG_3D_1/3` falsification!), and `N2` conditional frontier hypothesis (Zero-Donor CSR->HBRI->1-Slot Bus, explicitly marked untested at production scale).
   - **Public Hygiene (`0` leaks):** ZERO internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `P492`, `R1..R13`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`, worker names, model-routing chatter)! Translate `KG_3D_1/3` cleanly into scientific kill-criterion prose (e.g. "held-out transfer criteria 1 and 3 failed").
   - If `pdflatex` or `tectonic` is installed locally, compile `paper/main.pdf` cleanly (zero fatal errors) and verify page count; otherwise verify clean LaTeX syntax and note compiler availability in the receipt.
3. **Bundle Exact Reproducible Code & Lean 4 Proofs:**
   - `lean/HBRIIntertwiner.lean` + `lean/lakefile.toml` + `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) — verify `lake build -j2` + `leanchecker --fresh` `RC=0` (`353/353 []`), then clean `.lake` so `DOT_LAKE=0` before git staging (record verification receipt!).
   - `python/` — clean standalone reproduction script & unit tests for the Stage-1 HBRI empirical benchmarks (stripped of internal IDs/paths), verified `3x` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
   - `SHA256SUMS` (sorted, `sha256sum -c SHA256SUMS` PASS) + `LICENSE` (Apache-2.0) + `.gitignore`.
   - Initialize local git repo with 1 clean commit (DO NOT push or create GitHub repo yet!).
4. Run `audit-check --safety-scan` on all staged files (`0` secrets, `0` host paths, `0` internal IDs, `0` bare `assert`s, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`).
5. Save exact receipt (`git rev-parse HEAD`, theorem counts, `leanchecker` RC, Python test counts, LaTeX build status, `SHA256SUMS` hash) to:
   `$HOME/Projects/expedition/scratch/HBRI_PAPER_STAGE_RECEIPT.md`
   Also write a short 6-line note of the 2 new external PR leads (`lamm-mit/ByTheirOwnMaking` `valid_pos==0 -0:` slice bug & `open-agent-infra/RSInfer` `checks.py` tuple/alias bypass) to `$HOME/Projects/expedition/scratch/PLATO_PORTALS_UPSTREAM_LEADS.md`.

## Constraints
- `$0.00` live spend; DO NOT push to GitHub/HF yet (blinded council runs first).
- Stay `<350K` context (`rg -n`, `<=120L` slices). Keep `lake build -j2` max (`MemAvailable` hygiene).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, commit SHA, Lean + Python + LaTeX verdicts) + `swarm_wait`.
