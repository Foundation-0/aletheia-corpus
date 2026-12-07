# Brief: `stage-qualia-issues` — File 3 High-ROI Public GitHub Assignment Issues for Qualia Agent Handoff (`Foundation-0` & `Moissanite-Labs`)

## Mandate
The user connected Qualia's GitHub auth and asked us to **direct them to specific public GitHub issues/repo files under `Moissanite-Labs` and `Foundation-0`** so they can hand off high-value assignments to Qualia right now (burning the expiring Pro weekly agent quota before **noon ET / `17:00 UTC` today**, `0` GPU credits!).

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Security, Privacy & Hygiene Rules (ZERO EXCEPTIONS)
- **PUBLIC REPOS ONLY (`isPrivate == false`):** Verify `gh repo view <owner>/<repo> --json isPrivate` returns `false` BEFORE touching or creating an issue on ANY repo! **NEVER** reference or link any private repo (`wc-opti`, `wc-spec`, `halo-private`, `aletheia-corpus`), competition details (`HALO`, White Circle, tracks), internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG_*`, `[REDACTED_EXCLUDED:peer_doc]`), `/home/` paths, or secrets!
- **DO NOT touch or comment on `Moissanite-Labs/transverse-interp#2`!** (Creating brand-new issues `#3`/`#4` is completely fine and separate.)
- **Standalone `gh` commands** (never chain with `&&`/`;`/`||`/`$(...)`).
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`.

## Exact Steps
1. **Enumerate Public Target Repos (`isPrivate == false` verified):**
   - Check `gh repo list Foundation-0 --visibility public --limit 30 --json name,isPrivate,description` and `gh repo list Moissanite-Labs --visibility public --limit 30 --json name,isPrivate,description`.
   - Confirm exact public Lean 4.36.0 repo(s) under `Foundation-0` (e.g., `ground0`, `bayt-al-hikma`, `incentre-lattices`, `fractals`) and `Moissanite-Labs/transverse-interp`.
   - Read `$HOME/Projects/expedition/scratch/QUALIA_PUBLIC_BURN_PACK.md` (which already contains `7` Lean 4.36.0 typechecked Pure-`Init` theorems!).
   - Inspect existing open issues on the chosen target repos so there are zero duplicates.
2. **Create 3 Crisp, Self-Contained, PR-Ready GitHub Assignment Issues (each immediately runnable by Qualia via PR!):**
   - **Assignment 1 (Public `Foundation-0` Lean 4.36.0 Repo — prefer `Foundation-0/ground0` if public & Lean 4.36.0, else `Foundation-0/incentre-lattices` or `Foundation-0/bayt-al-hikma`):**
     - Title: **`Pure-Init Lean 4.36.0 Theorem Expansion Pack: 15 Zero-Mathlib Algebraic, Combinatorial & Exact-Rational Proofs`**
     - Body: Self-contained PR assignment containing the `7` pre-typechecked Pure-`Init` theorems from `QUALIA_PUBLIC_BURN_PACK.md` PLUS `8` additional crisp, unambiguous Pure-`Init` Lean 4.36.0 theorem statements (covering induction, list/array folding invariants, modular arithmetic/Bezout/CRT, exact rational inequalities), exact target file path in the repo, strict acceptance criteria (`0` Mathlib, `0` `sorry`, `0` `Classical.choice`, `<= [propext, Quot.sound]`, `lake build` + `leanchecker --fresh` PASS, submit as a clean PR without modifying existing sealed files).
   - **Assignment 2 (`Moissanite-Labs/transverse-interp`, `isPrivate == false`):**
     - Title: **`Pure-Init Lean 4.36.0 Formalization of Whitening Gauge-Invariance & Block-Hadamard Contraction Bounds`**
     - Body: Self-contained PR assignment referencing the existing public `whitened-platos-key/` and `simplex-polymer/` directories and existing Lean module layout in `Moissanite-Labs/transverse-interp`. Specifies exact Pure-`Init` Lean 4.36.0 algebraic theorems to formalize (orthogonal invariance of Mahalanobis-whitened inner products & Gram spectra, exact Gram-Schmidt/QR norm preservation over exact rationals/ring primitives, and discrete contraction monotonicity inequalities), strict acceptance criteria (`0` Mathlib, `0` `sorry`, `<= [propext, Quot.sound]`, CI `lake build` + `leanchecker --fresh` GREEN, PR only — do not touch sealed empirical verdicts).
   - **Assignment 3 (`Moissanite-Labs/transverse-interp`, `isPrivate == false`):**
     - Title: **`Deterministic Paper Figure & LaTeX Summary-Table Generator Across All 9 Empirical & Formal Arms`**
     - Body: Self-contained PR assignment to add `scripts/generate_paper_assets.py` + unit tests reading ONLY the existing committed sealed JSON verdict/summary files across all 9 arms in `Moissanite-Labs/transverse-interp` to emit clean vector SVG/PDF figures + LaTeX `booktabs` summary tables (strict parity assertions matching committed JSON verbatim, zero hardcoded/fabricated numbers, `3x python3 -I -B` bit-identical deterministic output, zero new heavy deps beyond stdlib/`matplotlib`, passes repo CI via PR).
3. **Safety Audit & Receipt:**
   - Save a clean summary of all 3 created Issue URLs + exact 1-line copy-paste handoff commands for the user to `$HOME/Projects/expedition/scratch/QUALIA_GITHUB_HANDOFF.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/QUALIA_GITHUB_HANDOFF.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Also verify via grep that all 3 created issue bodies contain `0` internal IDs, `0` `/home/`, `0` private repo names, and `0` competition references!
4. **Clean Handoff (`SOP-17`):**
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with all 3 exact GitHub Issue URLs, repo `isPrivate == false` confirmation, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
