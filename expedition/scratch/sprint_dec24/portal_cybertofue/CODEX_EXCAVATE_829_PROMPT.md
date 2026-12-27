# Codex Portal Excavation: Portal 829 (`github.com/CyberTofue`) (`gpt-6.2-sol`, CPU-only, `WEIGHTS=0`)

You are excavating **Portal 829 (`https://github.com/CyberTofue`)** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cybertofue/`.

## Strict Constraints
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), **ZERO GPU usage**, **ZERO `lake build`**, **ZERO weight downloads (`WEIGHTS=0`)**, **ZERO CAPTCHA bypass**.
- Read-write access ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cybertofue/` AND appending verified entries to:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`PORTAL-829`)

## Excavation Protocol (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `Laws 2-5`)
1. **Full Author Graph (`SOP-9`/`SOP-10`):** Use `gh api` (public repos ONLY, `isPrivate==false`) to list ALL public repos of `CyberTofue`, their licenses, stars, languages, descriptions, **non-`main` branches**, and **open PRs**! Save raw JSON snapshots into `scratch/sprint_dec24/portal_cybertofue/raw/`.
2. **Deep Code/Math Excavation:** Inspect READMEs, core source files, benchmarks, papers, HF/PyPI/blog links (`SOP-18` depth 1-2, public-only) across `CyberTofue`'s highest-signal repos. Check carefully for:
   - Novel algorithms, kernels, quantization/pruning/inference tricks, mathematical invariants, formal proofs, compilers/verifiers, or hardware tricks.
   - Any concrete bugs, edge-case flaws, or `SOP-23` upstream contribution opportunities (pinpoint exact `file:line`, do NOT open any 3rd-party PR!).
   - Exact license hygiene (`MIT`/`Apache-2.0` vs unlicensed/non-commercial T1 cite-only!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):** Strip labels (`Stage A -> B`) and run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Portal 829 CyberTofue" --text "<domain-stripped summary>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cybertofue/interpose_829.json`
4. **Outputs & Seals:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cybertofue/EXCAVATION_829.md` (`<=30` lines): repo inventory, licenses, key mechanisms/equations, Law-4 caveats, `SOP-23` bug catches if any, and exact-operator seams to our 7 pillars (`SiliQuant`/`TFP6`/`Dory`, `WD-CSD`/`SiliKernels`, `Weft`/`ExactQZonotope`, `Arch-Genesis`, `Foundation-0/math0`, `[REDACTED_SECRET:private_org_ref]`, `Foundation-0/silic0n`).
   - Append `PORTAL-829` cleanly to `frontier_portals.md`, `CONVERGENCE_WEAVES.md`, and `PI_INBOX.jsonl` (valid JSONL).
   - Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK) and run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cybertofue/EXCAVATION_829.md`.
5. Finish with a concise `<=10` line summary with repo count, top findings, `EXCAVATION_829.md` SHA-256, and `SHA256SUMS` SHA-256.
