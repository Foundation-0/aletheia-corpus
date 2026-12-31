# SOL-08 · Close ALL 23 Blinded R1 Audit Findings (P0:2, P1:10, P2:11) in `hodge_grothendieck_r4_clean/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R1 audit report (close EVERY SINGLE FINDING — all 2 P0s, 10 P1s, and 11 P2s):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS88_HG_R4_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hodge_grothendieck_r4_clean/`
3. Primary raw mathematical source scripts & reports (use these to live-reconstruct Vector 3, Target 2C, 27 normals, determinant-640, etc. from first principles — ZERO typed-in results!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_r4/`
   (especially `adversary_work/verify_v1_independent.py`, `verify_v2_independent.py`, `verify_v3_independent.py`, `verify_astra.py`, `scratch_work/vector2_adjudication.py`, `scratch_work/vector_artifacts/`, `adversary_work/ADVERSARY_V1_REPORT.md`, `ADVERSARY_V2_REPORT.md`, `ADVERSARY_V3_REPORT.md`, `ASTRA_SCRUTINY_REPORT.md`)
4. External writing discipline (MANDATORY for all `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Core Repair Requirements
1. **P0-1 (100% live recomputation, ZERO typed-in constants):**
   - Construct Vector 3 (Coxeter/G2/27 normals/Hessian/det 640/window `[10, 69]`/etc.) and Target 2C (tables, background matrix, definitions, monotonicity/leading-coefficient proof) LIVE from first-principles exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s) in BOTH `verify_hg_r4.py` and `independent_checks.py`.
   - Any external provenance count that cannot be recomputed from first principles inside the bundle (e.g. an external run's `471` tally) MUST NOT be claimed as bundle-recomputed: remove it from headline verified counts or explicitly omit/separate it so that **every single verified numeral in `README.md`, `MANUSCRIPT.md`, and `STUDY_REPORT.md` is genuinely recomputed live by both independent verifiers**!
2. **P0-2 (Eliminate Vector 1 sphere-vs-cube contradiction):**
   - Delete the contradicted Vector 1 SDP-blindness overclaim (`Tr(S'^2)=5550` with entries in `[-1,1]` already forces `|S'_ij|=1`; and Tier 2 is itself a mod-4 test from the spectrum).
   - Honestly reframe the title, abstract, unified thesis, and Vector 1 status (`PARTIAL`, with the moment-matrix relaxation witness explicitly open) across `README.md`, `MANUSCRIPT.md`, and `STUDY_REPORT.md` with zero internal contradictions.
3. **Close ALL 10 P1s (P1-1..P1-10) & ALL 11 P2s (P2-1..P2-11) verbatim from the audit report:**
   - **P1-1:** Drop unproved "falls only to Tier 3"; state honestly that the spectrum passes Tiers 1 and 2 and realizability is undecided here (or provide a genuine refutation).
   - **P1-2:** Define Target 2A object and its isomorphisms cleanly; replace "trivializes" with "recovers `[c]` only up to units".
   - **P1-3:** Drop erroneous "orientation-odd" parity claim in Target 3B and limit the `phi` refutation strictly to the specific evaluation proved.
   - **P1-4:** Fix the unimodular prime-5 claim (restrict strictly to denominators, or fix the basis explicitly).
   - **P1-5:** Make `independent_checks.py` genuinely independent (rewrite shared components with genuinely distinct mathematical algorithms — ZERO copied helpers from `verify_hg_r4.py`, ZERO shared imports).
   - **P1-6:** Fix mutation crash accounting: emit structured crash flags / inspect BOTH stdout and stderr so nested crashes (like setting `N75 = None`) are NEVER counted as semantic kills; enforce dynamically computed `crash_as_kill == 0` with explicit injected-exception controls!
   - **P1-7:** Add genuine source-logic mathematical mutants (e.g. trace law `12 -> 6`, `6*O*S -> 3*O*S`, flipped cofactor sign, wrong Newton coefficient, altered Vector 3/Target 2C equations — NEVER editing assertions!) so all semantic mutants genuinely exercise mathematical logic.
   - **P1-8:** Include complete Target 2C tables, background matrix, definitions, monotonicity/leading-coefficient proof, and the 27 normals so determinant-640 and Target 2C are 100% checkable from the bundle alone.
   - **P1-9:** Make `run_r4.py --write` check any existing receipt/manifest first and refuse to overwrite an inconsistent/tampered seal (with explicit refusal probe + clear `--force-rewrite` or clean-init semantics documented accurately in `STUDY_REPORT.md`).
   - **P1-10:** Mutation-test `--check` directly (tampered cert, tampered README, tampered script, unlisted extra directory/file, dangling symlink, relative `--root`) and align prose 1-to-1 with actual probes.
   - **P2-1..P2-11:** Reject unlisted directories & dangling symlinks in manifest check; fix relative `--root` resolution; tighten standalone validation; include `README.md` in required files for `--write`; scrub ALL residual internal IDs & host paths; align scanner strength with docs; report exact uninflated mutation counters; define or remove every undefined symbol (`t_i`, `F_PP(z)`, `c`, `beta`, direction indexing `6/16/26`, "84 ..."); tighten terminology, references/novelty, and complete Erratum C.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode R4 parity:
   - Remove stale generated receipt/manifest if needed, run `python3 -I -B run_r4.py --write` -> exit 0.
   - Run `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
   - Also test relative `--root` invocation (e.g. from parent dir `--root hodge_grothendieck_r4_clean`) -> exit 0!
   - Run `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file in the bundle except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded R2 audit comes next).
3. Write a concise `<= 25`-line receipt summarizing how EVERY P0, P1, and P2 was closed + exact R4 stdout SHA256, `SHA256SUMS.txt` count, `apros` result, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL08_FIX_HG_R4_R1_RECEIPT.md`
