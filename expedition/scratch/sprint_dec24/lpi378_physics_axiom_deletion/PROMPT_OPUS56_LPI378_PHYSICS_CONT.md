# Continuation: LPI-378 Track 2 — Physics Axiom-Deletion Lab (Seal & Verify!)

Your previous run hit the 1860s wall-clock timeout right while finishing `deliverable/lean/AxiomDeletionPhysics.lean` (83 KB!) alongside `deliverable/lean/ExactRing.lean` (22 KB) and `deliverable/lean/check.sh`.

**DO NOT rewrite `AxiomDeletionPhysics.lean` or `ExactRing.lean` from scratch!** Inspect the tail of `AxiomDeletionPhysics.lean` first, finish any incomplete final theorem cleanly, run `lean/check.sh` + `$HOME/.local/bin/leanchecker --fresh`, and seal the complete deliverable well within 1500s!

## Original Specification
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/PROMPT_LPI378_PHYSICS_OPUS56.md` for the full scope and deliverables.

## Remaining Tasks to Complete & Seal in `deliverable/`
1. **Finish & Replay Lean 4 Formalization (`deliverable/lean/`):**
   - Complete the interrupted theorem at the end of `AxiomDeletionPhysics.lean`, verify ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide`, ZERO `unsafe`.
   - Run `bash lean/check.sh` AND `$HOME/.local/bin/leanchecker --fresh` (capture full output + `#print axioms` into `deliverable/lean_replay.txt`). Remove any untracked `.lake/` build artifacts from the final sealed `SHA256SUMS` (keep `.lake/` outside `SHA256SUMS` or delete build caches after saving `lean_replay.txt`).
2. **Exact-Rational / Exact-Integer Companion Verifier (`verify_axiom_deletion.py`):**
   - Zero bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)`).
   - Verify concrete finite/rational physical models for each axiom deletion (including arrow of time / entropy production / reversibility, conservation / Noether / symplectic vs dissipative splitting, locality / causal-cone deletions, and **>= 10 tampered negative controls** that MUST all fail!).
   - Verify **3-mode R4 Python parity**: run under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, producing byte-identical `receipt.json`.
3. **Honest Law-4 Reports & Reproduction Docs (ZERO `/home/` paths, ZERO internal IDs like `LPI-*`/`SOP-*`/`Track S*`, ZERO em-dashes U+2014!):**
   - `AXIOM_DELETION_PHYSICS_REPORT.md` (exact table of deleted axioms -> what breaks, what survives, what hidden alternative dynamics emerge, SOP-27 Why-Peel to certified bedrock, honest Law-4 `N0/N1/N2` classification & falsifiers).
   - `FINDINGS.md` (`<=30L` executive summary with exact theorem counts, key axiom-deletion verdicts, and verbatim formulas).
   - `README.md` (clean reproduction instructions).
4. **Seal `SHA256SUMS`:**
   - Generate `SHA256SUMS` covering all deliverable source/report/receipt files (excluding `SHA256SUMS` itself and any `.lake/` cache) and confirm `sha256sum -c SHA256SUMS` exits 0!
