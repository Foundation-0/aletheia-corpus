# Blinded Independent Mathematical and Software-Verification Audit

You are performing a strict, adversarial, read-only audit of the standalone research bundle located in the current read-only snapshot directory.

## Scope and Rules
- Read all files in the snapshot directory (manuscript, README, manifest, certificates, primary verifier, independent oracle, and negative-control test suite).
- Do not modify any files inside the snapshot directory (it is read-only). You may run Python verification scripts in read-only mode (e.g. using `PYTHONDONTWRITEBYTECODE=1` and a temporary directory outside the snapshot if needed).
- Check BOTH the mathematics and the verification engineering rigorously.

## Audit Checklist
1. **Mathematical Soundness and Exactness (P0 if flawed):**
   - Are the theorem statements in `MANUSCRIPT.md` and `README.md` mathematically accurate, self-contained, and strictly supported by the proofs and exact computations?
   - Part I (12-term mixed integral cap for the fixed 48-term rational gauge orbit): verify the gauge orbit construction, the forbidden AAB/ABB triple obstructions, the two complete bipartite component counts (16 and 8), and that the exact cap of 12 is proved without hidden assumptions or scope overclaim.
   - Part II (tensor rank >= 15 over F_2 and Z for the 8x8x8 core tensor): verify the core tensor definition, the embedding/contraction algebra, the invertible contraction count (72/255), eligible first-factor pruning (89), candidate search completeness (6,216), annihilator certificates (nonzero bytes 19, 167, 180), and the reduction from rank over Z to rank over F_2.
   - Check for any vacuity, silent assumption, off-by-one indexing, boundary case, or over-generalization beyond what is proved.
2. **Independent Oracle and Zero-Shared-Code Integrity:**
   - Does the independent oracle recompute all core mathematical claims from scratch without sharing helper modules or certificate-parsing shortcuts with the primary verifier?
   - Is all arithmetic strictly exact (`int` / `fractions.Fraction`, zero floating-point reliance in mathematical checks)?
3. **Adversarial Verification Hardening (5 Rules):**
   - Paired source-logic mutations: are semantic logic bugs genuinely killed by live mathematical checks in pure-math mode (distinct from certificate-tamper refusals)?
   - Dynamic crash separation (`crash_as_kill=0`): does the test suite distinguish runtime exceptions (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, etc., including certificate-stage crashes) from genuine mathematical kills?
   - Manifest & path hygiene: binary CRLF rejection, exact SHA-256 coverage of all non-manifest files, `os.lstat` symlink/component walk on root/ancestors/files across all entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard without writing inside `--root`.
   - AST exactness scanner + live negative controls: allowlist completeness, bypass resistance, no bare `assert`s relied on under `-O`.
   - 3-mode stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and read-only (`0444/0555`) execution cleanliness.
4. **Prose, Presentation, and Hygiene:**
   - Check for stale claims, scope mismatches between `README.md`, `MANUSCRIPT.md`, and code, leaked absolute paths, or unclear exposition.

## Required Output Format
End your report with a single machine-parseable verdict line in EXACTLY this format:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`

Classify findings clearly under `## P0 (Blocking Mathematical / Soundness Defects)`, `## P1 (Important Verification / Spec Gaps)`, and `## P2 (Minor Polish / Hardening Improvements)`, citing exact file paths and line numbers for every finding.
