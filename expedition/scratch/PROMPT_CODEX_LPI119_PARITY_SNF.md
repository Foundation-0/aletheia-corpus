# EXP-LPI119-PARITY — Universal Smith Normal Form Separating-Character Criterion for Non-Coordinate Ray-Class Kernels (Proof, Exact-Z Verifier, SOP-27 Peel & math0 PR)

You are an autonomous frontier mathematician executing **`EXP-LPI119-PARITY`** (top-ranked math strike from our `LPI-119` portal excavation of `JENW1N/signed-ray-class-fields-lean`).

## Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_jenw1n/` — especially `portal_jenw1n_receipt.txt`, `FUTURE_BACK_UNLOCKS.md`, `SOP27_WHY_PEEL_PORTAL_JENW1N.md`, `verify_portal_jenw1n.py`, and `PORTAL_JENW1N_CERT.json` (which proved the local `N1` theorem: for $n = 2^a \ge 4$, $m = n/2$, $K = \varphi^{-1}(nB)$, all $m$-killed targets admit fixed parities iff $K \cap 2A \subseteq mA$, with minimum bit count $\log_2[K : K \cap mA]$).
2. Optional Law-5 cross-check (read-only): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_sop27_receipt.txt` (our `math0#154` Smith Normal Form binary-jet theorem — check genuine shared SNF invariant-factor structure vs. explicit obstructions; ZERO smuggling!).
3. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for all public GitHub prose.

## Hard Constraints & Hygiene
- **`THIRD_PARTY_PRS=0`:** Push ONLY to `Foundation-0/math0` (credit `JENW1N/signed-ray-class-fields-lean` honestly; do NOT open PRs/issues on `JENW1N`).
- **`LAKE_BUILDS=0`:** Host `MemAvailable < 8 GiB`; do NOT run `lake build` or `leanchecker`.
- **`SPEND_USD=0`:** Zero paid API/cloud calls.
- **Exact Verification (`Laws 3 & 4`):** Pure exact integer arithmetic (`int`/`fractions.Fraction`), ZERO bare `assert`s, `3× -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings).
- **Public Hygiene:** Author+committer `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers, `0` internal IDs (`LPI-*`, `EXP-*`, `SOP-*`, `K-*`, `Track *`), `0` AI vendor/model names, `0` `/home/<user>` paths, HTTPS clone in `$HOME/.cache/aletheia-work/math0-lpi119-parity` + `rm -rf` post-push (`CLEANUP_OK`).

## Mathematical Objectives (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_parity_snf/`)
1. **Universal Non-Coordinate Separating-Character Theorem (Beyond $n = 2^a$!):**
   - For ANY finite abelian groups $A, B$, ANY homomorphism $\varphi : A \to B$, ANY modulus $n \ge 2$, and ANY divisor $m \mid n$ (covering prime powers $n = p^a$, arbitrary composite $n$, AND non-coordinate kernels $K = \varphi^{-1}(nB)$ where the subgroup $K \subseteq A$ is NOT aligned with the canonical elementary-divisor basis of $A$!):
     - Prove the exact **necessary and sufficient criterion** for all $m$-killed targets (or general $d$-torsion / character-obstruction targets) to be separated by fixed characters / parities of order dividing $n/m$ (or prime $p$).
     - Prove the exact **Smith Normal Form (SNF)** algorithm & invariant-factor rank formula computing BOTH existence and the **sharp minimum character-bit / generator count** directly from the integer relation matrix of $(A, B, \varphi, m, n)$ in polynomial time, proving exact equivalence with exhaustive character synthesis on non-coordinate kernels!
     - Derive explicit sharpness witnesses & minimal counterexamples where coordinate-aligned intuition fails (extending the $C_4 \to C_2$ at $n=8$ counterexample to general $p$-groups and mixed non-coordinate subgroups!).
2. **Exact Walsh Translation Rank & Law-5 SNF Cross-Check:**
   - Analyze the `WHT8` / Walsh translation-rank operator surfaced in `scratch/portal_jenw1n/`: prove the exact algebraic link (or explicit obstruction!) between finite-group character separation rank and Walsh–Hadamard spectral support / translation rank over $\mathbb{F}_2^k$.
   - Compare the SNF cokernel / invariant-factor extraction here with `math0#154`'s binary-jet SNF theorem strictly under Law 5 (state exact shared algebraic object AND exact where the two diverge — zero smuggling!).
3. **Zero-Shared-Code Verifier (`verify_parity_snf.py`) & Adversarial Controls:**
   - Cross-check the closed-form SNF criterion against independent brute-force exhaustive character synthesis over thousands of non-coordinate finite abelian maps ($p=2, 3, 5$, composite moduli $n=6, 12, 16, 24$, rank up to $4$, non-diagonal unimodularly scrambled kernels!).
   - Include `>= 8` adversarial mutation kills (dropped non-coordinate cross-term, wrong torsion divisor, coordinate-only approximation on scrambled kernel, flipped subgroup inclusion, off-by-one bit count, false composite factorization, etc.) that MUST fail when mutated.
   - Emit `PARITY_SNF_CERT.json`, `SHA256SUMS`, verify `3× -I`, and run `$HOME/.local/bin/aletheia audit-check --safety-scan`.
4. **Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + `LPI-103` `FUTURE_BACK_UNLOCKS.md`:**
   - Write `SOP27_WHY_PEEL_LPI119_PARITY_SNF.md` (`BEDROCK_MARKER: YES`) and `FUTURE_BACK_UNLOCKS.md`, and mark `K-15` peeled cleanly via `breakthrough_autopeel_check.py --mark-peeled lpi119_parity_snf --treatise ...` (and `__emergence` if flagged).
5. **Ship Clean Public PR to `Foundation-0/math0` (`SOP-11b`, `apros`):**
   - Branch `feat/snf-separating-character-rank`, study directory `studies/snf-separating-character-rank/` (`README.md`, `THEOREMS.md`, `WHY_PEEL_ANALYSIS.md`, `FUTURE_BACK_UNLOCKS.md`, `verify_parity_snf.py`, `CERT.json`, `SHA256SUMS`) + path-scoped 3-mode CI `.github/workflows/verify-snf-separating-character-rank.yml`.
   - Verify `3× -I`, `sha256sum -c SHA256SUMS`, and `aletheia audit-check --safety-scan` inside the clone before pushing; open PR via `--body-file - <<'EOF'`; post concise `apros` note to `Foundation-0/math0#54`; `rm -rf` clone (`CLEANUP_OK`).
6. **Final Receipt (`<=22L`)** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_parity_snf_receipt.txt` listing: `VERDICT`, proved `N1` theorems verbatim, `N0`/obstructions, `EXHAUSTIVE_TESTS`, `MUTATION_KILLS`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER`, `K15_STATUS`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `CLEANUP_OK`.
