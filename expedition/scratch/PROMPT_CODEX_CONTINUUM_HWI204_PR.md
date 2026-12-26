# Task: Formalize, Verify & Ship `studies/latent-codec-duality` in `Foundation-0/continuum`

You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_latent_codec_duality` on branch `feat/latent-codec-duality-lean`.

## Primary Source & Exact Operators
Read the Stage-1 verified exact-$\mathbb{Z}/\mathbb{Q}$ oracle script and certificate (do NOT leak internal IDs like `HWI-*`/`LPI-*`/`SOP-*` or host paths into repo files, commits, or PR body):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi204_latent_codec_duality/verify_hwi204_latent_codec_duality.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi204_latent_codec_duality/HWI204_LATENT_CODEC_DUALITY_CERT.json`

Follow the exact style and layout of existing pure-`Init` Lean `v4.36.0` studies under `studies/` in this repo (check one recent study like `studies/schur-omitted-gauge-invariance` or `studies/exact-bareiss-diagdom-psd`).

## Deliverables under `studies/latent-codec-duality/`
1. **Pure-`Init` Lean `v4.36.0` Package (`lean/lean-toolchain` = `leanprover/lean4:v4.36.0`, `lean/lakefile.toml`, NO Mathlib!):**
   - Formalize the full exact algebraic theory of latent-state reasoning with boundary codecs vs step-by-step discrete token bottlenecks over exact integer / rational arithmetic (`Int` / `Rat` / `Nat` in pure `Init`):
     - Exact linear latent operator composition (`M_T = M^T`), boundary codec encode/decode equivalence, exact commutation & state preservation, rank/information bottleneck walls for step-by-step discrete projection vs full-rank latent composition, exact rational error/residual separation, matched-null / adversarial rank-deficient obstructions, and concrete certified witnesses matching the Python verifier!
   - Target `>= 85` non-vacuous, nontrivial `[]`-axiom theorems (zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`, zero `propext`, zero `Quot.sound` — every theorem `#print axioms` MUST report `does not depend on any axioms`!).
   - Include a dedicated `Audit.lean` that `#print axioms` every exported theorem and verifies zero non-empty axiom lists.
   - Build under `flock /tmp/lean_build.lock` (NO `-j 1` flag on Lean `v4.36.0`!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd studies/latent-codec-duality/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh LatentCodecDuality && lake env "$HOME/.local/bin/leanchecker" --fresh LatentCodecDuality.Audit'
     ```
     Confirm `0` warnings and `RC=0` from `leanchecker --fresh`!
2. **Exact-$\mathbb{Z}/\mathbb{Q}$ Python Verifier & Certificate (`verify_latent_codec_duality.py`, `LATENT_CODEC_DUALITY_CERT.json`):**
   - Clean, standalone stdlib-only exact `Fraction`/`int` script (zero floats, zero bare `assert`s, zero internal IDs or host paths) reproducing and expanding the Stage-1 exact checks + matched nulls + adversarial obstructions.
   - Verify 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) producing identical SHA-256 of `LATENT_CODEC_DUALITY_CERT.json`.
3. **Documentation & Manifest (`README.md`, `SHA256SUMS`):**
   - Write crisp, concrete, technical prose in `README.md` (author: **Ahraz Arifuddin**; British or clean restrained register, direct technical openings, zero hype/stock intros, zero internal tracking IDs, zero AI/model/CLI names, zero host paths).
   - Generate `SHA256SUMS` covering all study files (excluding `lean/.lake` and `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes.
   - Do NOT commit `.lake/` or `__pycache__/` (add `.gitignore` if needed).
4. **Hygiene & Quality Gates:**
   - Run `$HOME/.local/bin/aletheia audit-check studies/latent-codec-duality` -> MUST report `PASS` (zero bare asserts, zero secrets, zero host paths, zero internal IDs, zero `sorry`).
   - Run `git status` and `git diff --stat` to verify clean study-only additions.
5. **Commit, Push & Open PR:**
   - Commit cleanly on `feat/latent-codec-duality-lean` (NO `Co-Authored-By`, NO AI/model/CLI names, NO internal IDs).
   - Push to `origin`: `git push -q -u origin feat/latent-codec-duality-lean`
   - Open PR on `Foundation-0/continuum` using `--body-file - <<'EOF'` (concrete technical PR summary in Ahraz's restrained voice, exact theorem count, exact `leanchecker --fresh RC=0`, exact `PY_CHECKS`, `SHA256SUMS`, `audit-check PASS`, zero internal IDs/AI mentions).
6. **Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi204_latent_codec_pr_receipt.txt` with exact key=value lines:
   ```
   PR_URL=<url>
   COMMIT_SHA=<full 40-char sha>
   THEOREM_COUNT=<N>
   AXIOMS_NONEMPTY=0
   LEANCHECKER_FRESH=RC0
   PY_CHECKS=<N>
   PY_FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   SHA256SUMS=PASS
   AUDIT_CHECK=PASS
   ```
