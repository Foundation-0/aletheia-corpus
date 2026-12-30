# Finish Pure-Init Lean Certification, 3x R4 Verification & Ship PR: Binary Matroidal KST `ex_2(n, Vec_2[K_{3,5}]) = Omega(2^{2n/3})`

## Existing Verified Work on Disk (`qwen4_matroidal_kst_f2/`)
The previous frontier math worker already completed:
- Primary-source audit in `audit/DEFINITIONS_AND_PRIOR_ART.md` (Frederickson-Yepremyan arXiv:2610.02177 Q8.4, Wayne Ge arXiv:2607.15226 Lemma 2.2 & Thm 1.7, Peng-Tesoro-Timmons arXiv:1311.2985 Thm 2/3, and `1337isnot1337/solved-conjectures#3204`).
- Exact zero-float algebraic & exhaustive verifier `verify_matroidal_kst_f2.py` (16 KB) + `supplementary_checks.py` (4.7 KB) proving for `A_m = {(x, y, x^3 + x y^2 + y^3) : x, y in F_{2^m}} subset F_2^{3m}`:
  - Projective derivative conic `D_{(al,be)} f(x,y) = al x^2 + (al+be) y^2 + (al^2+be^2) x + be^2 y + f(al,be)` is singular iff `t = al/be` satisfies `t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1) = 0`.
  - Hence for all `gcd(m, 6) = 1`, every derivative conic is irreducible, any two distinct shifts meet in `<= 4` affine points by Bezout, proving `A_m` is `C_3[5]`-free and `Vec_2[K_{3,5}]`-free (`|A_m| = 2^{2m} = 2^{2n/3}`), strictly tightening Peng-Tesoro-Timmons (2013) `t >= 7` down to `t = 5` over `F_2`!
  - Honest sharpness & falsification findings: `K_{3,4}` DOES occur inside `A_m` for `m=5,7` (Vieta syzygy does not force linear dependence); `m=4` fails (`faithful max t = 9`); `m=3` has distinct-only `max_common = 8` yet faithful matroidal max `t = 4`.

## Mission
1. **Verify & Polish Python Verifiers (3x R4 Parity, Zero Floats, Zero Bare `assert`s):**
   - Inspect `verify_matroidal_kst_f2.py` and `supplementary_checks.py` cleanly.
   - Ensure `verify_matroidal_kst_f2.py` runs deterministically, cleanly, and reasonably fast (`<= 60s`) with ZERO floats and ZERO bare `assert`s under ALL THREE R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical output and SHA-256!
   - Also run `supplementary_checks.py` (using `PYTHONPATH=.` or standalone import fix so `-I -B` works cleanly!) and record exact `m=2,3,4,5,6,7` tables and tampered negative controls.
2. **Pure-`Init` Lean 4.37.1 Formalization (`lean/BinaryMatroidalKst.lean`):**
   - Write a clean, self-contained pure-`Init` Lean 4.37.1 package (`import Init` ONLY, zero Std/Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`) with `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) proving:
     (a) Exact $\mathbb{F}_2[t]$ polynomial factorization `t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1)` and irreducibility of `t^2 + t + 1` and `t^3 + t + 1` over $\mathbb{F}_2$ (and root-field divisibility obstruction: no root in $\mathbb{F}_{2^m}$ when $\gcd(m, 6) = 1$, stated cleanly over $\mathbb{F}_2$-polynomials / Frobenius orders!).
     (b) Exact char-2 algebraic identity for the derivative $D_{(\alpha,\beta)} f(x,y)$ and the discriminant / singularity polynomial $t^5 + t^4 + 1$ over any commutative ring of characteristic 2 (or exact abstract char-2 ring structure in pure `Init`!).
     (c) Exact finite-field computational witnesses (e.g., `m=2`, `m=3`, `m=4`, `m=5` conic-singularity & `K_{3,5}`-freeness / sharpness witnesses via `decide +kernel` where fast, keeping `leanchecker --fresh` under 30s and RAM modest!).
   - Under `flock -w 1800 "$HOME/.cache/aletheia-pools/lean.lock"` (after checking `$HOME/.cache/aletheia-pools/heavy_model_loader.lock` is idle), run `lake build` (RC=0), `$HOME/.local/bin/leanchecker --fresh BinaryMatroidalKst` (RC=0), and `#print axioms` (standard only).
3. **Ship Verified PR to `Foundation-0/math0`:**
   - Stage clone strictly in `$HOME/.cache/pr_stage/math0_binary_matroidal_kst` (NEVER `/tmp`!).
   - Branch: `feat/binary-matroidal-kst-k35`
   - Study path: `studies/binary-matroidal-kst-k35/` containing Lean package (`lakefile.toml`, `lean-toolchain`, `BinaryMatroidalKst.lean`), `verify_matroidal_kst_f2.py`, `supplementary_checks.py`, `README.md`, `SHA256SUMS`.
   - Read `$HOME/.agents/skills/apros/SKILL.md` and run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md` and staged PR body (`0/0` PASS; ZERO em dashes, ZERO `@`-mentions, ZERO internal IDs like `QWEN4-*`/`LPI-*`/`SOP-*`, ZERO `/home/<user>` paths, ZERO model/vendor/CLI names; end PR body with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Also clearly credit Frederickson-Yepremyan (arXiv:2610.02177), Wayne Ge (arXiv:2607.15226), Peng-Tesoro-Timmons (arXiv:1311.2985), and the released construction note on `1337isnot1337/solved-conjectures#3204`, with honest Law-4 novelty tags (`N1` explicit algebraic & formal certification tightening binary `Vec_2[K_{3,t}]` below `t=7` to `t=5`, plus sharp `m=3,4,5,6,7` classification and honest `K_{3,4}` counter-witnesses!).
   - Push branch, open PR on `Foundation-0/math0`, fresh-clone verify `SHA256SUMS` + 3x R4 + locked `lake build` + `leanchecker --fresh RC=0` + live PR body `apros` `0/0`, delete staging dirs.
4. **Receipt:**
   - Write a crisp receipt (<= 60 lines) to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2/MATH0_KST_F2_PR_RECEIPT.md`
     with live PR URL, commit SHA, Lean theorem count, `leanchecker --fresh` RC, 3x R4 SHA-256, `m=2..7` summary table, and `apros` `0/0` status.
