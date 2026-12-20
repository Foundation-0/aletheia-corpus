# LPI-190 Frontier Trial Receipt — DeepSeek v4.1 Flash (`hermes/deepseek/deepseek-v4.1-flash-1214`)

**Verdict: PASS — PROMOTED TO FRONTIER TIER.**

## Staging

- Commit: `22df5aa3ca74ffccc5adb58ed1c5a2cf897b3767` (author = committer: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>), branch `feat/sym2-cubic-hankel-key-and-higher-sym-powers`. Staged at `scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/repo/studies/sym2-cubic-hankel-higher-sym-powers/`. **Not pushed; no PR opened.**
- Contents: 10 files — 4 Lean modules (`Sym2CubicHankel.lean` + `Sym2CubicHankel/{HankelMomentCone,CubicSkewSeparator,HigherSymPowers}.lean`), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `scripts/verify_sym_cubic_hankel.py`, `README.md`. **135 theorems** (56 + 33 + 46). No `.lake/`, `.olean`, `__pycache__`, or probe files; `pkg/` and staged copies byte-identical.

## Verification results

- `lake clean && lake build --wfail`: **RC=0, 0 warnings** (Lean `v4.36.0`, pure `Init`, no mathlib).
- `#print axioms` on all **135 theorems**: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**; only standard axioms (`propext`, `Classical.choice`, `Quot.sound`; 12 theorems axiom-free).
- `leanchecker -v Sym2CubicHankel`: **RC=0**; `leanchecker --fresh` on each of the 4 modules individually: **RC=0** (×4).
- `scripts/verify_sym_cubic_hankel.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (with `PYTHONDONTWRITEBYTECODE=1`): **RC=0, 0 stderr bytes** in all 3 modes; **2,270 exact checks per run**; byte-identical stdout **SHA-256 `4061a0a9a7ea59687064920b52193c24c2ea8e912daffdf49a05a4a5ab807224`**.
- Strict leak scan (`rg`) over the study dir: **RG_EXIT=1** (zero matches for host paths, internal IDs, model/CLI/vendor names, `Co-Authored-By`, `sorry`).
- `.lake/` removed immediately after verification.

## Proved theorems (summary)

- **`HankelMomentCone`**: non-negativity of the quadratic, cubic, and boundary-weighted moment functionals on `[-1,3]`; first Hankel determinant `m2 − m1² ≥ 0`; box discriminant `B² ≤ 4AC`; exact lower/upper fourth-moment bounds; sharp intervals `2 ≤ m4 ≤ 9/2` for non-CM data `(0,1,1)` and `17/2 ≤ m4 ≤ 11` for CM data `(0,2,3)`; `(0,2,2)` forces `m4 = 6` so `(0,2,2,7)` is infeasible; sharpness witnessed by explicit rational and generic two-atom boundary laws.
- **`CubicSkewSeparator`**: flip-law moment parity; two rational laws on `[-2,2]` with identical `(m0,m1,m2,m4)` but `m3 = ±1` (quadratic-invisible cubic skew); shifted/box discriminant coupling; cubic separator `(x+1)(x−1)²` and quartic separator `(x−1)²(x+1)(3−x)` with exact expectations; disjoint non-CM/CM fourth-moment ranges and strict-interior rational witnesses.
- **`HigherSymPowers`**: Chebyshev `U_n` recurrence and closed forms; `Sym³`/`Sym⁴` trace polynomials `U₃`, `U₄` with parity; sharp `Sym⁴` range `−5/4 ≤ U₄(t) ≤ 5` on `[-2,2]` via sum-of-squares certificates; exact Sato–Tate/CM moment tables with vanishing odd moments; `(m1,m2)` separation `(0,1)` vs `(0,2)` (`Sym³`) and `(0,1)` vs `(1,3)` (`Sym⁴`); four explicit rational trace-box moment witnesses.

## Atlas update

`cartography/MODEL_CAPABILITY_ATLAS.md` updated with section 9 (LPI-190 3-CLI wall-time shootout `hermes` 198.1s / `opencode-go` 351s / `commandcode` 361s, all 138/138 `5/5 PASS`; Frontier Trial PASS — promoted to frontier tier; ~11 min Hermes turn budget chunking note).
