# LPI-190 DeepSeek v4.1 Flash Frontier Trial — Part 2 Continuation (Finish Remaining 2 Modules, Verify & Stage `math0` PR)

You are continuing your own Part 1 Frontier Trial from `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
In Part 1, you already compiled `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/pkg/Sym2CubicHankel/HankelMomentCone.lean` (`22,082 B`, RC=0, proving exact sharp bounds `2 ≤ m4 ≤ 9/2` for non-CM `(0,1,1)`, `17/2 ≤ m4 ≤ 11` for CM `(0,2,3)`, `(0,2,2) -> m4 = 6` refuting `(0,2,2,7)`, and upper rational witnesses) plus lower-boundary two-atom witnesses (`s^2=5` and `s^2=41/4`).

Keep this Part 2 run **lean, direct, and completion-focused** so you finish well inside your turn budget:

## 1. Complete the Pure-`Init` Lean 4.36.0 Package (`scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/pkg/`)
1. Merge your two generic lower-boundary two-atom witnesses (`s^2=5` realizing `(1,0,1,1,2)` and `s^2=41/4` realizing `(1,0,2,3,17/2)`) cleanly into `Sym2CubicHankel/HankelMomentCone.lean` (or `Sym2CubicHankel/CubicSkewSeparator.lean` if cleaner). Keep ALL existing compiled proofs intact!
2. Write `Sym2CubicHankel/CubicSkewSeparator.lean` (Pure-`Init` Lean 4.36.0, `0` `sorry`, `0` custom axioms, `0` `native_decide`):
   - Exact algebraic proof that quadratic moment laws on symmetric `[-2, 2]` cannot distinguish signed cubic skew `m3`, whereas on the asymmetric `Sym^2` trace box `[-1, 3]` the shifted Hankel / Stieltjes determinants couple `(m2, m3, m4)` strictly;
   - Exact separation theorem between non-CM `(0, 1, 1, 2)` / `(0, 1, 1, 9/2)` and CM `(0, 2, 3, 17/2)` / `(0, 2, 3, 11)` via the `[-1, 3]` cubic-quartic moment cone, plus explicit proof that Sato-Tate `Sym^2` (`m4 = 3`) sits strictly inside `(2, 9/2)` while CM `Sym^2` (`m4 = 10`) sits strictly inside `(17/2, 11)`.
3. Write `Sym2CubicHankel/HigherSymPowers.lean` (Pure-`Init` Lean 4.36.0, `0` `sorry`, `0` custom axioms, `0` `native_decide`):
   - Exact Chebyshev recurrence for normalized Frobenius traces $U_n(x/2)$ of $\mathrm{Sym}^n E$: $U_0=1$, $U_1=t$, $U_2=t^2-1$, $U_3=t^3-2t$, $U_4=t^4-3t^2+1$, and Clebsch-Gordan / product identities $U_1 U_n = U_{n+1} + U_{n-1}$, $U_2^2 = U_4 + U_2 + U_0$, $U_3^2 = U_6 + U_4 + U_2 + U_0$;
   - Exact integer/rational support range and parity obstructions for $\mathrm{Sym}^3 E$ (odd trace on `[-4, 4]`, odd moments vanish under Sato-Tate AND CM!) vs $\mathrm{Sym}^4 E$ (even trace on `[-1, 5]` — asymmetric box! Proving the exact boundary box polynomial $(x+1)(5-x) \ge 0$ and exact Sato-Tate vs CM moment separation `(m1, m2)` for $\mathrm{Sym}^3$ and $\mathrm{Sym}^4$ via exact integer/rational Chebyshev moments!).
4. Update `Sym2CubicHankel.lean` to import all 3 modules (`HankelMomentCone`, `CubicSkewSeparator`, `HigherSymPowers`).
5. Run inside `pkg/`:
   - `lake clean && lake build --wfail` (must be RC=0, 0 warnings),
   - `#print axioms` check across ALL declared theorems (0 `sorry`, 0 custom axioms, only standard Lean axioms),
   - `$HOME/.local/bin/leanchecker -v Sym2CubicHankel` and `leanchecker --fresh` on all root modules (RC=0).

## 2. Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier (`3× R4`)
Write `pkg/scripts/verify_sym_cubic_hankel.py` (ZERO floats, ZERO bare `assert`s, pure `int`/`fractions.Fraction`) verifying:
- Exact sharp `[-1, 3]` Hankel/Stieltjes inequalities and witness realizations for non-CM (`2 ≤ m4 ≤ 9/2`, Sato-Tate `m4 = 3`) and CM (`17/2 ≤ m4 ≤ 11`, CM `m4 = 10`), plus `(0,2,2,7)` infeasibility;
- Exact $\mathrm{Sym}^3 E$ and $\mathrm{Sym}^4 E$ Chebyshev trace moments over concrete primes (`p <= 199`) on non-CM (`11a1`, `37a1`) and CM (`32a1`, `27a1`) curves using exact integer point-counting;
- Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm RC=0, 0 stderr, byte-identical stdout SHA-256.

## 3. Update `cartography/MODEL_CAPABILITY_ATLAS.md`
Append a concise subsection (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/MODEL_CAPABILITY_ATLAS.md` recording:
- The `LPI-190` DeepSeek v4.1 Flash 3-CLI shootout results (`hermes` 198.1s vs `opencode-go` 351s vs `commandcode` 361s, all 138/138 5/5 PASS),
- `hermes/deepseek/deepseek-v4.1-flash-1214` status = `FRONTIER_TRIAL` + empirical result of this solo frontier trial.

## 4. Stage Clean `Foundation-0/math0` PR Commit (DO NOT PUSH)
1. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/repo`.
2. Create branch `feat/sym2-cubic-hankel-key-and-higher-sym-powers`.
3. Copy clean Pure-`Init` Lean package + `scripts/verify_sym_cubic_hankel.py` + clean pure-math `README.md` into `studies/sym2-cubic-hankel-higher-sym-powers/` (EXCLUDE `.lake/`, `.olean`, `__pycache__`, any scratch probe files!).
4. Re-run `lake build --wfail` inside the study dir, remove `.lake/` afterward, re-run `3× R4` on the staged script, verify `rg` returns 0 leaks (NO `/home/`, NO internal IDs `LPI-*`/`SOP-*`/`EXP-*`/`AUDIT-*`, NO model/CLI/vendor names, NO `Co-Authored-By`).
5. Commit cleanly with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push or open PR).

## 5. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi190_deepseek_frontier_trial/RECEIPT_FRONTIER_TRIAL.md` with:
- Commit SHA, branch, staged path, file/theorem counts,
- `lake build --wfail` & `leanchecker -v`/`--fresh` RC,
- Exact `3× R4` SHA-256 and check count,
- Crisp mathematical headline of every proved theorem (sharp non-CM & CM `m4` bounds, `(0,2,2,7)` infeasibility, $\mathrm{Sym}^3$/$\mathrm{Sym}^4$ Chebyshev support & moment separation).
