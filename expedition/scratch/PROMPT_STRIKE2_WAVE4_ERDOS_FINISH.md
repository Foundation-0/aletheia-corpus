You are completing and independently kernel-verifying ALL Wave-4A-2 Erdős closures (`#367`, `#935`, `#393`) plus TWO brand-new high-value closures (`Erdős #364` and `Fermat–Catalan`), wiring unconditional versions via `@Theorems.abc`, and passing `leanchecker` (`v4.36.0`, `RC=0`) on EVERY file!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos`
DO NOT modify `../../repo/` (read-only).

Exact Lean `v4.36.0` environment (prebuilt `.olean`s ALREADY EXIST!):
```bash
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
LEAN_BIN="$LEAN_SYSROOT/bin/lean"
LEANCHECKER="$LEAN_SYSROOT/bin/leanchecker"
P="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake"
OUT_UP="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/.verify/4.36.0"
OUT_W4="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/.out"
export LEAN_PATH="$OUT_W4:$OUT_UP:$P/build/lib/lean"
for d in "$P"/packages/*/; do export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"; done
export LEAN_PATH="$LEAN_PATH:$LEAN_SYSROOT/lib/lean"
```

Tasks:
1. **Fix `Erdos393FromAbc.lean`** (currently only 2 tiny lines fail: `Unknown identifier radical_dvd_radical` at lines 56-57 — check `Wave4ABC.lean` for the exact lemma name and fix cleanly!). Recompile to `$OUT_W4/Erdos393FromAbc.olean`.
2. **Audit `Erdos367FromAbc.lean`, `Erdos935FromAbc.lean`, `Erdos393FromAbc.lean`:**
   - Verify `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial` across ALL files in `wave4_erdos/`.
   - Check exact theorem signatures against `_sources/formal-conjectures/FormalConjectures/ErdosProblems/{367,935,393}.lean`!
3. **Prove `Erdos364FromAbc.lean` (Erdős #364 — finiteness of 3 consecutive powerful numbers from ABC!):**
   - Read `../../_sources/formal-conjectures/FormalConjectures/ErdosProblems/364.lean` for the exact `Nat.Powerful` / statement style!
   - Proof sketch (~40 lines!): If `n - 1`, `n`, `n + 1` (`n ≥ 2`) are all powerful (`∀ p, p.Prime → p ∣ k → p^2 ∣ k`, hence `rad(k) ≤ √k`), take `a = n^2 - 1 = (n-1)(n+1)`, `b = 1`, `c = n^2`. Then `a + b = c`, `Nat.Coprime a b`, and `rad(a*b*c) = rad((n-1)*n*(n+1)) ≤ √(n-1)·√n·√(n+1) ≤ (n+1)^(3/2) ~ c^(3/4)`. Applying `FCAbc` with `ε = 1/6` gives `n^2 ≤ K · (n+1)^(7/4)`, bounding `n`! Hence `{n | Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2)}.Finite`!
   - Compile to `$OUT_W4/Erdos364FromAbc.olean`.
4. **Prove `FermatCatalanFromAbc.lean` (Wikipedia Fermat–Catalan finiteness from ABC — ZERO collision in `formal-conjectures`!):**
   - Read `../../_sources/formal-conjectures/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` for the EXACT theorem statement!
   - If the statement is finiteness of coprime `a^p + b^q = c^r` with `1/p + 1/q + 1/r < 1`, note that `1/p + 1/q + 1/r ≤ 41/42` (since `(2,3,7)` maximizes `1/p+1/q+1/r < 1`!), so `rad(a^p b^q c^r) ≤ a b c ≤ c^(1/p + 1/q + 1/r) ≤ c^(41/42)`! Applying `FCAbc` with `ε = 1/84` gives `c ≤ K · c^(41/42 · 85/84) = K · c^(3485/3528)`, bounding `c` (and hence `a, b, p, q, r`) to a finite set!
   - Compile to `$OUT_W4/FermatCatalanFromAbc.olean`. (If Fermat–Catalan's exact FC signature has any subtle edge cases that take >80 lines, prioritize getting `Erdos393`, `Erdos364`, and `Wave4Unconditional` 100% `leanchecker` green first, then finish `FermatCatalanFromAbc.lean`!)
5. **Create `Wave4Unconditional.lean`:**
   - Import `FCBridge` (`FCBridge.fc_abc`, already compiled in `$OUT_UP/FCBridge.olean`!) and `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos393FromAbc`, `Erdos364FromAbc` (and `FermatCatalanFromAbc` if compiled) to discharge EVERY SINGLE ONE **unconditionally** from `@Theorems.abc`!
   - Compile to `$OUT_W4/Wave4Unconditional.olean`.
6. **Independent Verification Receipt:**
   - Run `#print axioms` on EVERY main theorem across `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos393FromAbc`, `Erdos364FromAbc`, `FermatCatalanFromAbc` (if built), and `Wave4Unconditional` — MUST be subset of `[propext, Classical.choice, Quot.sound]`.
   - Run `"$LEANCHECKER"` on EVERY module (`Wave4ABC`, `Wave4Block`, `Wave4Factorial`, `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos393FromAbc`, `Erdos364FromAbc`, `FermatCatalanFromAbc`, `Wave4Unconditional`) — ALL must exit `RC=0`!
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/WAVE4_ERDOS_VERIFIED_SUMMARY.md` (STRICTLY `<=30` lines) with exact table of EVERY theorem proved (conditional + unconditional), LoC, axioms, and `leanchecker RC=0` status!
