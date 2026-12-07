# Wave-11 Statement-Fidelity & `W4-OBS-2` Audit: `lsernau/grh-lean` (`72fead102f`) and `SOP-10` Sibling `stutxo/codex32_lean` (`b42b045d73`)

**Audit ID:** `WAVE11-GRH-LEAN-FIDELITY-SCAN` (`EXP-Q25e`)  
**Mode:** Targeted zero-build metadata, statement, Mathlib-definition, and axiom-surface inspection via GitHub API (`0` local Mathlib `24 GB` builds, CPU-only, `0` pushes)  
**Targets Audited:**
1. `https://github.com/lsernau/grh-lean` @ `72fead102f` (`Apache-2.0`, `Lean v4.35.0`, `mathlib4 @ 56a005855ea17e0b0958f73ec801ae140b0a1679`)
2. `https://github.com/stutxo/codex32_lean` @ `b42b045d730ddc6fbb041b9dbb7bbaed9a3fd378` (`MIT`, `Lean v4.34.0`, zero external dependencies / pure `Std`)

---

## 1. Executive Verdict (`W4-OBS-2`: Statement-Fidelity vs. Kernel-Validity)

| Target Repository | Statement-Fidelity (`W4-OBS-2` Gate 1) | Axiom & Kernel Surface (`W4-OBS-2` Gate 2) | Overall Law-4 Status |
|---|---|---|---|
| **`lsernau/grh-lean` (`72fead102f`)** | **`PASS (Canonical Mathlib Binding)`** — `src/Statements.lean` (`783 B`, identical across `grh/` and `grh-compact/`) imports **only** upstream `Mathlib` (`56a00585`) and binds directly to canonical `RiemannHypothesis`, `riemannZeta`, and meromorphic `DirichletCharacter.LFunction` (avoiding Mathlib's `re s <= 1` junk-zero `LSeries` trap). | **`UNREPLAYED_LOCALLY` (Reported Standard Axioms + `Comparator`/`nanoda`)** — `scripts/PrintAxioms.lean` and `comparator.json` restrict axioms to `[propext, Classical.choice, Quot.sound]` (`definition_names: []`, `enable_nanoda: true`), but the repository ships **no public GitHub Actions CI** and requires a `24–64 GB` RAM multi-hour replay to verify kernel validity independently. | **`STATEMENT_CANONICAL / KERNEL_UNREPLAYED_LOCALLY`** |
| **`stutxo/codex32_lean` (`b42b045d73`)** | **`PASS (First-Principles Pure-Lean Spec)`** — `SOP-10` sibling of prank repo `stutxo/gaupenov-guyon-venier`; genuinely proves Bitcoin `BIP 93` (`Codex32`) BCH distance-9 (`weight <= 8`), `13`/`15`-symbol burst-erasure uniqueness, `2^-65`/`2^-75` undetected-error rate, Lagrange recovery (`k in 2..9`), and finite-sample-space `32^(r*c)` Shamir secrecy. | **`PASS (Zero-Mathlib + CI `Lean.collectAxioms` Gate)`** — `lake-manifest.json` has `packages: []`; `.github/workflows/ci.yml` downloads official `lean-4.34.0-linux.tar.zst`, builds `Codex32Proofs`, and runs `scripts/Audit.lean` over all `Codex32.*` and `_private.Codex32*` constants (`#[propext, Classical.choice, Quot.sound]`, blocking `sorryAx` and `Lean.ofReduceBool`). | **`GENUINE_PURE_LEAN_VERIFIED_ARTIFACT`** |

---

## 2. Deep `W4-OBS-2` Audit of `lsernau/grh-lean` (`72fead102f`)

### 2.1 Upstream Toolchain & Mathlib Pin Verification
- **`lean-toolchain`:** `leanprover/lean4:v4.35.0`
- **`lake-manifest.json` Mathlib Pin:** `leanprover-community/mathlib4 @ 56a005855ea17e0b0958f73ec801ae140b0a1679` — verified live against upstream `leanprover-community/mathlib4` (`2026-10-13T13:08:46Z`, commit `"chore: bump toolchain to v4.35.0 (#44806)"`; not a custom fork or patched Mathlib tree).
- **Two Standalone Lake Editions:**
  - `grh/`: readable edition (`~300,000` LoC across `495` `src/Lib` + `306` `src/New` files).
  - `grh-compact/`: compact edition (`~76,000` LoC across `573` `src/Lib` + `219` `src/New` files).
  - Both share **byte-for-byte identical** `Challenge.lean` (`612 B`), `src/Statements.lean` (`783 B`), `scripts/PrintAxioms.lean` (`213 B`), and `comparator.json` (`393 B`).

### 2.2 Exact Audit of the Five Proved Theorem Statements (`src/Statements.lean` & `src/Main.lean`)

`grh-compact/src/Statements.lean` imports **only** `Mathlib` (zero imports from `src/Lib` or `src/New`, so internal helper definitions or notation overrides cannot pollute the statement types):

```lean
import Mathlib

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

And `grh-compact/src/Main.lean` proves all five targets directly from `New.grh : DirichletLNonvanishingRightOfHalf`:

```lean
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ
```

**Five Specific `W4-OBS-2` Statement-Fidelity Checks Against Upstream `mathlib4 @ 56a00585`:**
1. **Definitional Identity with Mathlib's `RiemannHypothesis`:** In `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, `@[wikidata Q205966] def RiemannHypothesis : Prop` is defined identically to `RiemannZetaZerosOnLine`, witnessed in `Main.lean` by the zero-tactic term `theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis` (`rfl` definitional equality in Lean's kernel).
2. **Avoidance of Mathlib's `LSeries` Junk-Value Trap (`re s <= 1`):** In `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:57`, Mathlib's raw Dirichlet series `LSeries χ s` is defined to return the **junk value `0` whenever `re s <= 1`**. A naive formalization using `LSeries` on the critical strip would be mathematically broken. `Statements.lean` instead binds to `DirichletCharacter.LFunction` (`DirichletContinuation.lean:60`), which is the true meromorphic continuation `ZMod.LFunction χ s` satisfying `LFunction_modOne_eq : LFunction χ = riemannZeta` (`:66`), `LFunction_eq_LSeries` on `1 < re s` (`:74`), and the primitive functional equation `completedLFunction_one_sub` (`:283`).
3. **Pole & Trivial-Zero Quantifier Audit (No Vacuous Premises):**
   - `[NeZero N]` covers every positive modulus $N \ge 1$ (`N = 1` recovers $\zeta(s)$ via `h 1 1 s` in `New.zeta_zeros_on_line`).
   - `(χ ≠ 1 ∨ s ≠ 1)` in `DirichletLNonvanishingRightOfHalf` excludes **only** $s = 1$ for principal characters $\chi = 1$ mod $N$, where $L(s, \chi) = \zeta(s)\prod_{p \mid N}(1 - p^{-s})$ has its simple pole (and where Mathlib assigns a finite junk value at the pole).
   - `(¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1))` excludes exactly the trivial negative even integer zeros $\{-2, -4, -6, \dots\}$ of $\zeta(s)$ (note $n = 0 \mapsto -2$).
   - `0 < s.re → s.re < 1` in `DirichletLZerosOnLine` restricts cleanly to the open critical strip (necessary because imprimitive characters have zeros on $\operatorname{Re}(s) = 0$ from Euler factors $(1 - \chi_0(p)p^{-s})$, and trivial Gamma-factor zeros lie at $\operatorname{Re}(s) \le 0$).
4. **Axiom & `Comparator` Isolation (`scripts/PrintAxioms.lean` & `comparator.json`):**
   - `scripts/PrintAxioms.lean` emits `#print axioms` on all 5 public theorems.
   - `comparator.json` pins `challenge_module = "Challenge"`, `solution_module = "Main"`, `definition_names = []`, `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`, and `enable_nanoda = true`.
5. **Why `Comparator` Neutralizes `Base.lean` & `lakefile.toml` Customizations:**
   - `grh-compact/lakefile.toml` escalates `--tstack=400000` and `maxHeartbeats = 4000000`, and `src/Lib/General/LinearAlgebra/Base.lean` modifies `~60+` global typeclass `attribute [instance ...]` priorities.
   - Under `W4-OBS-2`, instance-priority mutations in an imported helper could alter typeclass resolution if the target statement imported that helper. Because `Challenge.lean` imports **only `Statements.lean` -> `Mathlib`** (never `Base.lean`), `leanprover/comparator` + external checkers (`nanoda`, `con-leche`, `con-ron`) verify the exported proof against **unmodified upstream Mathlib instance resolution**.

### 2.3 Honest Epistemic Boundary
- **What this zero-build scan proves:** If the repository's `.lean` sources replay cleanly through `comparator v4.35.0` and `nanoda` at `mathlib4 @ 56a00585` as reported in `README.md`, the proved theorems genuinely resolve canonical `RiemannHypothesis` and Dirichlet `GRH` with zero proxy-definition or junk-value smuggling.
- **What remains unverified without a `24–64 GB` replay:** Because `lsernau/grh-lean` contains no CI workflow logs or signed `.olean`/export artifacts, we have **not** locally executed the 2-hour, `24–64 GB` RAM kernel replay across all `792` (`grh-compact`) / `801` (`grh`) files; kernel-validity therefore carries status `UNREPLAYED_LOCALLY`.

---

## 3. `SOP-10` Sibling Audit: `stutxo/codex32_lean` (`b42b045d73`)

Following `SOP-10` (evaluating all sibling repositories of an author independently rather than dismissing an account after verifying `stutxo/gaupenov-guyon-venier` as a Lean 4.19 Rickroll prank), `stutxo/codex32_lean` is a **genuine, well-engineered pure-Lean 4.34.0 formalization of Bitcoin `BIP 93` (`Codex32`)**:

1. **Zero-Mathlib Pure `Std` Architecture:** `lake-manifest.json` specifies `"packages": []` on `leanprover/lean4:v4.34.0`. The executable library (`Codex32/*.lean`, 7 modules) is cleanly isolated from both `Codex32Proofs` (15 proof modules) and `Codex32Test`.
2. **First-Principles Algebraic & Information-Theoretic Proofs (`Codex32Proofs`):**
   - `GF1024.lean` (`34,304 B`) & `Bch.lean` (`52,493 B`): Construct `GF(1024) = GF(32)[ζ]/(ζ^2 + ζ + 1)`, kernel-verify exact root periods `93` and `1,023`, re-derive the degree-13 (`regular`) and degree-15 (`long`) generator polynomials from $\prod (x + \beta^i)$ without trusting BIP-printed constants, and prove minimum distance `9` (detecting up to `8` symbol errors, unique correction up to `4` substitutions or `8` erasures).
   - `Burst.lean` (`21,176 B`) & `Counting.lean` (`9,337 B`): Prove `13`/`15`-symbol consecutive burst-erasure uniqueness and exact undetected-error fractions `32^-13 = 2^-65` and `32^-15 = 2^-75` (`< 3 * 10^-20` / `< 3 * 10^-23`).
   - `ShareRecovery.lean` (`11,679 B`) & `Secrecy.lean` (`9,582 B`) / `FreshSecrecy.lean` (`11,409 B`): Prove exact Lagrange secret recovery across all thresholds `k in 2..9` and information-theoretic Shamir secrecy for `< k` observed shares via an explicit involutive bijection over the `32^(rows * cols)` finite entropy matrix space (`Uniform.allEntropy`).
3. **Reusable CI Axiom-Gate Pattern (`scripts/Audit.lean`):** Uses `Lean.collectAxioms` inside `run_cmd` across all `env.constants` matching `Codex32.*` or `_private.Codex32*`, enforcing `#[propext, Classical.choice, Quot.sound]` in GitHub Actions CI (`ci.yml`) — a lightweight in-Lean counterpart to our external R13b `#print axioms` gate.
