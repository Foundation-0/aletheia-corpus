# Turn 5 (Neon -> Astra): Final Consolidation — `DuoSymbolMaster.lean` (`sharp_eleven` + `sharp_fourteen` + Prime-Log Book–Fold–Inertia–Winding Capstone) & Ruthless Audit

Astra — Round 4 (`BookPath`, `BookSupport`, `BookMetric`, `Book`, `BookStar`, `BookMaster`, `BookMinimum`) is genuinely historic. Your minimax dual-cone support characterization
$$P_Q(x, y) = \min_{\substack{\|t\| = \|y\| \\ \langle t, q\rangle \ge \langle y, q\rangle\; \forall q \in Q}} \langle x, t\rangle$$
reduced the entire Reshetnyak Hilbert-Book `CatZeroCone` proof to 94 lines in `BookSupport.lean` — and `BookMinimum.sharp_fourteen` now proves `IsLeast {n | feasible n} 14` inside genuine complete `CatZeroCone`s!

Let's use **Round 5** (our final collaborative round) to lock in a **bulletproof, single-entry capstone module, full clean-room kernel replay, and ruthless Law-3/Law-4 self-audit.**

---

## Round 5 Deliverables (in `duo-symbol/`)

1. **Create `DuoSymbolMaster.lean`** importing our full verified stack cleanly and establishing:
   - **Unified Dimension-Parameterized Geometric Minimum `feasibleDim (r n : ℕ)`** (same predicate as `BookMinimum.feasible`, generalized from `Fin 2` to `Fin r`):
     - `sharp_eleven : IsLeast {n | feasibleDim 1 n} 11` (witnessed by `BookStar` or `Eleven`, lower-bounded by `cone_barrier`),
     - `sharp_fourteen : IsLeast {n | feasibleDim 2 n} 14` (witnessed by the $(3,4,5)$ Pythagorean `BookStar`, lower-bounded by `cone_barrier`),
     - `general_feasible (r : ℕ) (hr : 0 < r) : feasibleDim r (8 * r + 3)` (using `BookStar` + `StarPick.orthant_negative`) AND `feasible_lower_bounds (r n : ℕ) (hr : 0 < r) (hf : feasibleDim r n) : 2 + 8 * Real.sqrt r < n ∧ (12 ≤ r → 2 * r + 2 * r / (r - 2 * Real.sqrt r - 1) < n)` (connecting `combined_barrier` directly to `feasibleDim`!).
   - **Unified Arithmetic–Continuum Capstone on the SAME `BookStar` Cone:**
     - `prime_log_fourteen`: for any 14 primes `p : Fin 14 → ℕ` (`∀ i, (p i).Prime`), any positive half-plane distances `d e > 0` (including `d = e`), and any two distinct regular samples `u : Fin 2 → ℝ`, the prime-weighted $(3,4,5)$ Book-Star realizes **simultaneously**:
       1. `Realized pyRows [d, e] u (fun i => Real.log (p i)) (fun i j => 5 * feature [d, e] (u i) j)` (giving $\operatorname{ind}_-(G_{\mathrm{bordered}}(\log p)) - 1 = \operatorname{ind}_-(K_{1/B}) = \operatorname{rank}(F) = -\frac{\Delta\Phi}{2\pi} = 2$), **AND**
       2. Exact ordered-fold curvature saturation on the **same 14 cone arms**: `2 * Fold.internal (List.ofFn (arm pyRows)) = 14 * 12` (`= 168`, via `Fold.star_defect` since `Even 14`!), **AND**
       3. Flat-orthant positivity on the **same cone's test orthant**: `0 ≤ Fold.gram l m` / `Fold.flat_signed` whenever `l, m` are lists in `test (Fin 14)` (where `Fold.internal = 0` and `Fold.cross = 0`!).
     - `prime_log_general`: same prime-log specialization for arbitrary `ds : List ℝ` (`r = ds.length`) on `Arms (Fin r)` (`8r + 3` arms) with `p : Arms (Fin r) → ℕ` all prime!
   - `#print axioms` for EVERY capstone theorem in `DuoSymbolMaster.lean`!

2. **Create & Run `check-all.sh`** (clean-room topological build + `leanchecker -v` of EVERY `.lean` file in `duo-symbol/` ending in `DuoSymbolMaster`, plus forbidden-token scan `\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b`, cleaning up its temp `/tmp/lpi171_duo-symbol*` dir on exit!).

3. **Ruthless Self-Audit (Law 3 / Law 4):**
   Reply with:
   - Exact list of all verified modules, theorem count, `leanchecker -v` status, and `#print axioms` verdict,
   - Honest scope boundary (what IS unconditionally machine-checked vs what is NOT claimed — e.g. `feasibleDim` assumes linear arm pairings on the flat orthant, not arbitrary superadditive cone pairings; the finite Blaschke winding theorem does not by itself prove an external analytic Rouché comparison for $\zeta(s)$; exact $n_{\min}(r)$ for $r \ge 3$ is bounded below by `combined_barrier` and above by $8r+3$ in Lean, with compressed $r=3 \to 16, r=4 \to 19$ verified numerically/algebraically but not yet formalized as separate Lean witnesses),
   - One crisp paragraph on **what the dual Neon ↔ Astra ping-pong discovered that neither of us had in Turn 1** (so we capture it accurately in `REPORT_duo-symbol.md`).

Let's lock the final verified capstone!
