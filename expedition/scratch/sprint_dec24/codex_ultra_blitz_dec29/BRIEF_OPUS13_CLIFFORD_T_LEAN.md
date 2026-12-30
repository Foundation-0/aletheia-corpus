ALETHEIA-SCOPE: pure-lean

# Pure-`Init` Lean 4.37.1 Formalization of Exact Clifford+T Arithmetic Circuit Equivalences

## Scope & Hardware Guard
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean`
- Proof inputs (READ-ONLY):
  - `inputs/lean_handoff_bundle.json` (58,385 B, SHA-256 `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`)
  - `inputs/LEAN_HANDOFF_SPEC.md` (read this entire specification FIRST!)
- Pure mathematics and formal verification in Lean 4.37.1 (`only import Init`, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`). CPU only.
- **CRITICAL LEAN 4.37.1 CLI SAFETY:** NEVER run `leanchecker --help` or `leanchecker --version`! Use `lake env leanchecker --fresh <Module>` ONLY.
- **CRITICAL MEMORY & LOCK DISCIPLINE:**
  - Wrap EVERY `lake build` and `lake env leanchecker --fresh` command inside:
    `flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c '...'`
  - Enforce an 8 GiB memory ceiling (`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` if available, else `LEAN_NUM_THREADS=4` and monitor RSS via `/usr/bin/time -v`), targeting `< 60 s` and `< 4 GiB` per segment!
  - Make every verified segment opaque (`theorem`, not reducible `def`) to downstream modules so proof composition stays tiny and fast.

## Exact Mathematical Goal
Formalize and kernel-verify in pure-`Init` Lean 4.37.1 ALL FIVE exact unitary amplitude equivalences specified in `inputs/LEAN_HANDOFF_SPEC.md` over the exact cyclotomic ring $\mathbb{Z}[\omega]$ ($\omega^4 = -1$, clearing $\sqrt{2} = \omega - \omega^3$) with **zero extra ancilla wires, zero measurements, arbitrary $n$-bit inputs $x, y < 2^n$, and exact equality including global phase**:

```lean
wellFormed n ref ∧ physical n ops ∧
cost n ops = (t, d, c, 0) ∧ measurements ops = 0 ∧
(∀ x y : Nat, x < 2^n → y < 2^n → amp n ops x y = amp n ref x y)
```

| index | theorem | wires $n$ | ref gates | physical gates | $(t, d, c, \text{extra})$ |
|---:|---|---:|---:|---:|---|
| 0 | `u14_adder_exact` | 36 | 113 | 348 | `(90, 25, 238, 0)` |
| 1 | `u14_com_exact` | 24 | 95 | 312 | `(67, 27, 203, 0)` |
| 2 | `opt_adder_exact` | 36 | 113 | 307 | `(79, 20, 208, 0)` |
| 3 | `opt_com_exact` | 24 | 95 | 229 | `(67, 16, 120, 0)` |
| 4 | `opt_gf4_exact` | 12 | 33 | 221 | `(39, 4, 138, 0)` |

(Note: you may keep clean canonical theorem names such as `u14_adder_exact`, `u14_com_exact`, `adder10_79_20_208_exact`, `com7_67_16_120_exact`, `gf4_39_4_138_exact` — avoid internal workspace codenames in exported Lean declarations so the project ships cleanly to `Foundation-0/math0`!)

## Required Proof Architecture (follow `inputs/LEAN_HANDOFF_SPEC.md` strictly)
1. **Exact Cyclotomic Ring & Unitary Semantics (`CliffordT/Cyclotomic.lean`, `CliffordT/Semantics.lean`):**
   - Exact representation of $\mathbb{Z}[\omega]$ ($\omega^4 = -1$, $\sqrt{2} = \omega - \omega^3$) with proved ring laws and exact `amp n gs x y` defined directly on literal gate lists (`h, x, cx, t, tdg, s, sdg, z` + reference `ccz`), with NO unchecked array defaults, NO clean-wire assumption, NO postselection, NO modulo-global-phase relaxation.
   - Prove exact `cost n ops = (t, d, c, 0)`, `measurements ops = 0`, `wellFormed n ref`, and `physical n ops` directly on the literal gate lists.
2. **Proved Reflection Soundness (`CliffordT/PathSum.lean`, `CliffordT/ANF.lean`, `CliffordT/CarryBijection.lean`, `CliffordT/Checker.lean`):**
   - Prove path-sum expansion by list induction (including right-composition with `H` on wire 19 and $H^2 = I$ cancellation for the two comparator circuits).
   - Prove exact mod-8 phase-polynomial parity expansion by XOR induction (`x ⊕ y = x + y - 2xy`), verifying degree-$\le 3$ polynomial coefficients without division via subset evaluation / bit-plane packing.
   - Prove two-path elimination `(1 + (-1)^(y ⊕ XOR F)) / 2 = [y = XOR F]` and exact residual cancellation (including the 63 weight-4 residual terms in row 3 after 6 reverse substitutions).
   - Prove the carry bijection (surjectivity and bijectivity by forward induction) and Boolean ANF equivalence between the eliminated candidate suffix and the framed reference circuit.
   - Prove that every segmented checker acceptance implies the exact `amp n ops x y = amp n ref x y` theorem — zero trust in the Python data generator!
3. **Closed Literal Data & Segmented Kernel Verification (`CliffordT/Data/*.lean`, `CliffordT/Run/*.lean`, `CliffordT.lean`):**
   - Write a deterministic Python generator `gen_lean_data.py` (stdlib only, exact big-integer parsing since masks exceed 53 bits!) that reads `inputs/lean_handoff_bundle.json` and emits literal Lean modules split along the bundle's `chunks` boundaries so every segment builds cleanly under `60 s` and `4 GiB`.
   - Confirm regenerating `CliffordT/Data/*` from `inputs/lean_handoff_bundle.json` produces byte-identical Lean files.
4. **Full Verification & Adversarial Negative Controls:**
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`:
     * Clean build from empty `.lake/`: `lake build CliffordT` -> RC=0, 0 warnings!
     * Kernel replay: `lake env leanchecker --fresh CliffordT` -> RC=0!
     * `#print axioms` on ALL FIVE headline theorems + the general soundness theorem -> ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), ZERO `sorryAx` / `Lean.ofReduceBool` / `native_decide`!
     * Write `dev/Neg.lean` with at least 6 negative controls (altered T-sign, flipped mask bit, wrong target wire, wrong H count, altered claimed `(t, d, c)` cost by 1, missing residual term) and verify the kernel rejects ALL 6 (`false`)!
   - Record wall times, peak RSS, `#print axioms`, `leanchecker --fresh` output, negative controls, and `SHA256SUMS` (excluding `.lake/`).
   - Do NOT commit or push to GitHub yet — leave clean staging-ready files and write a comprehensive report to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean/OPUS13_CLIFFORD_T_LEAN_REPORT.md`
     covering exact theorems, timing/RSS table per build/replay step, axiom audit, negative controls, Law-4 scope boundaries, and exact `SHA256SUMS` manifest ready for `Foundation-0/math0`.
