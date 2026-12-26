# Palomar Registry Submission #6 — strassen-converse

**Status:** `READY_TO_SUBMIT`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/math0` on branch `palomar/strassen-converse` (no new repository)
**Commit:** `7de84f70e81c5034dd36358c085ca7a14d7758ab`
**Project directory:** `studies/strassen-positivstellensatz-converse`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/math0` |
| Commit | `7de84f70e81c5034dd36358c085ca7a14d7758ab` |
| Comparator configuration | `studies/strassen-positivstellensatz-converse/comparator.json` |
| Project directory | `studies/strassen-positivstellensatz-converse` |
| Formalization metadata | `studies/strassen-positivstellensatz-converse/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) formalisation of constructive rational Farkas duality and exact finite-profile, finite-move-cone, and fixed finite-power catalytic Strassen Positivstellensatz converses. Every theorem in Challenge.lean is stated directly over Lean's core Init types (Nat, Int, Rat, Fin, Bool) with no custom number encoding in the public interface; an internal constructive proof core over unreduced rationals (four modules, 260 authored theorems / 1,016 kernel declarations) uses strictly [propext, Quot.sound] with zero Classical.choice, and a verified ordered-field isomorphism bridges it to Init Rat (introducing Classical.choice on 19 of the 20 exported theorems via Lean's core Rat library). The formalisation proves rational spectral soundness for catalytic and asymptotically amortised domination on arbitrary preordered semirings, certified rational Fourier-Motzkin elimination giving strong Farkas dichotomy, conic duality, and cleared-denominator natural-cone duality, and exact spectral classifications and Positivstellensatz converses on N[Z/2Z], N^4, finite catalytic move cones, and arbitrary fixed Kronecker powers r : Nat. It also includes kernel-checked rank-7 (Strassen) and rank-8 (naive) 2 x 2 matrix-multiplication factorisations with strict power separation 7^k < 8^k, exact Boolean Kronecker-identity sum-rank additivity at derange3 = J_3 - I_3, a sharp two-move Pareto boundary, and five obstructions isolating necessity of the catalyst, catalyst positivity, nonnegativity, submultiplicativity, and rational scaling. Every converse here is strictly for finite-dimensional profiles, finite rational move cones, and fixed finite powers; Strassen's infinite-dimensional real asymptotic spectrum theorem for abstract tensor semirings is not proved, and classical Farkas duality and Strassen's rank-7 decomposition carry no claim of priority beyond this formal presentation.
```

---
Reference outside the Notes box (do not paste): Finite-Profile Catalytic Strassen Positivstellensatz Converse and Constructive Rational Farkas Duality. 20 audited theorems; Apache-2.0; permitted_axioms ["propext", "Classical.choice", "Quot.sound"] (`concrete_semirings_valid` uses `[propext, Quot.sound]`; 4 constructive core modules / 1,016 kernel decls use strictly `[propext, Quot.sound]` with zero `Classical.choice`).
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49500920723
- Self-contained CI: https://github.com/Foundation-0/math0/actions/runs/49500920171
