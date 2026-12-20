## Summary

Adds `studies/adversarial-frobenius-deletion-threshold/`: a standalone Pure-`Init` Lean 4.36.0 development (9 public theorems, zero Mathlib imports) with an exact-integer Python verification script establishing the sharp maximum Frobenius number for the generator set $\{m\}\cup\{hm+1,\ldots,hm+D+t\}$ after any $t$ adversarial deletions.

## Theorem

Let $1\le t<D$, $m>D+t$, and $h\ge 1$. Keep $m$ and delete any $t$ of the remaining generators. Write
$m-2=(K-1)D+s$ with $0\le s<D$, and set
$q=t$ if $K\le 3$ and $q=\min\bigl(t,\lfloor s/(K-3)\rfloor\bigr)$ if $K>3$. Then the exact maximum Frobenius number over all deletion patterns is
$$
F_{\max}=Khm+2q-1.
$$
An explicit maximiser retains precisely the positive offsets $W=[\max(1,q),D+q]\setminus\{2q-1\}$. The statements `upper` and `sharp` in `Erasure` provide matching universal coverage above the threshold and an obstruction one below it, while `threshold` packages both for arbitrary admissible parameters.

## Verification

- **Lean 4.36.0 (`lean -DwarningAsError=true`):** exit 0, zero warnings, `import Init` only; zero `sorry`, custom axioms, `native_decide` or `partial`.
- **Axiom audit:** all 9 public theorems depend on a subset of `[propext, Classical.choice, Quot.sound]` (`Erasure.pad` depends on no axioms).
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit 0.
- **Exact Python (`verify_adversarial_frobenius.py`):** Dijkstra Apéry minima confirm 1,240 parameter cases and 519,182 deletion patterns, with negative controls for endpoint-only formulas and loss of finiteness at the density boundary. Zero floats, zero AST `Assert` nodes; output `1240 cases, 519182 patterns passed` is byte-identical across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Files

- `studies/adversarial-frobenius-deletion-threshold/AdversarialFrobenius.lean`
- `studies/adversarial-frobenius-deletion-threshold/verify_adversarial_frobenius.py`
- `studies/adversarial-frobenius-deletion-threshold/README.md`
- `studies/adversarial-frobenius-deletion-threshold/manifest.json`

## Novelty

Ritter (1997) and Elizeche–Tripathi (2026) study related deletion problems preserving Frobenius numbers. Literature searches found no matching maximum formula. Publication priority remains unverified; not peer reviewed.
