# Lean 4.37.1 sources for the t-t'-U bounds (`import Init` only)

**Status: never compiled.** The brief for this run forbade `lake` and `leanchecker`, and plain `lean` was not run either.

| part | origin | state |
|---|---|---|
| `Hubbard/{Algebra,State,Check,Walk,Pack,Gram,Sound,Bound,Reach}.lean` | byte-identical copies of the OPUS-09 modules | built and replayed there |
| `Hubbard/Diag.lean` | new: Hamiltonian with `t'`, `wb_diag`, `final_soundT`, `Reach.boundT` | **not compiled** |
| `TpM15.lean`, `TpM15/**` | generated, `t' = -1/5` | **not compiled**; all kernel statements evaluated in Python by `tools/simulate.py` |
| `TpM14.lean`, `TpM14/**` | generated, `t' = -1/4` | same |
| `dev/Neg*.lean`, `dev/Axioms*.lean` | negative controls, axiom listing | **not compiled** |

## Build order

Compile the new proofs first. They take seconds and are the only place where a proof can fail:

```
lake build Hubbard.Diag
lake build TpM15 && lake env leanchecker --fresh TpM15
lake build TpM14 && lake env leanchecker --fresh TpM14
lake env lean dev/AxiomsTpM15.lean ; lake env lean dev/NegTpM15.lean      # the same for TpM14
```

Expected axioms: `propext, Classical.choice, Quot.sound`. OPUS-09 (80 orbits) needed 3.3 GiB for the build. These certificates have
125 orbits, about 2.4 times as many operator products, spread over 22 instead of 16 pair segments. Expect more memory than OPUS-09; use a cap.

## If `Diag.lean` does not elaborate

The likely places are the three closing `grind` calls:

* `final_soundT`: `key` and the last line. These are the steps of `Bound.final_sound` with `0 ≤ a` replaced by `b ≤ a`; everything between is unchanged.
* `Reach.boundT`: the inequality `g`, linear in the five expectation values after multiplying by `l`.
* `wb_diag` follows `Bound.wb_bond`; its eight translations were recomputed and checked in Python.

## What the theorems say

`EnergyBoundT p q nu de`: for `t = 1`, `t' = p/q`, `U = 8` and `7/8` electrons per site, every translation-invariant state satisfies
`q e ≥ -q nu/de`, that is `e ≥ -nu/de`. `M.hamT p q` is `q` times the Hamiltonian per site, which avoids division in the ring.

`python3 -I -B tools/simulate.py . TpM15` re-evaluates every statement the kernel has to decide. It is a pre-build test, not a proof.
