# Local Zero-Trust Lean 4.36.0 Verification Receipt — lsernau/abc-lean @ 6b1a33c
- Timestamp UTC: 2026-12-18T22:11:32Z
- Toolchain: leanprover/lean4:v4.36.0
- Lean binary: Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

- `lake build Statements`: rc=0 (63s)
- `lake build Theorems.Abc`: rc=0 (934s)
- `lake build Theorems.Riemann`: rc=0 (139s)
- `lake build Theorems.SumProduct`: rc=0 (260s)

## Independent `#print axioms` Output
```
'Theorems.abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.abc_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.abc_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.generalizedRiemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.erdos_szemeredi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent `leanchecker --fresh` Output
