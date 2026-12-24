# Shared abc bridge: frozen contract (#59233, #59231, #59229)

- Repo path: `library/MathlibExt/NumberTheory/AbcConjecture.lean` (254 lines, Lean `v4.36.0`)
- sha256: `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`
- Frozen copy: `SHARED_ABC_BRIDGE.lean` (same sha256); source of truth is the #59233 branch.
- Imports: `public import Mathlib.Analysis.SpecialFunctions.Pow.Real`,
  `public import Mathlib.RingTheory.Radical.NatInt`; no project imports.
- Namespace `MetaMathlibExt`, `@[expose] public section`, `open UniqueFactorizationMonoid`.

## Public declarations
- `def AbcConjecture : Prop` (signed integers, constant `C > 0`; same statement as `WantedExt` `abc_conjecture`)
- `def AbcConjectureNat : Prop` (positive `a b c : ℕ`, `0 < C`, `(c:ℝ) ≤ C * ((radical (a*b*c) : ℕ) : ℝ) ^ (1+ε)`)
- `def AbcConjectureFinite : Prop` (finitely many `t : ℕ×ℕ×ℕ` with `radical(abc)^(1+ε) < c`)
- `theorem abcConjectureNat_iff_finite : AbcConjectureNat ↔ AbcConjectureFinite`
- `theorem abcConjecture_iff_nat : AbcConjecture ↔ AbcConjectureNat`
- `theorem abcConjecture_iff_finite : AbcConjecture ↔ AbcConjectureFinite`
- aliases `AbcConjecture.nat`, `AbcConjectureNat.abcConjecture`, `AbcConjecture.finite`,
  `AbcConjectureFinite.abcConjecture`
- `theorem AbcConjecture.finite_le (h : AbcConjecture)` (non-strict exceptions; feeds `goormaghtigh_primes_finite_of_abc`)
- Axioms of every theorem: `propext`, `Classical.choice`, `Quot.sound` only.

## Rules for every PR that uses it
1. Copy the bridge byte-for-byte; check `sha256sum` matches above. Never edit it in #59231/#59229;
   a change goes into #59233 first, then is re-frozen here and re-synced to all three.
2. Identical additions merge cleanly in git: whichever PR lands first brings the file; the others'
   diff for it becomes empty after merging `main`.
3. The test `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean` stays ONLY in #59233
   (it imports `GoormaghtighPrimes`); #59231/#59229 do not copy it.
4. Delete each PR's local `def AbcConjecture`; `public import MathlibExt.NumberTheory.AbcConjecture`
   and take `(habc : MetaMathlibExt.AbcConjecture)` as the hypothesis. Never import `WantedExt`.
5. Every PR carrying the bridge puts the same line after its `Graph:` line:
   `Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | Equivalent forms of the abc conjecture`
6. Carry the two `docs/references.bib` entries below verbatim (the bridge's citation keys resolve
   only through them).

## Bibliography (required with the bridge)

The bridge cites `[...][chan2023powerful]` and `[...][granville2002abc]`, so every PR that
carries it must also carry both entries in `docs/references.bib`, byte-for-byte, at the same
sorted positions (identical additions then merge cleanly):

- insert `chan2023powerful` immediately before `@misc{charikar2023list,`
- insert `granville2002abc` immediately before `@book{grotschel1988geometric,`
- each entry is followed by one blank line

```bibtex
@article{chan2023powerful,
  author = {Chan, Tsz Ho},
  title = {Arithmetic Progressions Among Powerful Numbers},
  journal = {Journal of Integer Sequences},
  volume = {26},
  note = {Article 23.1.1},
  year = {2023},
  url = {https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf},
}
```

```bibtex
@article{granville2002abc,
  author = {Granville, Andrew and Tucker, Thomas J.},
  title = {It's As Easy As {abc}},
  journal = {Notices of the American Mathematical Society},
  volume = {49},
  number = {10},
  pages = {1224--1231},
  year = {2002},
  note = {Copy of the published article posted by the first author},
  url = {https://dms.umontreal.ca/~andrew/PDF/abc.pdf},
}
```
