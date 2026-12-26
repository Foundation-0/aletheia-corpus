# Shared abc bridge: full contract and usage

Repo path `library/MathlibExt/NumberTheory/AbcConjecture.lean`,
sha256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`
(frozen copy `SHARED_ABC_BRIDGE.lean`). Rules: see `SHARED_CONTRACT.md`.

## Module surface

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section
namespace MetaMathlibExt
open UniqueFactorizationMonoid
```

## Exact public signatures

```lean
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, a + b = c → Int.gcd a b = 1 →
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) ≤
      C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, (p : ℝ)) ^ (1 + ε))

def AbcConjectureNat : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

def AbcConjectureFinite : Prop :=
  ∀ ε : ℝ, 0 < ε → {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    t.1.Coprime t.2.1 ∧ ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε) < t.2.2}.Finite

theorem abcConjectureNat_iff_finite : AbcConjectureNat ↔ AbcConjectureFinite
theorem abcConjecture_iff_nat : AbcConjecture ↔ AbcConjectureNat
theorem abcConjecture_iff_finite : AbcConjecture ↔ AbcConjectureFinite

alias ⟨AbcConjecture.nat, AbcConjectureNat.abcConjecture⟩ := abcConjecture_iff_nat
alias ⟨AbcConjecture.finite, AbcConjectureFinite.abcConjecture⟩ := abcConjecture_iff_finite
--   AbcConjecture.nat    : AbcConjecture → AbcConjectureNat
--   AbcConjecture.finite : AbcConjecture → AbcConjectureFinite

theorem AbcConjecture.finite_le (h : AbcConjecture) : ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      ((∏ q ∈ (t.1 * t.2.1 * t.2.2).primeFactors, (q : ℝ)) ^ (1 + ε) ≤ (t.2.2 : ℝ))}.Finite
```

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
`AbcConjecture` is word-for-word the statement of `WantedExt`'s `MetaMathlibExt.abc_conjecture`;
nothing in `MathlibExt` may import `WantedExt`, so it is a hypothesis, never a proof.

## Usage in #59229 (`ErdosPowerfulFromAbc.lean`, positive-constant form)

The local definition there is the positive form without `0 < K`, with `c` cast implicitly.
Delete it, import the bridge, keep `AbcConjecture` as the public hypothesis and unpack via `.nat`:

```lean
public import MathlibExt.NumberTheory.AbcConjecture
open MetaMathlibExt

theorem neighbor_bound (h_abc : MetaMathlibExt.AbcConjecture) : ... := by
  obtain ⟨K, hK0, hK⟩ := h_abc.nat (1 / 3) (by norm_num)
  -- hK : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
  --        (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / 3)
  ...
```

`hK0 : 0 < K` is extra and may be ignored (unused-hypothesis findings apply only to binders).

## Usage in #59231 (`ErdosPowerfulBlocksFromAbc.lean`, finite-exception form)

The local definition there uses `{a, b, c}` pairwise coprime and `primeFactors.prod id`.
Delete it, import the bridge, and unpack via `.finite`:

```lean
public import MathlibExt.NumberTheory.AbcConjecture
open MetaMathlibExt

theorem abc_gap_bound (habc : MetaMathlibExt.AbcConjecture) {δ : ℝ} (hδ : 0 < δ) : ... := by
  obtain ⟨M, hM⟩ := ((habc.finite (δ / 3) (by positivity)).image fun t => t.2.2).bddAbove
  -- membership needs: 0 < a, 0 < b, a + b = c, a.Coprime b,
  --   ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + δ / 3) < c
  ...
```

Conversions: pairwise coprimality of `{a, b, c}` gives `a.Coprime b`, and conversely `a.Coprime b`
with `a + b = c` gives it (`Nat.coprime_add_self_right`). For the radical use
`Nat.radical_eq_prod_primeFactors` (and `Nat.cast_prod` for the real-valued product).

## PR description lines for the bridge (identical in every PR that carries it)

```
Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | Equivalent forms of the abc conjecture
```

The `Graph:` line names no `af_…` page for the bridge: assuming abc does not prove the
`abc-conjecture` target page, so list `new` only.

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
