import Ising.Shared.Strips.Bonds.BondAmp

/-!
# Chain sums of weights and the attachment of a cubic vertex

Finite algebra behind the caterpillar witness (L9). For a weight `w` on the finite subsets of a
type (with `w ∅ = 1`), `chainGain w = w / (1 - w)` is the corresponding gain and

`depthSum w F = chainSum (chainGain w) F / (1 - w F)`

is the "depth form" of the chain sum: formally `depthSum w F = Σ_k ∏_{t ≥ 1} w {a ∈ F | k a ≥ t}`,
the sum over all depth functions `k : F → ℕ`. It is characterised by
`depthSum w F = Σ_{F' ⊆ F} w F' * depthSum w F'` (`depthSum_eq_sum_powerset`). No infinite sum
occurs in this file: all statements are identities in a field, proved from this recursion.

The main statement is `chainSum_attach`. A set `T` with a marked element `e` is enlarged by two
new elements `l` (a pendant leg) and `e'` (the next spine edge) that meet `e` in a vertex of
degree three: for `F ⊆ T` the weight is multiplied by `q` for a new element that is alone at
the vertex, by `1` for a new element that joins `e`, and the pair `l, e'` gets `q` in both cases;
in addition `e'` carries a mark `x`. Then the chain sum of `T ∪ {l, e'}` is `2qx / (1 - qx)²`
times the chain sum of `T` for the weight in which the mark `qx` is moved to `e`, plus a term with
the factor `1 - w T * (q * x)`. In the resonant case `w T * (q * x) = 1` only the first term
survives (`chainSum_attach_resonant`): this is the step of the spine transfer of the caterpillar
at a root of unity.
-/

open Finset

namespace Ising3D

section ChainAttach

variable {α K : Type*} [DecidableEq α]

/-- The chain sum of a one-element set is `1`: the only chain is `∅ ⊂ {a}`. -/
theorem chainSum_singleton [CommSemiring K] (G : Finset α → K) (a : α) :
    chainSum G {a} = 1 := by
  have hs : ({a} : Finset α).ssubsets = {∅} := by
    ext s
    simp [Finset.mem_ssubsets, Finset.ssubset_singleton_iff]
  rw [chainSum_of_ne_empty G (Finset.singleton_nonempty a).ne_empty, hs]
  simp [chainSum_empty]

variable [Field K]

/-- The gain `w / (1 - w)` of a weight `w` on finite sets. -/
noncomputable def chainGain (w : Finset α → K) (F : Finset α) : K := w F / (1 - w F)

/-- The depth form of the chain sum of the weight `w`: `depthSum w ∅ = 1` and
`depthSum w F = chainSum (chainGain w) F / (1 - w F)` for `F ≠ ∅`. Formally it is the sum over
the depth functions `k : F → ℕ` of `∏_{t ≥ 1} w {a ∈ F | k a ≥ t}`. -/
noncomputable def depthSum (w : Finset α → K) (F : Finset α) : K :=
  if F = ∅ then 1 else chainSum (chainGain w) F / (1 - w F)

/-- The depth sum of the empty set is `1`. -/
theorem depthSum_empty (w : Finset α → K) : depthSum w ∅ = 1 := by
  simp [depthSum]

/-- The depth sum of a non-empty set is the chain sum of the gains divided by `1 - w F`. -/
theorem depthSum_of_ne_empty (w : Finset α → K) {F : Finset α} (hF : F ≠ ∅) :
    depthSum w F = chainSum (chainGain w) F / (1 - w F) := by
  simp [depthSum, hF]

/-- The chain sum of the gains of `w` is the sum of `w F' * depthSum w F'` over the proper
subsets (the recursion of `chainSum` on the last step, in depth form). -/
theorem chainSum_chainGain_eq_sum (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α}
    (hF : F ≠ ∅) :
    chainSum (chainGain w) F = ∑ F' ∈ F.ssubsets, w F' * depthSum w F' := by
  rw [chainSum_of_ne_empty _ hF]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  by_cases h : F' = ∅
  · simp [h, hw0, chainSum_empty, depthSum_empty]
  · simp only [h, ↓reduceIte, depthSum_of_ne_empty w h, chainGain]
    ring

/-- The recursion of the depth sum: `(1 - w F) * depthSum w F` is the sum of
`w F' * depthSum w F'` over the proper subsets `F'` of `F`. -/
theorem one_sub_mul_depthSum (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} (hF : F ≠ ∅)
    (hwF : w F ≠ 1) :
    (1 - w F) * depthSum w F = ∑ F' ∈ F.ssubsets, w F' * depthSum w F' := by
  rw [← chainSum_chainGain_eq_sum w hw0 hF, depthSum_of_ne_empty w hF]
  have h : (1 - w F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hwF)
  field_simp

/-- The recursion of the depth sum over all subsets:
`depthSum w F = Σ_{F' ⊆ F} w F' * depthSum w F'`. -/
theorem depthSum_eq_sum_powerset (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α}
    (hwF : F ≠ ∅ → w F ≠ 1) :
    depthSum w F = ∑ F' ∈ F.powerset, w F' * depthSum w F' := by
  by_cases hF : F = ∅
  · simp [hF, hw0, depthSum_empty]
  · have h := one_sub_mul_depthSum w hw0 hF (hwF hF)
    rw [Finset.ssubsets] at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self F), ← h]
    ring

/-- The depth sum of `F` only depends on the weights of the non-empty subsets of `F`. -/
theorem depthSum_congr {w w' : Finset α → K} {F : Finset α}
    (h : ∀ F', F' ⊆ F → F' ≠ ∅ → w F' = w' F') : depthSum w F = depthSum w' F := by
  by_cases hF : F = ∅
  · rw [hF, depthSum_empty, depthSum_empty]
  · rw [depthSum_of_ne_empty w hF, depthSum_of_ne_empty w' hF, h F Finset.Subset.rfl hF]
    congr 1
    refine chainSum_congr fun F' hF' hne ↦ ?_
    rw [chainGain, chainGain, h F' hF'.subset hne]

/-- The sum of `w F' * depthSum w F'` over the proper subsets of `F`, in closed form. -/
theorem sum_erase_powerset_depthSum (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α}
    (hwF : F ≠ ∅ → w F ≠ 1) :
    ∑ F' ∈ F.powerset.erase F, w F' * depthSum w F' = depthSum w F - w F * depthSum w F := by
  have h := depthSum_eq_sum_powerset w hw0 hwF
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self F)] at h
  linear_combination -h

/-- The recursion of the depth sum of `insert h F`, split according to whether the subset
contains the new element `h`. -/
theorem depthSum_insert_eq_sum (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} {h : α}
    (hh : h ∉ F) (hnd : ∀ B, B ⊆ insert h F → B ≠ ∅ → w B ≠ 1) :
    depthSum w (insert h F) =
      depthSum w F + ∑ F' ∈ F.powerset, w (insert h F') * depthSum w (insert h F') := by
  have e1 := depthSum_eq_sum_powerset w hw0 (F := insert h F)
    (fun hne ↦ hnd _ Finset.Subset.rfl hne)
  rwa [Finset.sum_powerset_insert hh, ← depthSum_eq_sum_powerset w hw0
    (fun hne ↦ hnd F (Finset.subset_insert h F) hne)] at e1

/-- **Pendant factor.** If a new element `h` multiplies the weight of every subset of `F` by a
constant `τ`, the depth sum of `insert h F` is the depth sum of `F` divided by `1 - τ`
(formally: the depth of `h` is summed independently, `Σ_c τ^c = 1 / (1 - τ)`). -/
theorem depthSum_insert_of_mul (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} {h : α}
    (hh : h ∉ F) (τ : K) (hmul : ∀ F', F' ⊆ F → w (insert h F') = w F' * τ)
    (hnd : ∀ B, B ⊆ insert h F → B ≠ ∅ → w B ≠ 1) :
    depthSum w (insert h F) = depthSum w F / (1 - τ) := by
  induction F using Finset.strongInduction with
  | H F ih =>
    have hτ : τ ≠ 1 := by
      have h1 := hnd (insert h ∅) (Finset.insert_subset_insert h (Finset.empty_subset F))
        (Finset.insert_nonempty h ∅).ne_empty
      rwa [hmul ∅ (Finset.empty_subset F), hw0, one_mul] at h1
    have h1τ : (1 - τ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
    have hF1 : F ≠ ∅ → w F ≠ 1 := fun hne ↦ hnd F (Finset.subset_insert h F) hne
    have htop : w (insert h F) ≠ 1 :=
      hnd _ Finset.Subset.rfl (Finset.insert_nonempty h F).ne_empty
    have e1 := depthSum_insert_eq_sum w hw0 hh hnd
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self F)] at e1
    have e2 : ∑ F' ∈ F.powerset.erase F, w (insert h F') * depthSum w (insert h F') =
        τ / (1 - τ) * ∑ F' ∈ F.powerset.erase F, w F' * depthSum w F' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      rw [Finset.mem_erase, Finset.mem_powerset] at hF'
      have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2, hF'.1⟩
      rw [ih F' hss (fun hm ↦ hh (hss.subset hm))
        (fun F'' hF'' ↦ hmul F'' (hF''.trans hss.subset))
        (fun B hB ↦ hnd B (hB.trans (Finset.insert_subset_insert h hss.subset))),
        hmul F' hss.subset]
      field_simp
    rw [e2, sum_erase_powerset_depthSum w hw0 hF1, hmul F Finset.Subset.rfl] at e1
    have hne : (1 - w F * τ) ≠ 0 := by
      rw [← hmul F Finset.Subset.rfl]
      exact sub_ne_zero.mpr (Ne.symm htop)
    rw [eq_div_iff h1τ]
    refine mul_left_cancel₀ hne ?_
    field_simp at e1
    linear_combination e1

/-- The termwise identity behind `depthSum_attach` and `chainSum_attach`. With
`R(F) = c(F ∪ {e'}) / (1 - q) + c(F ∪ {l}) / (1 - q x) - κ c(F) + δ c_M(F)`
(`κ = q x / (1 - q x)² + 1 / ((1 - q)(1 - q x))`, `δ = 2 q x / (1 - q x)²`), the contribution
`w F * (q x R(F)) + w(F ∪ {e'}) c(F ∪ {e'}) + w(F ∪ {l}) c(F ∪ {l})` of `F` to the recursion of
`c(· ∪ {l, e'})` equals its contribution to the recursions of the four terms of `R`. For
`e ∈ F` this is an identity of rational functions; for `e ∉ F` the three depth sums are
multiples of `c(F)` by `depthSum_insert_of_mul`. -/
theorem depthSum_attach_term (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} (e : α)
    {l e' : α} (q x : K) (hl : l ∉ F) (he' : e' ∉ F) (hq : q ≠ 1) (hqx : q * x ≠ 1)
    (hwl : ∀ F', F' ⊆ F → w (insert l F') = w F' * if e ∈ F' then 1 else q)
    (hwe : ∀ F', F' ⊆ F → w (insert e' F') = w F' * if e ∈ F' then x else q * x)
    (hndl : ∀ B, B ⊆ insert l F → B ≠ ∅ → w B ≠ 1)
    (hnde : ∀ B, B ⊆ insert e' F → B ≠ ∅ → w B ≠ 1) :
    w F * (q * x * (depthSum w (insert e' F) / (1 - q) + depthSum w (insert l F) / (1 - q * x)
          - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * depthSum w F
          + 2 * (q * x) / (1 - q * x) ^ 2 *
            depthSum (fun F' ↦ w F' * if e ∈ F' then q * x else 1) F))
        + w (insert e' F) * depthSum w (insert e' F)
        + w (insert l F) * depthSum w (insert l F) =
      (w (insert e' F) * depthSum w (insert e' F) + w F * depthSum w F) / (1 - q)
        + (w (insert l F) * depthSum w (insert l F) + w F * depthSum w F) / (1 - q * x)
        - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * (w F * depthSum w F)
        + 2 * (q * x) / (1 - q * x) ^ 2 *
          ((w F * if e ∈ F then q * x else 1) *
            depthSum (fun F' ↦ w F' * if e ∈ F' then q * x else 1) F)
        - w F * depthSum w F := by
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have h1t : (1 - q * x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hqx)
  rw [hwl F Finset.Subset.rfl, hwe F Finset.Subset.rfl]
  by_cases heF : e ∈ F
  · simp only [heF, ↓reduceIte]
    field_simp
    ring
  · have heF' : ∀ F', F' ⊆ F → e ∉ F' := fun F' hF' hm ↦ heF (hF' hm)
    have hNe : depthSum w (insert e' F) = depthSum w F / (1 - q * x) := by
      refine depthSum_insert_of_mul w hw0 he' (q * x) (fun F' hF' ↦ ?_) hnde
      rw [hwe F' hF']
      simp only [heF' F' hF', ↓reduceIte]
    have hLe : depthSum w (insert l F) = depthSum w F / (1 - q) := by
      refine depthSum_insert_of_mul w hw0 hl q (fun F' hF' ↦ ?_) hndl
      rw [hwl F' hF']
      simp only [heF' F' hF', ↓reduceIte]
    have hMe : depthSum (fun F' ↦ w F' * if e ∈ F' then q * x else 1) F = depthSum w F := by
      refine depthSum_congr fun F' hF' _ ↦ ?_
      simp only [heF' F' hF', ↓reduceIte, mul_one]
    rw [hNe, hLe, hMe]
    simp only [heF, ↓reduceIte]
    field_simp
    ring

/-- **Attaching a cubic vertex, depth form.** Let `e` be a marked element and `l ≠ e'` two new
elements outside `F` such that, for every `F' ⊆ F`, the weight of `F'` is multiplied by
`q^{1 - [e ∈ F']}` when `l` is added, by `q^{1 - [e ∈ F']} x` when `e'` is added, and by `q x`
when both are added (the exponent of `q` is `|H| - [|H| + [e ∈ F'] ≥ 2]`: the three elements
`e, l, e'` meet in a vertex of degree three, and `e'` carries the mark `x`). If no non-empty
subset of `F ∪ {l, e'}` has weight `1`, then
`c(F ∪ {l, e'}) = c(F ∪ {e'}) / (1 - q) + c(F ∪ {l}) / (1 - q x)
  - (q x / (1 - q x)² + 1 / ((1 - q)(1 - q x))) c(F) + 2 q x / (1 - q x)² c_M(F)`,
where `c = depthSum w` and `c_M` is the depth sum of the weight `w F' * (q x)^{[e ∈ F']}`.
(Formally this is the identity
`Σ_{b,c ≥ 0} (qx)^b q^c q^{-med(a,b,c)} = n(a)/(1-q) + l(a)/(1-qx) - κ + 2qx (qx)^a/(1-qx)²`
with `n(a) = Σ_b (qx)^b q^{-min(a,b)}`, `l(a) = Σ_c q^{c - min(a,c)}`, paired with the
distribution of the depth `a` of `e`.) -/
theorem depthSum_attach (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} (e : α) {l e' : α}
    (q x : K) (hl : l ∉ F) (he' : e' ∉ F) (hle : l ≠ e')
    (hwl : ∀ F', F' ⊆ F → w (insert l F') = w F' * if e ∈ F' then 1 else q)
    (hwe : ∀ F', F' ⊆ F → w (insert e' F') = w F' * if e ∈ F' then x else q * x)
    (hwle : ∀ F', F' ⊆ F → w (insert l (insert e' F')) = w F' * (q * x))
    (hnd : ∀ B, B ⊆ insert l (insert e' F) → B ≠ ∅ → w B ≠ 1) :
    depthSum w (insert l (insert e' F)) =
      depthSum w (insert e' F) / (1 - q) + depthSum w (insert l F) / (1 - q * x)
        - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * depthSum w F
        + 2 * (q * x) / (1 - q * x) ^ 2 *
          depthSum (fun F' ↦ w F' * if e ∈ F' then q * x else 1) F := by
  induction F using Finset.strongInduction with
  | H F ih =>
    set wM : Finset α → K := fun F' ↦ w F' * if e ∈ F' then q * x else 1 with hwM
    -- the subsets of `F ∪ {l, e'}` that occur
    have hsubE : ∀ F', F' ⊆ F → insert e' F' ⊆ insert l (insert e' F) := fun F' hF' ↦
      (Finset.insert_subset_insert e' hF').trans (Finset.subset_insert l _)
    have hsubL : ∀ F', F' ⊆ F → insert l F' ⊆ insert l (insert e' F) := fun F' hF' ↦
      Finset.insert_subset_insert l (hF'.trans (Finset.subset_insert e' F))
    have hsubLE : ∀ F', F' ⊆ F → insert l (insert e' F') ⊆ insert l (insert e' F) :=
      fun F' hF' ↦ Finset.insert_subset_insert l (Finset.insert_subset_insert e' hF')
    have hsub0 : ∀ F', F' ⊆ F → F' ⊆ insert l (insert e' F) := fun F' hF' ↦
      hF'.trans ((Finset.subset_insert e' F).trans (Finset.subset_insert l _))
    have hq : q ≠ 1 := by
      have h1 := hnd _ (hsubL ∅ (Finset.empty_subset F)) (Finset.insert_nonempty l ∅).ne_empty
      rw [hwl ∅ (Finset.empty_subset F)] at h1
      simpa [hw0] using h1
    have hqx : q * x ≠ 1 := by
      have h1 := hnd _ (hsubLE ∅ (Finset.empty_subset F)) (Finset.insert_nonempty l _).ne_empty
      rw [hwle ∅ (Finset.empty_subset F)] at h1
      simpa [hw0] using h1
    have hl' : l ∉ insert e' F := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hle, hl⟩
    -- the weight with the mark moved to `e`
    have hwM0 : wM ∅ = 1 := by simp [hwM, hw0]
    have hwMnd : F ≠ ∅ → wM F ≠ 1 := by
      intro hne
      by_cases heF : e ∈ F
      · simp only [hwM, heF, ↓reduceIte, ← hwle F subset_rfl]
        exact hnd _ subset_rfl (Finset.insert_nonempty l _).ne_empty
      · simp only [hwM, heF, ↓reduceIte, mul_one]
        exact hnd _ (hsub0 F subset_rfl) hne
    -- the recursions at `F`
    have hP := depthSum_eq_sum_powerset w hw0 (F := F) (fun hne ↦ hnd F (hsub0 F subset_rfl) hne)
    have hM := depthSum_eq_sum_powerset wM hwM0 hwMnd
    have hN := depthSum_insert_eq_sum w hw0 he' (fun B hB ↦ hnd B (hB.trans (hsubE F subset_rfl)))
    have hL := depthSum_insert_eq_sum w hw0 hl (fun B hB ↦ hnd B (hB.trans (hsubL F subset_rfl)))
    have hQ := depthSum_insert_eq_sum w hw0 hl' hnd
    rw [Finset.sum_powerset_insert he'] at hQ
    -- the right-hand side as a function of the subset
    obtain ⟨Rf, hRf⟩ : ∃ Rf : Finset α → K, ∀ F', Rf F' =
        depthSum w (insert e' F') / (1 - q) + depthSum w (insert l F') / (1 - q * x)
          - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * depthSum w F'
          + 2 * (q * x) / (1 - q * x) ^ 2 * depthSum wM F' := ⟨_, fun _ ↦ rfl⟩
    -- the termwise identity, summed over the subsets of `F`
    have hT : ∀ F' ∈ F.powerset,
        w F' * (q * x * Rf F')
          + w (insert e' F') * depthSum w (insert e' F')
          + w (insert l F') * depthSum w (insert l F') =
        (w (insert e' F') * depthSum w (insert e' F') + w F' * depthSum w F') / (1 - q)
          + (w (insert l F') * depthSum w (insert l F') + w F' * depthSum w F') / (1 - q * x)
          - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * (w F' * depthSum w F')
          + 2 * (q * x) / (1 - q * x) ^ 2 * (wM F' * depthSum wM F')
          - w F' * depthSum w F' := by
      intro F' hF'
      rw [Finset.mem_powerset] at hF'
      rw [hRf F']
      exact depthSum_attach_term w hw0 e q x (fun hm ↦ hl (hF' hm)) (fun hm ↦ he' (hF' hm)) hq
        hqx (fun F'' hF'' ↦ hwl F'' (hF''.trans hF')) (fun F'' hF'' ↦ hwe F'' (hF''.trans hF'))
        (fun B hB ↦ hnd B (hB.trans (hsubL F' hF'))) (fun B hB ↦ hnd B (hB.trans (hsubE F' hF')))
    have hS := Finset.sum_congr (rfl : F.powerset = F.powerset) hT
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, ← hP, ← hM] at hS
    -- the induction hypothesis in the sum over the proper subsets
    have hSQ : ∑ F' ∈ F.powerset,
          w (insert l (insert e' F')) * depthSum w (insert l (insert e' F')) =
        ∑ F' ∈ F.powerset, w F' * (q * x * Rf F') - w F * (q * x * Rf F)
          + w F * (q * x) * depthSum w (insert l (insert e' F)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self F),
        ← Finset.sum_erase_add F.powerset (fun F' ↦ w F' * (q * x * Rf F'))
          (Finset.mem_powerset_self F), hwle F subset_rfl]
      have hE : ∑ F' ∈ F.powerset.erase F,
            w (insert l (insert e' F')) * depthSum w (insert l (insert e' F')) =
          ∑ F' ∈ F.powerset.erase F, w F' * (q * x * Rf F') := by
        refine Finset.sum_congr rfl fun F' hF' ↦ ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hF'
        have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2, hF'.1⟩
        rw [hwle F' hss.subset, ih F' hss (fun hm ↦ hl (hss.subset hm))
          (fun hm ↦ he' (hss.subset hm)) (fun F'' hF'' ↦ hwl F'' (hF''.trans hss.subset))
          (fun F'' hF'' ↦ hwe F'' (hF''.trans hss.subset))
          (fun F'' hF'' ↦ hwle F'' (hF''.trans hss.subset))
          (fun B hB ↦ hnd B (hB.trans (hsubLE F' hss.subset))), ← hRf F']
        ring
      rw [hE]
      ring
    have htop : w F * (q * x) ≠ 1 := by
      rw [← hwle F subset_rfl]
      exact hnd _ subset_rfl (Finset.insert_nonempty l _).ne_empty
    have hne : (1 - w F * (q * x)) ≠ 0 := sub_ne_zero.mpr (Ne.symm htop)
    rw [← hRf F]
    refine mul_left_cancel₀ hne ?_
    linear_combination hQ + hSQ + hS + hN - hRf F - hN / (1 - q) - hL / (1 - q * x)

/-- **Attaching a cubic vertex, chain form.** In the situation of `depthSum_attach` with
`e ∈ T`, assume only that no non-empty *proper* subset of `T ∪ {l, e'}` has weight `1`. Then the
chain sum of `T ∪ {l, e'}` is
`(1 - w T * (q x)) * (c(T ∪ {e'}) / (1 - q) + c(T ∪ {l}) / (1 - q x) - κ c(T))
  + 2 q x / (1 - q x)² * chainSum (chainGain w_M) T`,
`κ = q x / (1 - q x)² + 1 / ((1 - q)(1 - q x))`, `w_M F = w F * (q x)^{[e ∈ F]}`. -/
theorem chainSum_attach (w : Finset α → K) (hw0 : w ∅ = 1) {T : Finset α} {e l e' : α}
    (q x : K) (heT : e ∈ T) (hl : l ∉ T) (he' : e' ∉ T) (hle : l ≠ e')
    (hwl : ∀ F, F ⊆ T → w (insert l F) = w F * if e ∈ F then 1 else q)
    (hwe : ∀ F, F ⊆ T → w (insert e' F) = w F * if e ∈ F then x else q * x)
    (hwle : ∀ F, F ⊆ T → w (insert l (insert e' F)) = w F * (q * x))
    (hnd : ∀ B, B ⊂ insert l (insert e' T) → B ≠ ∅ → w B ≠ 1) :
    chainSum (chainGain w) (insert l (insert e' T)) =
      (1 - w T * (q * x)) *
          (depthSum w (insert e' T) / (1 - q) + depthSum w (insert l T) / (1 - q * x)
            - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * depthSum w T)
        + 2 * (q * x) / (1 - q * x) ^ 2 *
          chainSum (chainGain fun F ↦ w F * if e ∈ F then q * x else 1) T := by
  set wM : Finset α → K := fun F ↦ w F * if e ∈ F then q * x else 1 with hwM
  have hTne : T ≠ ∅ := Finset.ne_empty_of_mem heT
  have hl' : l ∉ insert e' T := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hle, hl⟩
  -- proper subsets of `T ∪ {l, e'}`
  have hssE : insert e' T ⊂ insert l (insert e' T) := Finset.ssubset_insert hl'
  have hssL : insert l T ⊂ insert l (insert e' T) := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert l (Finset.subset_insert e' T), fun h ↦ ?_⟩
    have hmem : e' ∈ insert l T := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self e' T)
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hle h1.symm
    · exact he' h1
  have hss0 : T ⊂ insert l (insert e' T) := (Finset.ssubset_insert he').trans hssE
  have hssLE : ∀ F', F' ⊂ T → insert l (insert e' F') ⊂ insert l (insert e' T) := by
    intro F' hF'
    obtain ⟨a, haT, haF⟩ := Finset.exists_of_ssubset hF'
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert l (Finset.insert_subset_insert e' hF'.subset), fun h ↦ ?_⟩
    have hmem : a ∈ insert l (insert e' F') :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haT)
    simp only [Finset.mem_insert] at hmem
    rcases hmem with rfl | rfl | h1
    · exact hl haT
    · exact he' haT
    · exact haF h1
  have hq : q ≠ 1 := by
    have h1 := hnd (insert l ∅)
      ((Finset.insert_subset_insert l (Finset.empty_subset T)).trans_ssubset hssL)
      (Finset.insert_nonempty l ∅).ne_empty
    rw [hwl ∅ (Finset.empty_subset T)] at h1
    simpa [hw0] using h1
  have hqx : q * x ≠ 1 := by
    have h1 := hnd _ (hssLE ∅ (Finset.empty_ssubset.mpr (Finset.nonempty_of_ne_empty hTne)))
      (Finset.insert_nonempty l _).ne_empty
    rw [hwle ∅ (Finset.empty_subset T)] at h1
    simpa [hw0] using h1
  have hwM0 : wM ∅ = 1 := by simp [hwM, hw0]
  have hwMT : wM T = w T * (q * x) := by simp only [hwM, heT, ↓reduceIte]
  -- the recursions at `T`
  have hP := depthSum_eq_sum_powerset w hw0 (F := T) (fun hne ↦ hnd T hss0 hne)
  have hN := depthSum_insert_eq_sum w hw0 he' (fun B hB ↦ hnd B (hB.trans_ssubset hssE))
  have hL := depthSum_insert_eq_sum w hw0 hl (fun B hB ↦ hnd B (hB.trans_ssubset hssL))
  have hAM := chainSum_chainGain_eq_sum wM hwM0 hTne
  rw [Finset.ssubsets] at hAM
  have hMsum : ∑ F' ∈ T.powerset, wM F' * depthSum wM F' =
      chainSum (chainGain wM) T + wM T * depthSum wM T := by
    rw [hAM, Finset.sum_erase_add _ _ (Finset.mem_powerset_self T)]
  have hA := chainSum_chainGain_eq_sum w hw0 (Finset.insert_nonempty l (insert e' T)).ne_empty
  rw [Finset.ssubsets, Finset.sum_erase_eq_sub (Finset.mem_powerset_self _),
    Finset.sum_powerset_insert hl', Finset.sum_powerset_insert he',
    Finset.sum_powerset_insert he', ← hP] at hA
  -- the right-hand side of `depthSum_attach` as a function of the subset
  obtain ⟨Rf, hRf⟩ : ∃ Rf : Finset α → K, ∀ F', Rf F' =
      depthSum w (insert e' F') / (1 - q) + depthSum w (insert l F') / (1 - q * x)
        - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * depthSum w F'
        + 2 * (q * x) / (1 - q * x) ^ 2 * depthSum wM F' := ⟨_, fun _ ↦ rfl⟩
  -- the termwise identity, summed over the subsets of `T`
  have hT : ∀ F' ∈ T.powerset,
      w F' * (q * x * Rf F')
        + w (insert e' F') * depthSum w (insert e' F')
        + w (insert l F') * depthSum w (insert l F') =
      (w (insert e' F') * depthSum w (insert e' F') + w F' * depthSum w F') / (1 - q)
        + (w (insert l F') * depthSum w (insert l F') + w F' * depthSum w F') / (1 - q * x)
        - (q * x / (1 - q * x) ^ 2 + 1 / ((1 - q) * (1 - q * x))) * (w F' * depthSum w F')
        + 2 * (q * x) / (1 - q * x) ^ 2 * (wM F' * depthSum wM F')
        - w F' * depthSum w F' := by
    intro F' hF'
    rw [Finset.mem_powerset] at hF'
    rw [hRf F']
    exact depthSum_attach_term w hw0 e q x (fun hm ↦ hl (hF' hm)) (fun hm ↦ he' (hF' hm)) hq
      hqx (fun F'' hF'' ↦ hwl F'' (hF''.trans hF')) (fun F'' hF'' ↦ hwe F'' (hF''.trans hF'))
      (fun B hB ↦ hnd B ((hB.trans (Finset.insert_subset_insert l hF')).trans_ssubset hssL))
      (fun B hB ↦ hnd B ((hB.trans (Finset.insert_subset_insert e' hF')).trans_ssubset hssE))
  have hS := Finset.sum_congr (rfl : T.powerset = T.powerset) hT
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← hP, hMsum] at hS
  -- `depthSum_attach` on the proper subsets
  have hSQ : ∑ F' ∈ T.powerset,
        w (insert l (insert e' F')) * depthSum w (insert l (insert e' F')) =
      ∑ F' ∈ T.powerset, w F' * (q * x * Rf F') - w T * (q * x * Rf T)
        + w (insert l (insert e' T)) * depthSum w (insert l (insert e' T)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T),
      ← Finset.sum_erase_add T.powerset (fun F' ↦ w F' * (q * x * Rf F'))
        (Finset.mem_powerset_self T)]
    have hE : ∑ F' ∈ T.powerset.erase T,
          w (insert l (insert e' F')) * depthSum w (insert l (insert e' F')) =
        ∑ F' ∈ T.powerset.erase T, w F' * (q * x * Rf F') := by
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      rw [Finset.mem_erase, Finset.mem_powerset] at hF'
      have hss : F' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2, hF'.1⟩
      rw [hwle F' hss.subset, depthSum_attach w hw0 e q x (fun hm ↦ hl (hss.subset hm))
        (fun hm ↦ he' (hss.subset hm)) hle (fun F'' hF'' ↦ hwl F'' (hF''.trans hss.subset))
        (fun F'' hF'' ↦ hwe F'' (hF''.trans hss.subset))
        (fun F'' hF'' ↦ hwle F'' (hF''.trans hss.subset))
        (fun B hB ↦ hnd B (hB.trans_ssubset (hssLE F' hss))), ← hRf F']
      ring
    rw [hE]
    ring
  linear_combination hA + hSQ + hS - hN / (1 - q) - hL / (1 - q * x)
    + 2 * (q * x) / (1 - q * x) ^ 2 * depthSum wM T * hwMT - w T * (q * x) * hRf T

/-- **Attaching a cubic vertex at a resonance.** In the situation of `chainSum_attach`, if the
full set is resonant, `w T * (q * x) = 1`, the chain sum of `T ∪ {l, e'}` is
`2 q x / (1 - q x)²` times the chain sum of `T` for the weight with the mark `q x` on `e`. -/
theorem chainSum_attach_resonant (w : Finset α → K) (hw0 : w ∅ = 1) {T : Finset α}
    {e l e' : α} (q x : K) (heT : e ∈ T) (hl : l ∉ T) (he' : e' ∉ T) (hle : l ≠ e')
    (hwl : ∀ F, F ⊆ T → w (insert l F) = w F * if e ∈ F then 1 else q)
    (hwe : ∀ F, F ⊆ T → w (insert e' F) = w F * if e ∈ F then x else q * x)
    (hwle : ∀ F, F ⊆ T → w (insert l (insert e' F)) = w F * (q * x))
    (hnd : ∀ B, B ⊂ insert l (insert e' T) → B ≠ ∅ → w B ≠ 1)
    (hres : w T * (q * x) = 1) :
    chainSum (chainGain w) (insert l (insert e' T)) =
      2 * (q * x) / (1 - q * x) ^ 2 *
        chainSum (chainGain fun F ↦ w F * if e ∈ F then q * x else 1) T := by
  rw [chainSum_attach w hw0 q x heT hl he' hle hwl hwe hwle hnd, hres, sub_self, zero_mul,
    zero_add]

end ChainAttach

end Ising3D
