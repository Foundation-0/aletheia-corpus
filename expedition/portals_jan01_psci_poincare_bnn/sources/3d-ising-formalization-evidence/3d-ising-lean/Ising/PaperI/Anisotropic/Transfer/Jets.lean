import Ising.Shared.Anisotropic.NormalForms.Main
import Ising.Shared.Anisotropic.Domain.Partition

/-!
# The pressure and the partition functions through the growth of jet fields
(audit entries CP1, CP2)

`manuscript/ising_obstructions_combined.tex`, l.980-1001: the completion of the proof of
Theorem `aniso:main` by Lemma `aniso:jet-growth` (`combA_main_jetGrowth`). The library proves the
cases `𝒫`, `𝒢`, `𝒵` by other routes (`equalTransverse_add_elementary_no_ADE`,
`exp_equalTransverse_no_ADE`, `comb_anisoPartition_no_ADE`).

Abstract part (fields `K ⊆ L` of characteristic zero, commuting derivations `D₁, D₂` of `L`
mapping `K` into itself, as in `combA_main_jetGrowth`):

* `combQA_jet_mem_range` (CP1): if `D₁ h₀, D₂ h₀ ∈ K`, every positive-order jet of `h₀` lies in
  `K`.
* `combQA_trdeg_jet_add_le` (CP1): `trdeg_K K(J_N(h)) ≤ trdeg_K K(J_N(h + h₀)) + 1`.
* `combQA_not_PDE_add` (CP1): if `h` satisfies no algebraic partial differential equation, neither
  does `h + h₀`.
* `combQA_jet_log_mem` (CP2): if `g ≠ 0` and `D_i f = D_i g / g` (`f = log g`), every
  positive-order jet of `f` is a rational function of the jets of `g` of no greater order.
* `combQA_trdeg_jet_log_le`, `combQA_not_PDE_exp`, `combQA_not_PDE_exp_add` (CP2): the bound
  `trdeg_K K(J_N(f)) ≤ trdeg_K K(J_N(g)) + 1` and the transfer of the non-relation from `f` to
  `g`, and to `z` with `log z = f + h₀`.

Concrete part (`K = ℂ(q, u)` inside `L = Frac ℂ⟦q, u⟧`, `D₁ = u ∂_u`, `D₂ = ∂_q`):

* `combQA_elementary_deriv`, `combQA_elementary_jet_rational` (CP1): `δ h₀ = u/(1 - u)`,
  `∂_q h₀ = 1/(2(1 - q))`, and every positive-order mixed jet of
  `h₀ = log 2 - ½ log(1 - q) - log(1 - u)` is a rational function.
* `combQA_pderiv_exp`, `combQA_pderiv_partition` (CP2): `∂ 𝒢 = 𝒢 ∂ 𝓕` and `∂ 𝒵 = 𝒵 ∂ (𝓕 + h₀)`.
* `combQA_jetField_derivations`, `combQA_PDE_iff`: the derivations of `L`, and the equivalence of
  `SatisfiesADE₂` with the abstract notion over `K`.
* `combQA_trdeg_F_le_P` (CP1): `trdeg_K K(J_N(𝓕)) ≤ trdeg_K K(J_N(𝒫)) + 1` in `L`.

Auxiliary tools (`combQA_jet_aux_*`): the bound `trdeg_K K(s) ≤ trdeg_K K(t) + 1` for
`s ⊆ K(t, x)` (`combQA_jet_aux_trdeg_le_succ`); the chain rule
`∂_i (f ∘ φ) = (f' ∘ φ) ∂_i φ` for the substitution of a multivariate series without constant
term (`combQA_jet_aux_pderiv_subst`); the extension of an additive Leibniz map of a ring to its
field of fractions through the ring homomorphism `x ↦ x + ε D x` into `L[ε]`
(`combQA_jet_aux_fracFun`); and the clearing of denominators over `K = ℂ(q, u)`
(`combQA_jet_aux_clear`). The `ℤ`-algebra structure of `Frac ℂ⟦q, u⟧` found by instance search
is not syntactically the canonical one of a ring, so the lemmas on `L` are stated for additive
Leibniz maps and converted by `combQA_jet_aux_ofLeibniz` and `combQA_jet_aux_jetDeriv`.
-/

set_option autoImplicit false

namespace Ising3D

section Abstract

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **CP1** (l.986): if `D₁ h₀` and `D₂ h₀` lie in `K` and `D₁, D₂` map `K` into itself, then
every positive-order mixed jet `D₁^a D₂^b h₀`, `a + b > 0`, lies in `K`. -/
theorem combQA_jet_mem_range (D₁ D₂ : L → L)
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) {h₀ : L}
    (h1 : D₁ h₀ ∈ Set.range (algebraMap K L)) (h2 : D₂ h₀ ∈ Set.range (algebraMap K L))
    (a b : ℕ) (hab : 0 < a + b) :
    combA_jet D₁ D₂ h₀ a b ∈ Set.range (algebraMap K L) := by
  have it₁ : ∀ n : ℕ, ∀ y ∈ Set.range (algebraMap K L), D₁^[n] y ∈ Set.range (algebraMap K L) := by
    intro n
    induction n with
    | zero => exact fun y hy ↦ hy
    | succ n ih =>
      rintro y ⟨k, rfl⟩
      rw [Function.iterate_succ_apply]
      exact ih _ (hK₁ k)
  have it₂ : ∀ n : ℕ, ∀ y ∈ Set.range (algebraMap K L), D₂^[n] y ∈ Set.range (algebraMap K L) := by
    intro n
    induction n with
    | zero => exact fun y hy ↦ hy
    | succ n ih =>
      rintro y ⟨k, rfl⟩
      rw [Function.iterate_succ_apply]
      exact ih _ (hK₂ k)
  rw [combA_jet]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Function.iterate_zero, id, Function.iterate_succ_apply]
    exact it₁ a _ h1
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    exact it₁ a _ (it₂ b _ h2)

/-- If `s ⊆ K(t, x)`, then `trdeg_K K(s) ≤ trdeg_K K(t) + 1` (tower formula over `K(t)`, the
simple extension `K(t)(x)` having transcendence degree at most one). -/
theorem combQA_jet_aux_trdeg_le_succ (s t : Set L) (x : L)
    (hs : s ⊆ IntermediateField.adjoin K (t ∪ {x})) :
    Algebra.trdeg K (IntermediateField.adjoin K s) ≤
      Algebra.trdeg K (IntermediateField.adjoin K t) + 1 := by
  set F := IntermediateField.adjoin K t
  set E := IntermediateField.adjoin F ({x} : Set L)
  have hFE : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  have hKF : FaithfulSMul K F :=
    (faithfulSMul_iff_algebraMap_injective K F).mpr (algebraMap K F).injective
  have h1 : Algebra.trdeg K F + Algebra.trdeg F E = Algebra.trdeg K E :=
    trdeg_add_eq K F (A := E)
  have h2 : Algebra.trdeg F E ≤ 1 := by
    have h := combA_trdeg_le (K := F) ({x} : Set L) {x} subset_rfl fun z hz ↦
      isAlgebraic_algebraMap (⟨z, Algebra.subset_adjoin hz⟩ : Algebra.adjoin F ({x} : Set L))
    refine h.trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr ?_)
    intro a ha b hb
    exact Subtype.ext (ha.trans hb.symm)
  have hle : IntermediateField.adjoin K s ≤ E.restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    refine hs.trans ?_
    have h3 : IntermediateField.adjoin K (t ∪ {x}) ≤ E.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · exact E.algebraMap_mem (⟨z, IntermediateField.subset_adjoin K t hz⟩ : F)
      · exact IntermediateField.subset_adjoin F _ hz
    exact h3
  have h4 : Algebra.trdeg K (IntermediateField.adjoin K s) ≤ Algebra.trdeg K E :=
    trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion_injective hle)
  calc _ ≤ _ := h4
    _ = _ := h1.symm
    _ ≤ _ := by gcongr

variable [CharZero L] (D₁ D₂ : Derivation ℤ L L)

omit [CharZero L] in
/-- Jets are additive: `D₁^a D₂^b (h + h₀) = D₁^a D₂^b h + D₁^a D₂^b h₀`. -/
theorem combQA_jet_aux_jet_add (h h₀ : L) (a b : ℕ) :
    combA_jet D₁ D₂ (h + h₀) a b = combA_jet D₁ D₂ h a b + combA_jet D₁ D₂ h₀ a b := by
  simp only [combA_jet, iterate_map_add]

omit [CharZero L] in
/-- The jet sets increase with the order: `J_M(h) ⊆ J_N(h)` for `M ≤ N`. -/
theorem combQA_jet_aux_jetSet_mono (h : L) {M N : ℕ} (hMN : M ≤ N) :
    combA_jetSet D₁ D₂ h M ⊆ combA_jetSet D₁ D₂ h N := by
  rintro _ ⟨a, b, hab, rfl⟩
  exact ⟨a, b, hab.trans hMN, rfl⟩

omit [CharZero L] in
/-- **CP1** (l.987-991): if the first derivatives of `h₀` lie in `K`, then
`trdeg_K K(J_N(h)) ≤ trdeg_K K(J_N(h + h₀)) + 1` for every `N`: the jets of `h` are those of
`h + h₀` up to elements of `K`, except for the jet of order zero, which needs `h₀`. -/
theorem combQA_trdeg_jet_add_le
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) (h h₀ : L)
    (h1 : D₁ h₀ ∈ Set.range (algebraMap K L)) (h2 : D₂ h₀ ∈ Set.range (algebraMap K L))
    (N : ℕ) :
    Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ h N)) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ (h + h₀) N)) + 1 := by
  refine combQA_jet_aux_trdeg_le_succ _ _ h₀ ?_
  rintro _ ⟨a, b, hab, rfl⟩
  have hsub : combA_jet D₁ D₂ h a b =
      combA_jet D₁ D₂ (h + h₀) a b - combA_jet D₁ D₂ h₀ a b := by
    rw [combQA_jet_aux_jet_add, add_sub_cancel_right]
  rw [hsub]
  refine sub_mem (IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, b, hab, rfl⟩)) ?_
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  · obtain ⟨k, hk⟩ := combQA_jet_mem_range D₁ D₂ hK₁ hK₂ h1 h2 a b hpos
    rw [← hk]
    exact IntermediateField.algebraMap_mem _ _

/-- If `h` satisfies no nonzero algebraic partial differential equation over `K` and
`trdeg_K K(J_N(h)) ≤ trdeg_K K(J_N(g)) + 1` for all `N`, then `g` satisfies none: otherwise
`(N + 1)(N + 2)/2 ≤ C (N + 1) + 1` for all `N` by `combA_main_jetGrowth`. -/
theorem combQA_jet_aux_not_PDE_of_trdeg_le (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) (h g : L)
    (hle : ∀ N : ℕ, Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ h N)) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ g N)) + 1)
    (hh : ¬ combA_SatisfiesPDE K D₁ D₂ h) : ¬ combA_SatisfiesPDE K D₁ D₂ g := by
  intro hg
  obtain ⟨C, hC⟩ := (combA_main_jetGrowth D₁ D₂ hcomm hK₁ hK₂ g).1 hg
  have heq := (combA_main_jetGrowth D₁ D₂ hcomm hK₁ hK₂ h).2 hh (2 * C + 2)
  have h3 := (hle (2 * C + 2)).trans (add_le_add_left (hC (2 * C + 2)) 1)
  rw [heq] at h3
  have h4 : (2 * C + 2 + 1) * (2 * C + 2 + 2) / 2 ≤ C * (2 * C + 2 + 1) + 1 := by
    exact_mod_cast h3
  have h5 : (2 * C + 2 + 1) * (2 * C + 2 + 2) = 2 * ((2 * C + 3) * (C + 2)) := by ring
  rw [h5, Nat.mul_div_cancel_left _ (by norm_num)] at h4
  nlinarith

/-- **CP1** (l.986-992): if `h` satisfies no nonzero algebraic partial differential equation
over `K` and the first derivatives of `h₀` lie in `K`, then `h + h₀` satisfies none either
(otherwise `trdeg_K K(J_N(h)) ≤ O(N) + 1`, against the quadratic count). -/
theorem combQA_not_PDE_add (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) (h h₀ : L)
    (h1 : D₁ h₀ ∈ Set.range (algebraMap K L)) (h2 : D₂ h₀ ∈ Set.range (algebraMap K L))
    (hh : ¬ combA_SatisfiesPDE K D₁ D₂ h) : ¬ combA_SatisfiesPDE K D₁ D₂ (h + h₀) :=
  combQA_jet_aux_not_PDE_of_trdeg_le D₁ D₂ hcomm hK₁ hK₂ h (h + h₀)
    (combQA_trdeg_jet_add_le D₁ D₂ hK₁ hK₂ h h₀ h1 h2) hh

omit [CharZero L] in
/-- A first derivative of an element of `K(J_n(g))` lies in `K(J_{n+1}(g))`. -/
theorem combQA_jet_aux_deriv_mem (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) (g : L) (n : ℕ) {y : L}
    (hy : y ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g n)) :
    D₁ y ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g (n + 1)) ∧
      D₂ y ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g (n + 1)) := by
  constructor
  · refine IntermediateField.adjoin.mono _ _ _ ?_
      (combA_deriv_mem_adjoin D₁ hK₁ (combA_jetSet D₁ D₂ g n) hy)
    rintro z (⟨a, b, hab, rfl⟩ | ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩)
    · exact ⟨a, b, by omega, rfl⟩
    · exact ⟨a + 1, b, by omega, (combA_jet_succ_left _ _ g a b).symm⟩
  · refine IntermediateField.adjoin.mono _ _ _ ?_
      (combA_deriv_mem_adjoin D₂ hK₂ (combA_jetSet D₁ D₂ g n) hy)
    rintro z (⟨a, b, hab, rfl⟩ | ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩)
    · exact ⟨a, b, by omega, rfl⟩
    · exact ⟨a, b + 1, by omega, (combA_jet_succ_right _ _ hcomm g a b).symm⟩

omit [CharZero L] in

/-- **CP2** (l.994-996): if `g ≠ 0` and `D_i f = D_i g / g` for `i = 1, 2` (that is `f = log g`),
every positive-order jet `D₁^a D₂^b f` is a rational function over `K` of the jets of `g` of
order at most `a + b`. -/
theorem combQA_jet_log_mem (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) {f g : L} (hg : g ≠ 0)
    (hf1 : D₁ f * g = D₁ g) (hf2 : D₂ f * g = D₂ g) (a b : ℕ) (hab : 0 < a + b) :
    combA_jet D₁ D₂ f a b ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g (a + b)) := by
  have key : ∀ n a b : ℕ, a + b = n + 1 →
      combA_jet D₁ D₂ f a b ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have hg0 : g ∈ IntermediateField.adjoin K (combA_jetSet D₁ D₂ g (0 + 1)) :=
        IntermediateField.subset_adjoin _ _ ⟨0, 0, by omega, rfl⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · obtain rfl : b = 1 := by omega
        have h : combA_jet D₁ D₂ f 0 1 = D₂ g / g := by
          rw [eq_div_iff hg, ← hf2]
          rfl
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨0, 1, by omega, rfl⟩) hg0
      · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
        have h : combA_jet D₁ D₂ f 1 0 = D₁ g / g := by
          rw [eq_div_iff hg, ← hf1]
          rfl
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨1, 0, by omega, rfl⟩) hg0
    | succ n ih =>
      intro a b hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [← combA_jet_succ_right _ _ hcomm]
        exact (combQA_jet_aux_deriv_mem D₁ D₂ hcomm hK₁ hK₂ g (n + 1)
          (ih 0 b (by omega))).2
      · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        rw [← combA_jet_succ_left]
        exact (combQA_jet_aux_deriv_mem D₁ D₂ hcomm hK₁ hK₂ g (n + 1)
          (ih a b (by omega))).1
  obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
  rw [hn]
  exact key n a b hn

omit [CharZero L] in

/-- **CP2** (l.994-998): for `f = log g`, `trdeg_K K(J_N(f)) ≤ trdeg_K K(J_N(g)) + 1`. -/
theorem combQA_trdeg_jet_log_le (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) {f g : L} (hg : g ≠ 0)
    (hf1 : D₁ f * g = D₁ g) (hf2 : D₂ f * g = D₂ g) (N : ℕ) :
    Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ f N)) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ g N)) + 1 := by
  refine combQA_jet_aux_trdeg_le_succ _ _ f ?_
  rintro _ ⟨a, b, hab, rfl⟩
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  · exact IntermediateField.adjoin.mono _ _ _
      ((combQA_jet_aux_jetSet_mono D₁ D₂ g hab).trans Set.subset_union_left)
      (combQA_jet_log_mem D₁ D₂ hcomm hK₁ hK₂ hg hf1 hf2 a b hpos)

/-- **CP2** (l.994-999): if `f = log g` satisfies no nonzero algebraic partial differential
equation over `K`, then `g` satisfies none. -/
theorem combQA_not_PDE_exp (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) {f g : L} (hg : g ≠ 0)
    (hf1 : D₁ f * g = D₁ g) (hf2 : D₂ f * g = D₂ g)
    (hf : ¬ combA_SatisfiesPDE K D₁ D₂ f) : ¬ combA_SatisfiesPDE K D₁ D₂ g :=
  combQA_jet_aux_not_PDE_of_trdeg_le D₁ D₂ hcomm hK₁ hK₂ f g
    (combQA_trdeg_jet_log_le D₁ D₂ hcomm hK₁ hK₂ hg hf1 hf2) hf

/-- **CP2** (l.996-999): the same for `𝓕 = log 𝒵 - h₀`: if `z ≠ 0`, `D_i (f + h₀) = D_i z / z`
and the first derivatives of `h₀` lie in `K`, then `z` satisfies no nonzero algebraic partial
differential equation whenever `f` satisfies none. -/
theorem combQA_not_PDE_exp_add (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) {f h₀ z : L}
    (hz : z ≠ 0) (h1 : D₁ h₀ ∈ Set.range (algebraMap K L))
    (h2 : D₂ h₀ ∈ Set.range (algebraMap K L)) (hf1 : D₁ (f + h₀) * z = D₁ z)
    (hf2 : D₂ (f + h₀) * z = D₂ z) (hf : ¬ combA_SatisfiesPDE K D₁ D₂ f) :
    ¬ combA_SatisfiesPDE K D₁ D₂ z :=
  combQA_not_PDE_exp D₁ D₂ hcomm hK₁ hK₂ hz hf1 hf2
    (combQA_not_PDE_add D₁ D₂ hcomm hK₁ hK₂ f h₀ h1 h2 hf)

end Abstract

/-! ### The elementary part and the exponentials -/

/-- Chain rule for the substitution of a multivariate power series with zero constant term into
a one-variable series: `∂_i (f ∘ φ) = (f' ∘ φ) ∂_i φ`. -/
theorem combQA_jet_aux_pderiv_subst {σ : Type*} (i : σ) (f : PowerSeries ℂ)
    {φ : MvPowerSeries σ ℂ} (hφ : MvPowerSeries.constantCoeff φ = 0) :
    MvPowerSeries.pderiv i (f.subst φ) =
      (PowerSeries.derivative f).subst φ * MvPowerSeries.pderiv i φ := by
  have hs : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero hφ
  have hpoly : ∀ p : Polynomial ℂ, MvPowerSeries.pderiv i ((p : PowerSeries ℂ).subst φ) =
      (PowerSeries.derivative (p : PowerSeries ℂ)).subst φ * MvPowerSeries.pderiv i φ := by
    intro p
    rw [PowerSeries.subst_coe hs, PowerSeries.derivative_coe, PowerSeries.subst_coe hs,
      Derivation.comp_aeval_eq, smul_eq_mul]
  have key : ∀ m : ℕ, ∃ y, MvPowerSeries.pderiv i (f.subst φ) -
      (PowerSeries.derivative f).subst φ * MvPowerSeries.pderiv i φ = φ ^ m * y := by
    intro m
    set g : PowerSeries ℂ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + (m + 1)) f with hg
    have hf := PowerSeries.eq_shift_mul_X_pow_add_trunc (m + 1) f
    rw [← hg] at hf
    set p : Polynomial ℂ := f.trunc (m + 1) with hp
    have h1 : f.subst φ = g.subst φ * φ ^ (m + 1) + (p : PowerSeries ℂ).subst φ := by
      conv_lhs => rw [hf]
      rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs,
        PowerSeries.subst_X hs]
    have h2 : (PowerSeries.derivative f).subst φ =
        (PowerSeries.derivative g).subst φ * φ ^ (m + 1) +
          g.subst φ * ((m + 1 : ℕ) * φ ^ m) +
          (PowerSeries.derivative (p : PowerSeries ℂ)).subst φ := by
      conv_lhs => rw [hf]
      rw [map_add, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X,
        ← PowerSeries.coe_substAlgHom hs]
      simp only [smul_eq_mul, map_add, map_mul, map_pow, map_natCast,
        PowerSeries.substAlgHom_X, mul_one, Nat.add_sub_cancel]
      ring
    refine ⟨φ * (MvPowerSeries.pderiv i (g.subst φ) -
        (PowerSeries.derivative g).subst φ * MvPowerSeries.pderiv i φ), ?_⟩
    rw [h1, h2, map_add, Derivation.leibniz, hpoly, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  rw [← sub_eq_zero]
  ext n
  obtain ⟨y, hy⟩ := key (n.degree + 1)
  rw [hy, map_zero]
  refine MvPowerSeries.coeff_of_lt_order ?_
  have h1 := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (n.degree + 1) hφ
  have h2 := MvPowerSeries.le_order_mul (f := φ ^ (n.degree + 1)) (g := y)
  calc (n.degree : ℕ∞) < ((n.degree + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self _
    _ ≤ (φ ^ (n.degree + 1)).order := h1
    _ ≤ (φ ^ (n.degree + 1)).order + y.order := le_self_add
    _ ≤ _ := h2

/-- `(1 + X)⁻¹` at `X = -X_j`: `(log' ∘ (-X_j)) (1 - X_j) = 1`. -/
theorem combQA_jet_aux_dlog_subst (j : Fin 2) :
    (PowerSeries.derivative (PowerSeries.log ℂ)).subst
        (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ)) * (1 - MvPowerSeries.X j) = 1 := by
  have hs : PowerSeries.HasSubst (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have h := congrArg (PowerSeries.subst (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ)))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
  rw [← PowerSeries.coe_substAlgHom hs] at h ⊢
  rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X] at h
  rw [sub_eq_add_neg]
  exact h

/-- `∂_i log(1 - X_j) = -(log' ∘ (-X_j)) ∂_i X_j`. -/
theorem combQA_jet_aux_pderiv_log (i j : Fin 2) :
    MvPowerSeries.pderiv i
        ((PowerSeries.log ℂ).subst (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ))) =
      -((PowerSeries.derivative (PowerSeries.log ℂ)).subst
        (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ)) * MvPowerSeries.pderiv i
          (MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ)) := by
  rw [combQA_jet_aux_pderiv_subst i _ (by simp), map_neg, mul_neg]

/-- **CP1** (l.983-986): the first derivatives of `h₀ = log 2 - ½ log(1 - q) - log(1 - u)` are
rational: `(1 - u) · u ∂_u h₀ = u` and `2 (1 - q) ∂_q h₀ = 1`. -/
theorem combQA_elementary_deriv :
    (1 - MvPowerSeries.X 1) * (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 elementaryPart₂) =
        (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ∧
      MvPowerSeries.C (2 : ℂ) * (1 - MvPowerSeries.X 0) * MvPowerSeries.pderiv 0 elementaryPart₂ =
        (1 : MvPowerSeries (Fin 2) ℂ) := by
  have h0 := combQA_jet_aux_dlog_subst 0
  have h1 := combQA_jet_aux_dlog_subst 1
  have e1 : MvPowerSeries.pderiv 1 elementaryPart₂ =
      (PowerSeries.derivative (PowerSeries.log ℂ)).subst
        (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ)) := by
    rw [elementaryPart₂, map_sub, map_sub, MvPowerSeries.pderiv_C, Derivation.map_smul,
      combQA_jet_aux_pderiv_log, combQA_jet_aux_pderiv_log, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide)]
    simp
  have e0 : MvPowerSeries.pderiv 0 elementaryPart₂ =
      MvPowerSeries.C (1 / 2 : ℂ) * (PowerSeries.derivative (PowerSeries.log ℂ)).subst
        (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ)) := by
    rw [elementaryPart₂, map_sub, map_sub, MvPowerSeries.pderiv_C, Derivation.map_smul,
      combQA_jet_aux_pderiv_log, combQA_jet_aux_pderiv_log, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide), MvPowerSeries.smul_eq_C_mul]
    simp
  have hC : MvPowerSeries.C (2 : ℂ) * MvPowerSeries.C (1 / 2 : ℂ) =
      (1 : MvPowerSeries (Fin 2) ℂ) := by
    rw [← map_mul]
    norm_num
  constructor
  · rw [e1]
    linear_combination (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) * h1
  · rw [e0]
    linear_combination (MvPowerSeries.C (2 : ℂ) * MvPowerSeries.C (1 / 2 : ℂ)) * h0 + hC

/-- The coercion of polynomials to power series commutes with subtraction. -/
theorem combQA_jet_aux_coe_sub (p q : MvPolynomial (Fin 2) ℂ) :
    ((p - q : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) = p - q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p q

/-- A two-variable series is (the expansion of) a rational function: `Q G = P` for polynomials
`P, Q` with `Q ≠ 0`. -/
def combQA_jet_aux_IsRat (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧
    (Q : MvPowerSeries (Fin 2) ℂ) * G = (P : MvPowerSeries (Fin 2) ℂ)

/-- Partial derivatives of rational series are rational: `Q² ∂_i G = Q ∂_i P - ∂_i Q · P`. -/
theorem combQA_jet_aux_isRat_pderiv (i : Fin 2) {G : MvPowerSeries (Fin 2) ℂ}
    (hG : combQA_jet_aux_IsRat G) : combQA_jet_aux_IsRat (MvPowerSeries.pderiv i G) := by
  obtain ⟨P, Q, hQ, h⟩ := hG
  refine ⟨Q * MvPolynomial.pderiv i P - MvPolynomial.pderiv i Q * P, Q ^ 2, pow_ne_zero 2 hQ, ?_⟩
  have hd := congrArg (MvPowerSeries.pderiv i) h
  rw [Derivation.leibniz, MvPowerSeries.pderiv_coe, MvPowerSeries.pderiv_coe, smul_eq_mul,
    smul_eq_mul] at hd
  rw [combQA_jet_aux_coe_sub, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_pow]
  linear_combination (Q : MvPowerSeries (Fin 2) ℂ) * hd -
    ((MvPolynomial.pderiv i Q : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) * h

/-- The Euler derivative `u ∂_u` of a rational series is rational. -/
theorem combQA_jet_aux_isRat_euler {G : MvPowerSeries (Fin 2) ℂ}
    (hG : combQA_jet_aux_IsRat G) :
    combQA_jet_aux_IsRat (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G) := by
  obtain ⟨P, Q, hQ, h⟩ := combQA_jet_aux_isRat_pderiv 1 hG
  refine ⟨MvPolynomial.X 1 * P, Q, hQ, ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
  linear_combination (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) * h

/-- Every mixed jet of a rational series is rational. -/
theorem combQA_jet_aux_isRat_mixedJet {G : MvPowerSeries (Fin 2) ℂ}
    (hG : combQA_jet_aux_IsRat G) (a b : ℕ) : combQA_jet_aux_IsRat (mixedJet G a b) := by
  have hb : ∀ b : ℕ, combQA_jet_aux_IsRat ((⇑(MvPowerSeries.pderiv 0))^[b] G) := by
    intro b
    induction b with
    | zero => exact hG
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact combQA_jet_aux_isRat_pderiv 0 ih
  rw [mixedJet]
  induction a with
  | zero => exact hb b
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact combQA_jet_aux_isRat_euler ih

/-- Shifting the second index of a mixed jet: `δ^a ∂_q^{b+1} G = δ^a ∂_q^b (∂_q G)`. -/
theorem combQA_jet_aux_mixedJet_succ_right (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    mixedJet G a (b + 1) = mixedJet (MvPowerSeries.pderiv 0 G) a b := by
  rw [mixedJet, mixedJet, Function.iterate_succ_apply]

/-- **CP1** (l.986): every positive-order mixed jet `(u∂_u)^a ∂_q^b h₀`, `a + b > 0`, of the
elementary part is (the expansion of) a rational function of `q, u`. -/
theorem combQA_elementary_jet_rational (a b : ℕ) (hab : 0 < a + b) :
    ∃ P Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧
      (Q : MvPowerSeries (Fin 2) ℂ) * mixedJet elementaryPart₂ a b =
        (P : MvPowerSeries (Fin 2) ℂ) := by
  have hX : ∀ j : Fin 2, (1 - MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro j h
    have h2 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℂ)) h
    simp at h2
  have hq : combQA_jet_aux_IsRat (MvPowerSeries.pderiv 0 elementaryPart₂) := by
    refine ⟨1, MvPolynomial.C 2 * (1 - MvPolynomial.X 0),
      mul_ne_zero (by simp) (hX 0), ?_⟩
    rw [MvPolynomial.coe_mul, combQA_jet_aux_coe_sub, MvPolynomial.coe_one, MvPolynomial.coe_X,
      MvPolynomial.coe_C]
    exact combQA_elementary_deriv.2
  have hu : combQA_jet_aux_IsRat
      (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 elementaryPart₂) := by
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.X 1, hX 1, ?_⟩
    rw [combQA_jet_aux_coe_sub, MvPolynomial.coe_one, MvPolynomial.coe_X]
    exact combQA_elementary_deriv.1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have h := combQA_jet_aux_isRat_mixedJet hu a 0
    rw [mixedJet, Function.iterate_zero, id] at h
    rw [mixedJet, Function.iterate_zero, id, Function.iterate_succ_apply]
    exact h
  · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [combQA_jet_aux_mixedJet_succ_right]
    exact combQA_jet_aux_isRat_mixedJet hq a b

/-- The complexified equal-transverse germ has zero constant term. -/
theorem combQA_jet_aux_constantCoeff_F :
    MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) = 0 := by
  rw [MvPowerSeries.constantCoeff_map, constantCoeff_equalTransverse, map_zero]

/-- **CP2** (l.994): `∂ 𝒢 = 𝒢 ∂ 𝓕` for `𝒢 = e^𝓕` and both partial derivatives (so
`log 𝒢 = 𝓕` at the level of derivatives). -/
theorem combQA_pderiv_exp (i : Fin 2) :
    MvPowerSeries.pderiv i
        ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) =
      (PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) *
        MvPowerSeries.pderiv i (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) := by
  rw [combQA_jet_aux_pderiv_subst i _ combQA_jet_aux_constantCoeff_F, PowerSeries.derivative_exp]

/-- **CP2** (l.996): `∂ 𝒵 = 𝒵 ∂ (𝓕 + h₀)` for the partition function per site `𝒵 = e^𝒫` and
both partial derivatives (so `𝓕 = log 𝒵 - h₀` at the level of derivatives). -/
theorem combQA_pderiv_partition (i : Fin 2) :
    MvPowerSeries.pderiv i comb_anisoPartition =
      comb_anisoPartition * MvPowerSeries.pderiv i
        (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) := by
  have hl : ∀ j : Fin 2, MvPowerSeries.constantCoeff ((PowerSeries.log ℂ).subst
      (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ))) = 0 := fun j ↦
    PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log
  have hc : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
        MvPowerSeries.C (Real.log 2 : ℂ)) = 0 := by
    rw [elementaryPart₂, MvPowerSeries.smul_eq_C_mul]
    simp only [map_sub, map_add, map_mul, hl, combQA_jet_aux_constantCoeff_F,
      MvPowerSeries.constantCoeff_C]
    ring
  rw [comb_anisoPartition, Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero,
    smul_eq_mul, combQA_jet_aux_pderiv_subst i _ hc, PowerSeries.derivative_exp, map_sub,
    MvPowerSeries.pderiv_C, sub_zero]
  ring

/-! ### Extension of a derivation to the field of fractions -/

section Frac

variable {R : Type*} [CommRing R] {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

/-- For an additive map `D` of a ring `R` satisfying the Leibniz rule, and `L = Frac R`: the ring
homomorphism `r ↦ r + ε D r` from `R` to the trivial square-zero extension `L[ε]`. -/
noncomputable def combQA_jet_aux_dualHom (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : R →+* TrivSqZeroExt L L where
  toFun r := TrivSqZeroExt.inl (algebraMap R L r) + TrivSqZeroExt.inr (algebraMap R L (D r))
  map_one' := by
    have h : D 1 = 0 := by
      have h1 := hmul 1 1
      rw [mul_one, one_mul] at h1
      exact left_eq_add.mp h1
    rw [h, map_one, map_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.fst_mul, add_zero, map_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, hmul, map_add, smul_eq_mul,
        map_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  map_zero' := by
    have h : D 0 = 0 := by
      have h1 := hadd 0 0
      rw [add_zero] at h1
      exact left_eq_add.mp h1
    rw [h, map_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_zero]
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        map_add]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        hadd, map_add]

/-- `r + ε D r` is invertible in `L[ε]` for a non-zero-divisor `r`. -/
theorem combQA_jet_aux_isUnit_dualHom (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (y : nonZeroDivisors R) :
    IsUnit (combQA_jet_aux_dualHom (L := L) D hadd hmul y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have h : (combQA_jet_aux_dualHom (L := L) D hadd hmul y).fst = algebraMap R L y := by
    simp only [combQA_jet_aux_dualHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  rw [h]
  exact IsLocalization.map_units L y

/-- The extension `x ↦ x + ε D x` of `r ↦ r + ε D r` to the fraction field. -/
noncomputable def combQA_jet_aux_dualLift (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors R) (combQA_jet_aux_isUnit_dualHom D hadd hmul)

/-- The first component of `x + ε D x` is `x`. -/
theorem combQA_jet_aux_dualLift_fst (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x : L) :
    (combQA_jet_aux_dualLift D hadd hmul x).fst = x := by
  have h : ((TrivSqZeroExt.fstHom L L L : TrivSqZeroExt L L →ₐ[L] L) :
      TrivSqZeroExt L L →+* L).comp (combQA_jet_aux_dualLift D hadd hmul) = RingHom.id L := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors R) ?_
    ext r
    simp only [combQA_jet_aux_dualLift, RingHom.coe_comp, Function.comp_apply,
      IsLocalization.lift_eq, combQA_jet_aux_dualHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, RingHom.id_apply]
  exact RingHom.congr_fun h x

/-- The extension of an additive Leibniz map `D` of `R` to the field of fractions `L`:
`D (a / b) = (D a · b - a · D b) / b²`, obtained as the `ε`-component of `x ↦ x + ε D x`. -/
noncomputable def combQA_jet_aux_fracFun (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x : L) : L :=
  (combQA_jet_aux_dualLift D hadd hmul x).snd

/-- The extension to the fraction field is additive. -/
theorem combQA_jet_aux_fracFun_add (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x y : L) :
    combQA_jet_aux_fracFun D hadd hmul (x + y) =
      combQA_jet_aux_fracFun D hadd hmul x + combQA_jet_aux_fracFun D hadd hmul y := by
  rw [combQA_jet_aux_fracFun, map_add, TrivSqZeroExt.snd_add]
  rfl

/-- The extension to the fraction field satisfies the Leibniz rule. -/
theorem combQA_jet_aux_fracFun_mul (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x y : L) :
    combQA_jet_aux_fracFun D hadd hmul (x * y) =
      x * combQA_jet_aux_fracFun D hadd hmul y + y * combQA_jet_aux_fracFun D hadd hmul x := by
  rw [combQA_jet_aux_fracFun, map_mul, TrivSqZeroExt.snd_mul, combQA_jet_aux_dualLift_fst,
    combQA_jet_aux_dualLift_fst, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_comm _ y]
  rfl

/-- The extension to the fraction field restricts to the given map. -/
theorem combQA_jet_aux_fracFun_algebraMap (D : R → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (r : R) :
    combQA_jet_aux_fracFun (L := L) D hadd hmul (algebraMap R L r) = algebraMap R L (D r) := by
  rw [combQA_jet_aux_fracFun, combQA_jet_aux_dualLift, IsLocalization.lift_eq]
  simp only [combQA_jet_aux_dualHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- A derivation of the fraction field vanishing on the ring vanishes. -/
theorem combQA_jet_aux_deriv_eq_zero (D : Derivation ℤ L L)
    (h : ∀ r : R, D (algebraMap R L r) = 0) (x : L) : D x = 0 := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [Derivation.leibniz_div, h, h, smul_zero, smul_zero, sub_zero, smul_zero]

/-- Two derivations of the fraction field commute as soon as they commute on the ring. -/
theorem combQA_jet_aux_comm_of_comm (E₁ E₂ : Derivation ℤ L L)
    (h : ∀ r : R, E₁ (E₂ (algebraMap R L r)) = E₂ (E₁ (algebraMap R L r))) (y : L) :
    E₁ (E₂ y) = E₂ (E₁ y) := by
  have h0 := combQA_jet_aux_deriv_eq_zero (R := R) ⁅E₁, E₂⁆ (fun r ↦ by
    rw [Derivation.commutator_apply, h, sub_self]) y
  rw [Derivation.commutator_apply, sub_eq_zero] at h0
  exact h0

end Frac

/-- A derivation of a field mapping a set `S` into the subfield generated by `S` maps that
subfield into itself. -/
theorem combQA_jet_aux_deriv_mem_closure {L : Type*} [Field L] (D : Derivation ℤ L L) (S : Set L)
    (h : ∀ x ∈ S, D x ∈ Subfield.closure S) {x : L} (hx : x ∈ Subfield.closure S) :
    D x ∈ Subfield.closure S := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact h x hx
  | one =>
    rw [Derivation.map_one_eq_zero]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | neg x hx ih =>
    rw [map_neg]
    exact neg_mem ih
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

/-- An additive map of a field satisfying the Leibniz rule, as a `ℤ`-derivation (for the
canonical `ℤ`-algebra structure of the field). -/
noncomputable def combQA_jet_aux_ofLeibniz {L : Type*} [Field L] (D : L → L)
    (hadd : ∀ x y, D (x + y) = D x + D y) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) :
    Derivation ℤ L L :=
  Derivation.mk' (AddMonoidHom.mk' D hadd).toIntLinearMap fun a b ↦ by
    rw [smul_eq_mul, smul_eq_mul]
    exact hmul a b

/-! ### The differential field `Frac ℂ⟦q, u⟧` over `ℂ(q, u)` -/

/-- The field `L = Frac ℂ⟦q, u⟧` containing the four germs. -/
abbrev combQA_JetField : Type := FractionRing (MvPowerSeries (Fin 2) ℂ)

/-- `L` has characteristic zero. -/
instance combQA_jetField_charZero : CharZero combQA_JetField := algebraRat.charZero _

/-- The subfield `K = ℂ(q, u)` of `L`: the subfield generated by the polynomials in `q, u`. -/
noncomputable def combQA_ratSubfield : Subfield combQA_JetField :=
  Subfield.closure (Set.range (algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField))

/-- `δ = u ∂_u` is additive on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_euler_add (x y : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (x + y) =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 x +
        MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 y := by
  rw [map_add, mul_add]

/-- The Leibniz rule for `δ = u ∂_u` on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_euler_mul (x y : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (x * y) =
      x * (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 y) +
        y * (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 x) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The Leibniz rule for `∂_q` on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_dq_mul (x y : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv 0 (x * y) =
      x * MvPowerSeries.pderiv 0 y + y * MvPowerSeries.pderiv 0 x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The partial derivatives `∂_q` and `∂_u` of `ℂ⟦q, u⟧` commute. -/
theorem combQA_jet_aux_pderiv_comm (G : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 G) =
      MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 G) := by
  ext n
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, add_right_comm]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  simp
  ring

/-- `δ ∂_q = ∂_q δ` on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_euler_dq_comm (G : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 G) =
      MvPowerSeries.pderiv 0 (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G) := by
  rw [Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne (by decide), smul_zero, add_zero,
    smul_eq_mul, combQA_jet_aux_pderiv_comm]

/-- The extension of `δ = u ∂_u` to `L = Frac ℂ⟦q, u⟧`, as a function. -/
noncomputable def combQA_jet_aux_eulerFun : combQA_JetField → combQA_JetField :=
  combQA_jet_aux_fracFun
    (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G)
    combQA_jet_aux_euler_add combQA_jet_aux_euler_mul

/-- The extension of `∂_q` to `L = Frac ℂ⟦q, u⟧`, as a function. -/
noncomputable def combQA_jet_aux_dqFun : combQA_JetField → combQA_JetField :=
  combQA_jet_aux_fracFun (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.pderiv 0 G)
    (fun x y ↦ map_add _ x y) combQA_jet_aux_dq_mul

/-- The extension of `δ` restricts to `u ∂_u` on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_eulerFun_algebraMap (G : MvPowerSeries (Fin 2) ℂ) :
    combQA_jet_aux_eulerFun (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G) :=
  combQA_jet_aux_fracFun_algebraMap _ _ _ G

/-- The extension of `∂_q` restricts to `∂_q` on `ℂ⟦q, u⟧`. -/
theorem combQA_jet_aux_dqFun_algebraMap (G : MvPowerSeries (Fin 2) ℂ) :
    combQA_jet_aux_dqFun (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G) :=
  combQA_jet_aux_fracFun_algebraMap _ _ _ G

/-- An additive map of `L` satisfying the Leibniz rule, as an element of the type of
`ℤ`-derivations of `L` used in the statements of this file. -/
noncomputable def combQA_jet_aux_jetDeriv (D : combQA_JetField → combQA_JetField)
    (hadd : ∀ x y, D (x + y) = D x + D y) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) :
    Derivation ℤ combQA_JetField combQA_JetField where
  toFun := D
  map_add' := hadd
  map_smul' n x :=
    (congrArg D (int_smul_eq_zsmul (Algebra.toModule : Module ℤ combQA_JetField) n x)).trans
      (map_zsmul (AddMonoidHom.mk' D hadd) n x)
  map_one_eq_zero' := by
    have h1 := hmul 1 1
    rw [mul_one, one_mul] at h1
    exact left_eq_add.mp h1
  leibniz' a b := by
    rw [smul_eq_mul, smul_eq_mul]
    exact hmul a b

/-- The Leibniz rule for a derivation of `L`, in multiplicative form. -/
theorem combQA_jet_aux_leibniz (D : Derivation ℤ combQA_JetField combQA_JetField)
    (x y : combQA_JetField) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The image in `L` of a polynomial is the image of its power series expansion. -/
theorem combQA_jet_aux_algebraMap_poly (p : MvPolynomial (Fin 2) ℂ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField p =
      algebraMap (MvPowerSeries (Fin 2) ℂ) combQA_JetField (p : MvPowerSeries (Fin 2) ℂ) := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)
    combQA_JetField, MvPowerSeries.algebraMap_apply']
  simp

/-- The polynomials embed into `L`. -/
theorem combQA_jet_aux_algebraMap_poly_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField) := by
  intro p q h
  rw [combQA_jet_aux_algebraMap_poly, combQA_jet_aux_algebraMap_poly] at h
  exact MvPolynomial.coe_injective _ _ (IsFractionRing.injective _ _ h)

/-- Membership in the range of `K → L` is membership in the subfield `K`. -/
theorem combQA_jet_aux_mem_range_iff (x : combQA_JetField) :
    x ∈ Set.range (algebraMap combQA_ratSubfield combQA_JetField) ↔ x ∈ combQA_ratSubfield :=
  ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- The images of the polynomials lie in `K = ℂ(q, u)`. -/
theorem combQA_jet_aux_poly_mem (p : MvPolynomial (Fin 2) ℂ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField p ∈ combQA_ratSubfield :=
  Subfield.subset_closure ⟨p, rfl⟩

/-- An additive map of `L` satisfying the Leibniz rule and mapping (the images of) polynomials
to polynomials maps `K = ℂ(q, u)` into itself. -/
theorem combQA_jet_aux_ratSubfield_stable (D : combQA_JetField → combQA_JetField)
    (hadd : ∀ x y, D (x + y) = D x + D y) (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hD : ∀ p : MvPolynomial (Fin 2) ℂ, ∃ r : MvPolynomial (Fin 2) ℂ,
      D (algebraMap _ combQA_JetField p) = algebraMap _ combQA_JetField r)
    (k : combQA_ratSubfield) :
    D (algebraMap combQA_ratSubfield combQA_JetField k) ∈
      Set.range (algebraMap combQA_ratSubfield combQA_JetField) := by
  rw [combQA_jet_aux_mem_range_iff]
  refine combQA_jet_aux_deriv_mem_closure (combQA_jet_aux_ofLeibniz D hadd hmul) _ ?_ k.2
  rintro _ ⟨p, rfl⟩
  obtain ⟨r, hr⟩ := hD p
  change D (algebraMap _ combQA_JetField p) ∈ _
  rw [hr]
  exact combQA_jet_aux_poly_mem r

/-- A map of `L` extending `u ∂_u` maps polynomials to polynomials. -/
theorem combQA_jet_aux_euler_poly (D₁ : combQA_JetField → combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (p : MvPolynomial (Fin 2) ℂ) : ∃ r : MvPolynomial (Fin 2) ℂ,
      D₁ (algebraMap _ combQA_JetField p) = algebraMap _ combQA_JetField r := by
  refine ⟨MvPolynomial.X 1 * MvPolynomial.pderiv 1 p, ?_⟩
  rw [combQA_jet_aux_algebraMap_poly, combQA_jet_aux_algebraMap_poly, h1,
    MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPowerSeries.pderiv_coe]

/-- A map of `L` extending `∂_q` maps polynomials to polynomials. -/
theorem combQA_jet_aux_dq_poly (D₂ : combQA_JetField → combQA_JetField)
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G))
    (p : MvPolynomial (Fin 2) ℂ) : ∃ r : MvPolynomial (Fin 2) ℂ,
      D₂ (algebraMap _ combQA_JetField p) = algebraMap _ combQA_JetField r := by
  refine ⟨MvPolynomial.pderiv 0 p, ?_⟩
  rw [combQA_jet_aux_algebraMap_poly, combQA_jet_aux_algebraMap_poly, h2,
    MvPowerSeries.pderiv_coe]

/-- The derivations `δ = u ∂_u` and `∂_q` extend from `ℂ⟦q, u⟧` to `L = Frac ℂ⟦q, u⟧`; the
extensions commute and map `K = ℂ(q, u)` into itself. -/
theorem combQA_jetField_derivations :
    ∃ D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField,
      (∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
        algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G)) ∧
      (∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
        algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) ∧
      (∀ y, D₁ (D₂ y) = D₂ (D₁ y)) ∧
      (∀ k : combQA_ratSubfield, D₁ (algebraMap combQA_ratSubfield combQA_JetField k) ∈
        Set.range (algebraMap combQA_ratSubfield combQA_JetField)) ∧
      ∀ k : combQA_ratSubfield, D₂ (algebraMap combQA_ratSubfield combQA_JetField k) ∈
        Set.range (algebraMap combQA_ratSubfield combQA_JetField) := by
  have a1 := combQA_jet_aux_fracFun_add (L := combQA_JetField)
    (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G)
    combQA_jet_aux_euler_add combQA_jet_aux_euler_mul
  have m1 := combQA_jet_aux_fracFun_mul (L := combQA_JetField)
    (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G)
    combQA_jet_aux_euler_add combQA_jet_aux_euler_mul
  have a2 := combQA_jet_aux_fracFun_add (L := combQA_JetField)
    (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.pderiv 0 G)
    (fun x y ↦ map_add _ x y) combQA_jet_aux_dq_mul
  have m2 := combQA_jet_aux_fracFun_mul (L := combQA_JetField)
    (fun G : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.pderiv 0 G)
    (fun x y ↦ map_add _ x y) combQA_jet_aux_dq_mul
  refine ⟨combQA_jet_aux_jetDeriv combQA_jet_aux_eulerFun a1 m1,
    combQA_jet_aux_jetDeriv combQA_jet_aux_dqFun a2 m2, combQA_jet_aux_eulerFun_algebraMap,
    combQA_jet_aux_dqFun_algebraMap, fun y ↦ ?_,
    combQA_jet_aux_ratSubfield_stable _ a1 m1
      (combQA_jet_aux_euler_poly _ combQA_jet_aux_eulerFun_algebraMap),
    combQA_jet_aux_ratSubfield_stable _ a2 m2
      (combQA_jet_aux_dq_poly _ combQA_jet_aux_dqFun_algebraMap)⟩
  refine combQA_jet_aux_comm_of_comm (R := MvPowerSeries (Fin 2) ℂ)
    (combQA_jet_aux_ofLeibniz combQA_jet_aux_eulerFun a1 m1)
    (combQA_jet_aux_ofLeibniz combQA_jet_aux_dqFun a2 m2) (fun r ↦ ?_) y
  change combQA_jet_aux_eulerFun (combQA_jet_aux_dqFun (algebraMap _ combQA_JetField r)) =
    combQA_jet_aux_dqFun (combQA_jet_aux_eulerFun (algebraMap _ combQA_JetField r))
  rw [combQA_jet_aux_dqFun_algebraMap, combQA_jet_aux_eulerFun_algebraMap,
    combQA_jet_aux_eulerFun_algebraMap, combQA_jet_aux_dqFun_algebraMap,
    combQA_jet_aux_euler_dq_comm]

/-- The jets in `L` of the image of a series are the images of its mixed jets. -/
theorem combQA_jet_aux_jet_algebraMap (D₁ D₂ : combQA_JetField → combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G))
    (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    combA_jet D₁ D₂ (algebraMap _ combQA_JetField G) a b =
      algebraMap _ combQA_JetField (mixedJet G a b) := by
  have hb : ∀ b : ℕ, D₂^[b] (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField ((⇑(MvPowerSeries.pderiv 0))^[b] G) := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih => rw [Function.iterate_succ_apply', ih, h2, Function.iterate_succ_apply']
  rw [combA_jet, mixedJet, hb]
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, h1, Function.iterate_succ_apply']

/-- The embedding `ℂ[q, u] → K = ℂ(q, u)`. -/
noncomputable def combQA_jet_aux_polyToRat : MvPolynomial (Fin 2) ℂ →+* combQA_ratSubfield :=
  (algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField).codRestrict combQA_ratSubfield
    combQA_jet_aux_poly_mem

/-- The embedding `ℂ[q, u] → K` is injective. -/
theorem combQA_jet_aux_polyToRat_injective : Function.Injective combQA_jet_aux_polyToRat :=
  fun _ _ h ↦ combQA_jet_aux_algebraMap_poly_injective (congrArg Subtype.val h)

/-- Every element of `K = ℂ(q, u)` is a quotient of polynomials. -/
theorem combQA_jet_aux_exists_frac {x : combQA_JetField} (hx : x ∈ combQA_ratSubfield) :
    ∃ p q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧
      x * algebraMap _ combQA_JetField q = algebraMap _ combQA_JetField p := by
  have hne : ∀ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 →
      algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField p ≠ 0 := fun p hp h0 ↦
    hp (combQA_jet_aux_algebraMap_poly_injective (h0.trans (map_zero _).symm))
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨p, 1, one_ne_zero, by rw [map_one, mul_one]⟩
  | one => exact ⟨1, 1, one_ne_zero, by rw [map_one, mul_one]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨p₁, q₁, hq₁, h₁⟩ := ihx
    obtain ⟨p₂, q₂, hq₂, h₂⟩ := ihy
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]
    ring
  | neg x _ ih =>
    obtain ⟨p, q, hq, h⟩ := ih
    exact ⟨-p, q, hq, by rw [map_neg, ← h, neg_mul]⟩
  | inv x _ ih =>
    obtain ⟨p, q, hq, h⟩ := ih
    by_cases hp : p = 0
    · have hx0 : x = 0 := by
        rw [hp, map_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (hne q hq)
      exact ⟨0, 1, one_ne_zero, by rw [hx0, inv_zero, zero_mul, map_zero]⟩
    · have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h
        exact hne p hp h.symm
      refine ⟨q, p, hp, ?_⟩
      rw [← h]
      field_simp
  | mul x y _ _ ihx ihy =>
    obtain ⟨p₁, q₁, hq₁, h₁⟩ := ihx
    obtain ⟨p₂, q₂, hq₂, h₂⟩ := ihy
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_mul, map_mul, ← h₁, ← h₂]
    ring

/-- Clearing denominators: a polynomial over `K = ℂ(q, u)` is, up to a nonzero factor of
`ℂ[q, u]`, a polynomial over `ℂ[q, u]`. -/
theorem combQA_jet_aux_clear (P : MvPolynomial (ℕ × ℕ) combQA_ratSubfield) :
    ∃ c : MvPolynomial (Fin 2) ℂ, c ≠ 0 ∧
      ∃ P₀ : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ),
        MvPolynomial.map combQA_jet_aux_polyToRat P₀ =
          MvPolynomial.C (combQA_jet_aux_polyToRat c) * P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m k =>
    obtain ⟨p, q, hq, h⟩ := combQA_jet_aux_exists_frac k.2
    refine ⟨q, hq, MvPolynomial.monomial m p, ?_⟩
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    refine Subtype.ext ?_
    change algebraMap _ combQA_JetField p = algebraMap _ combQA_JetField q * (k : combQA_JetField)
    rw [← h, mul_comm]
  | add P Q ihP ihQ =>
    obtain ⟨c₁, hc₁, P₁, h₁⟩ := ihP
    obtain ⟨c₂, hc₂, P₂, h₂⟩ := ihQ
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, MvPolynomial.C c₂ * P₁ + MvPolynomial.C c₁ * P₂, ?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, h₁, h₂, map_mul,
      map_mul]
    ring

/-- Evaluation at images of series commutes with the embeddings `ℂ[q, u] → K` and
`ℂ⟦q, u⟧ → L`. -/
theorem combQA_jet_aux_aeval_map (g : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ)
    (P₀ : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ)) :
    MvPolynomial.aeval (fun ab ↦ algebraMap _ combQA_JetField (g ab))
        (MvPolynomial.map combQA_jet_aux_polyToRat P₀) =
      algebraMap _ combQA_JetField (MvPolynomial.aeval g P₀) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_comp_left]
  rfl

/-- If `Q G = P` for polynomials `P` and `Q ≠ 0`, the image of `G` in `L` lies in
`K = ℂ(q, u)`. -/
theorem combQA_jet_aux_mem_of_isRat {G : MvPowerSeries (Fin 2) ℂ}
    (hG : combQA_jet_aux_IsRat G) :
    algebraMap _ combQA_JetField G ∈ combQA_ratSubfield := by
  obtain ⟨P, Q, hQ, h⟩ := hG
  have h2 := congrArg (algebraMap (MvPowerSeries (Fin 2) ℂ) combQA_JetField) h
  rw [map_mul, ← combQA_jet_aux_algebraMap_poly, ← combQA_jet_aux_algebraMap_poly] at h2
  have hne : algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField Q ≠ 0 := fun h0 ↦
    hQ (combQA_jet_aux_algebraMap_poly_injective (h0.trans (map_zero _).symm))
  have h3 : algebraMap (MvPowerSeries (Fin 2) ℂ) combQA_JetField G =
      algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField P /
        algebraMap (MvPolynomial (Fin 2) ℂ) combQA_JetField Q := by
    rw [eq_div_iff hne, mul_comm]
    exact h2
  rw [h3]
  exact div_mem (combQA_jet_aux_poly_mem P) (combQA_jet_aux_poly_mem Q)

/-- For derivations of `L` extending `u ∂_u` and `∂_q`, a series `G` satisfies a nonzero
algebraic partial differential equation over `K = ℂ(q, u)` in `L` (`combA_SatisfiesPDE`) iff it
satisfies one with coefficients in `ℂ[q, u]` (`SatisfiesADE₂`). -/
theorem combQA_PDE_iff (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G))
    (G : MvPowerSeries (Fin 2) ℂ) :
    combA_SatisfiesPDE combQA_ratSubfield D₁ D₂ (algebraMap _ combQA_JetField G) ↔
      SatisfiesADE₂ G := by
  have hjet : (fun ab : ℕ × ℕ ↦ combA_jet D₁ D₂ (algebraMap _ combQA_JetField G) ab.1 ab.2) =
      fun ab ↦ algebraMap _ combQA_JetField (mixedJet G ab.1 ab.2) :=
    funext fun ab ↦ combQA_jet_aux_jet_algebraMap D₁ D₂ h1 h2 G ab.1 ab.2
  constructor
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨c, hc, P₀, hP₀⟩ := combQA_jet_aux_clear P
    refine ⟨P₀, ?_, ?_⟩
    · rintro rfl
      rw [map_zero] at hP₀
      rcases mul_eq_zero.mp hP₀.symm with h | h
      · rw [MvPolynomial.C_eq_zero] at h
        exact hc (combQA_jet_aux_polyToRat_injective (h.trans (map_zero _).symm))
      · exact hP0 h
    · apply IsFractionRing.injective (MvPowerSeries (Fin 2) ℂ) combQA_JetField
      rw [map_zero, ← combQA_jet_aux_aeval_map, hP₀, map_mul, ← hjet, hP, mul_zero]
  · rintro ⟨P₀, hP0, hP⟩
    refine ⟨MvPolynomial.map combQA_jet_aux_polyToRat P₀, fun h ↦ ?_, ?_⟩
    · exact hP0 (MvPolynomial.map_injective _ combQA_jet_aux_polyToRat_injective
        (h.trans (map_zero _).symm))
    · rw [hjet, combQA_jet_aux_aeval_map, hP, map_zero]

/-- **CP1** (l.986-991) for the germs: in `L = Frac ℂ⟦q, u⟧` over `K = ℂ(q, u)`, with
`D₁ = u ∂_u` and `D₂ = ∂_q`, `trdeg_K K(J_N(𝓕)) ≤ trdeg_K K(J_N(𝒫)) + 1` for `𝒫 = 𝓕 + h₀`. -/
theorem combQA_trdeg_F_le_P (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (N : ℕ) :
    Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
      Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂)) N)) + 1 := by
  have hK₁ := combQA_jet_aux_ratSubfield_stable D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁)
    (combQA_jet_aux_euler_poly D₁ h1)
  have hK₂ := combQA_jet_aux_ratSubfield_stable D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂)
    (combQA_jet_aux_dq_poly D₂ h2)
  have hh1 : D₁ (algebraMap _ combQA_JetField elementaryPart₂) ∈
      Set.range (algebraMap combQA_ratSubfield combQA_JetField) := by
    rw [combQA_jet_aux_mem_range_iff, h1]
    exact combQA_jet_aux_mem_of_isRat (combQA_elementary_jet_rational 1 0 (by norm_num))
  have hh2 : D₂ (algebraMap _ combQA_JetField elementaryPart₂) ∈
      Set.range (algebraMap combQA_ratSubfield combQA_JetField) := by
    rw [combQA_jet_aux_mem_range_iff, h2]
    exact combQA_jet_aux_mem_of_isRat (combQA_elementary_jet_rational 0 1 (by norm_num))
  rw [map_add]
  exact combQA_trdeg_jet_add_le
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂)) hK₁ hK₂ _ _ hh1 hh2 N

end Ising3D
