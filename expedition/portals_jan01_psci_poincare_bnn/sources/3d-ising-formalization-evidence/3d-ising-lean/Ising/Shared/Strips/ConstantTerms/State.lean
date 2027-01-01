import Ising.Shared.Strips.ConstantTerms.Map

/-!
# Graded states for the constant-term encoding of signed path sums

A *level* is a finitely supported function `g : X × ℕ →₀ K`: `g (x, k)` is the coefficient of
`s^x u^k`, where `x` is a position vector and `u` the auxiliary variable that is finally set to
`1`. A *state* is a sequence of levels `ℕ → (X × ℕ →₀ K)`, indexed by the power of `y`.

* `hopCT_spec g` is the specialisation `u = 1` of a level (sum over `k`).
* `hopCT_shift a g` translates the positions by `a` (multiplication by `s^a`).
* `hopCT_ind lam g` is the `u`-weighted indicator of the half-space `lam x ≥ 1`:
  `s^x u^k ↦ s^x u^(k + lam x)` if `lam x ≥ 1`, and `0` otherwise. At `u = 1` it is the
  restriction to the half-space (`hopCT_spec_ind`).
* `hopCT_sgn lam g = g - 2 • hopCT_ind lam g` multiplies, at `u = 1`, by the sign
  `-1` on `lam x ≥ 1` and `1` elsewhere; `hopCT_sgnList` iterates it over a list of forms.
* `hopCT_res Φ` is the resolvent of the free horizontal motion of `n` labels: the solution of
  `Ψ = Φ + y Σ_i (s_i + s_i⁻¹) Ψ`.

Also two generic facts on `Finsupp.mapDomain`: the value at a point as a `finsum` over a
parametrised fibre, and the compatibility with `Finsupp.filter`.
-/

noncomputable section

open Finset

namespace Ising3D

section generic

variable {A B T M : Type*} [AddCommMonoid M]

/-- Composing a finitely supported function with an injective map gives a function with
finite support. -/
theorem hopCT_finite_support_comp (g : A →₀ M) {φ : T → A} (hφ : Function.Injective φ) :
    (Function.support fun t ↦ g (φ t)).Finite := by
  refine (g.support.finite_toSet.preimage hφ.injOn).subset fun t ht ↦ ?_
  simpa using ht

/-- The value of a push-forward at `b`, when the fibre of `b` is parametrised by an injective
map `φ`: the sum of the values along the fibre. -/
theorem hopCT_mapDomain_fiber (g : A →₀ M) (f : A → B) (b : B) (φ : T → A)
    (hφ : Function.Injective φ) (hfib : ∀ a, f a = b ↔ a ∈ Set.range φ) :
    g.mapDomain f b = ∑ᶠ t, g (φ t) := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := g.support.preimage φ hφ.injOn)]
  · rw [← Finset.sum_preimage φ g.support hφ.injOn (fun a ↦ (Finsupp.single (f a) (g a)) b)]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [(hfib (φ t)).mpr ⟨t, rfl⟩, Finsupp.single_eq_same]
    · intro a _ ha
      exact Finsupp.single_eq_of_ne fun h ↦ ha ((hfib a).mp h.symm)
  · intro t ht
    simpa using ht

/-- Push-forward commutes with the restriction to the preimage of a set. -/
theorem hopCT_mapDomain_filter (f : A → B) (P : B → Prop) [DecidablePred P] (g : A →₀ M) :
    (g.filter fun a ↦ P (f a)).mapDomain f = (g.mapDomain f).filter P := by
  induction g using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, Finsupp.mapDomain_zero, Finsupp.filter_zero]
  | add g₁ g₂ h₁ h₂ =>
    rw [Finsupp.filter_add, Finsupp.mapDomain_add, h₁, h₂, Finsupp.mapDomain_add,
      Finsupp.filter_add]
  | single a c =>
    by_cases h : P (f a)
    · rw [Finsupp.filter_single_of_pos (fun a ↦ P (f a)) h, Finsupp.mapDomain_single,
        Finsupp.filter_single_of_pos P h]
    · rw [Finsupp.filter_single_of_neg (fun a ↦ P (f a)) h, Finsupp.mapDomain_zero,
        Finsupp.mapDomain_single, Finsupp.filter_single_of_neg P h]

end generic

section level

variable {X K : Type*} [CommRing K]

/-- The specialisation `u = 1` of a level: `(hopCT_spec g) x = Σ_k g (x, k)`. -/
def hopCT_spec : (X × ℕ →₀ K) →ₗ[K] (X →₀ K) :=
  Finsupp.lmapDomain K K Prod.fst

/-- The specialisation as a sum over all powers of `u`. -/
theorem hopCT_spec_apply (g : X × ℕ →₀ K) (x : X) : hopCT_spec g x = ∑ᶠ k : ℕ, g (x, k) :=
  hopCT_mapDomain_fiber g Prod.fst x (fun k ↦ (x, k)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    fun a ↦ ⟨fun h ↦ ⟨a.2, by rw [← h]⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]⟩

/-- A level involves only boundedly many powers of `u`. -/
theorem hopCT_exists_bound (g : X × ℕ →₀ K) : ∃ B : ℕ, ∀ x k, B ≤ k → g (x, k) = 0 := by
  refine ⟨g.support.sup Prod.snd + 1, fun x k hk ↦ ?_⟩
  by_contra hne
  have h := Finset.le_sup (f := Prod.snd) (Finsupp.mem_support_iff.mpr hne)
  have h' : k ≤ g.support.sup Prod.snd := h
  omega

/-- The specialisation as a finite sum, given a bound on the powers of `u`. -/
theorem hopCT_spec_apply_sum (g : X × ℕ →₀ K) {B : ℕ} (hB : ∀ x k, B ≤ k → g (x, k) = 0)
    (x : X) : hopCT_spec g x = ∑ k ∈ Finset.range B, g (x, k) := by
  rw [hopCT_spec_apply, finsum_eq_sum_of_support_subset]
  intro k hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hk (hB x k (not_lt.mp hlt))

/-- The specialisation of a level concentrated at one point. -/
theorem hopCT_spec_single [DecidableEq X] (a x : X) (k : ℕ) (c : K) :
    hopCT_spec (Finsupp.single (a, k) c) x = if a = x then c else 0 := by
  rw [hopCT_spec, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply]

/-- Translation of the positions of a level by `a`. -/
def hopCT_shift [AddGroup X] (a : X) (g : X × ℕ →₀ K) : X × ℕ →₀ K :=
  g.equivMapDomain ((Equiv.addRight a).prodCongr (Equiv.refl ℕ))

/-- The values of a translated level. -/
theorem hopCT_shift_apply [AddGroup X] (a : X) (g : X × ℕ →₀ K) (x : X) (k : ℕ) :
    hopCT_shift a g (x, k) = g (x - a, k) := by
  rw [hopCT_shift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]
  rfl

/-- Translation commutes with the specialisation. -/
theorem hopCT_spec_shift [AddGroup X] (a : X) (g : X × ℕ →₀ K) (x : X) :
    hopCT_spec (hopCT_shift a g) x = hopCT_spec g (x - a) := by
  rw [hopCT_spec_apply, hopCT_spec_apply]
  simp only [hopCT_shift_apply]

/-- The `u`-weighted indicator of the half-space `lam x ≥ 1`: the monomial `s^x u^k` goes to
`s^x u^(k + lam x)` if `lam x ≥ 1` and to `0` otherwise. -/
def hopCT_ind (lam : X → ℤ) (g : X × ℕ →₀ K) : X × ℕ →₀ K :=
  (g.filter fun q ↦ 1 ≤ lam q.1).mapDomain fun q ↦ (q.1, q.2 + (lam q.1).toNat)

/-- The shear `(x, k) ↦ (x, k + lam x)` is injective. -/
theorem hopCT_shear_injective (lam : X → ℤ) :
    Function.Injective fun q : X × ℕ ↦ (q.1, q.2 + (lam q.1).toNat) := by
  rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [Prod.mk.injEq, true_and]
  omega

/-- The values of the weighted indicator at the shifted powers of `u`. -/
theorem hopCT_ind_apply_add (lam : X → ℤ) (g : X × ℕ →₀ K) (x : X) (k : ℕ) :
    hopCT_ind lam g (x, k + (lam x).toNat) = if 1 ≤ lam x then g (x, k) else 0 := by
  have h := Finsupp.mapDomain_apply' Set.univ (g.filter fun q ↦ 1 ≤ lam q.1)
    (Set.subset_univ _) (hopCT_shear_injective lam).injOn (Set.mem_univ (x, k))
  rw [hopCT_ind]
  refine h.trans ?_
  rw [Finsupp.filter_apply]

/-- The weighted indicator vanishes at the powers of `u` below `lam x`. -/
theorem hopCT_ind_apply_of_lt (lam : X → ℤ) (g : X × ℕ →₀ K) (x : X) {k : ℕ}
    (hk : k < (lam x).toNat) : hopCT_ind lam g (x, k) = 0 := by
  rw [hopCT_ind]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨⟨x', k'⟩, h⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  omega

/-- The values of the weighted indicator. -/
theorem hopCT_ind_apply (lam : X → ℤ) (g : X × ℕ →₀ K) (x : X) (k : ℕ) :
    hopCT_ind lam g (x, k) =
      if 1 ≤ lam x ∧ (lam x).toNat ≤ k then g (x, k - (lam x).toNat) else 0 := by
  by_cases hk : (lam x).toNat ≤ k
  · have h := hopCT_ind_apply_add lam g x (k - (lam x).toNat)
    rw [Nat.sub_add_cancel hk] at h
    rw [h]
    simp only [hk, and_true]
  · rw [hopCT_ind_apply_of_lt lam g x (not_le.mp hk)]
    simp only [hk, and_false, ↓reduceIte]

/-- At `u = 1` the weighted indicator is the restriction to the half-space `lam x ≥ 1`. -/
theorem hopCT_spec_ind (lam : X → ℤ) (g : X × ℕ →₀ K) (x : X) :
    hopCT_spec (hopCT_ind lam g) x = if 1 ≤ lam x then hopCT_spec g x else 0 := by
  have h : hopCT_spec (hopCT_ind lam g) = (hopCT_spec g).filter fun x ↦ 1 ≤ lam x := by
    rw [hopCT_spec, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, hopCT_ind,
      ← Finsupp.mapDomain_comp]
    exact hopCT_mapDomain_filter Prod.fst (fun x ↦ 1 ≤ lam x) g
  rw [h, Finsupp.filter_apply]

/-- The `u`-weighted sign of the half-space `lam x ≥ 1`: `g - 2 • hopCT_ind lam g`. -/
def hopCT_sgn (lam : X → ℤ) (g : X × ℕ →₀ K) : X × ℕ →₀ K :=
  g - (2 : K) • hopCT_ind lam g

/-- The values of the weighted sign. -/
theorem hopCT_sgn_apply (lam : X → ℤ) (g : X × ℕ →₀ K) (q : X × ℕ) :
    hopCT_sgn lam g q = g q - 2 * hopCT_ind lam g q := by
  rw [hopCT_sgn, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]

/-- At `u = 1` the weighted sign multiplies by `-1` on the half-space `lam x ≥ 1` and by `1`
elsewhere. -/
theorem hopCT_spec_sgn (lam : X → ℤ) (g : X × ℕ →₀ K) (x : X) :
    hopCT_spec (hopCT_sgn lam g) x = (if 1 ≤ lam x then (-1 : K) else 1) * hopCT_spec g x := by
  rw [hopCT_sgn, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hopCT_spec_ind,
    smul_eq_mul]
  split_ifs <;> ring

/-- The weighted signs of a list of half-spaces, applied one after the other. -/
def hopCT_sgnList (lams : List (X → ℤ)) (g : X × ℕ →₀ K) : X × ℕ →₀ K :=
  lams.foldr hopCT_sgn g

/-- At `u = 1` the iterated weighted sign multiplies by the product of the signs. -/
theorem hopCT_spec_sgnList (lams : List (X → ℤ)) (g : X × ℕ →₀ K) (x : X) :
    hopCT_spec (hopCT_sgnList lams g) x =
      (lams.map fun lam ↦ if 1 ≤ lam x then (-1 : K) else 1).prod * hopCT_spec g x := by
  induction lams with
  | nil => simp [hopCT_sgnList]
  | cons lam lams ih =>
    rw [hopCT_sgnList, List.foldr_cons, hopCT_spec_sgn, ← hopCT_sgnList, ih, List.map_cons,
      List.prod_cons, mul_assoc]

end level

section resolvent

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The resolvent of the free horizontal motion of `n` labels: the solution `Ψ` of
`Ψ = Φ + y Σ_i (s_i + s_i⁻¹) Ψ`, level by level. -/
def hopCT_res (Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) : ℕ → ((Fin n → ℤ) × ℕ →₀ K)
  | 0 => Φ 0
  | h + 1 => Φ (h + 1) + ∑ i : Fin n, (hopCT_shift (Pi.single i 1) (hopCT_res Φ h) +
      hopCT_shift (-Pi.single i 1) (hopCT_res Φ h))

/-- The level `0` of the resolvent. -/
theorem hopCT_res_zero (Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) : hopCT_res Φ 0 = Φ 0 :=
  rfl

/-- The values of the level `h + 1` of the resolvent. -/
theorem hopCT_res_succ_apply (Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) (h : ℕ) (x : Fin n → ℤ)
    (k : ℕ) :
    hopCT_res Φ (h + 1) (x, k) = Φ (h + 1) (x, k) +
      ∑ i : Fin n, (hopCT_res Φ h (x - Pi.single i 1, k) +
        hopCT_res Φ h (x + Pi.single i 1, k)) := by
  rw [hopCT_res, Finsupp.add_apply, Finsupp.finsetSum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finsupp.add_apply, hopCT_shift_apply, hopCT_shift_apply, sub_neg_eq_add]

/-- The specialisation of the level `h + 1` of the resolvent. -/
theorem hopCT_spec_res_succ (Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) (h : ℕ) (x : Fin n → ℤ) :
    hopCT_spec (hopCT_res Φ (h + 1)) x = hopCT_spec (Φ (h + 1)) x +
      ∑ i : Fin n, (hopCT_spec (hopCT_res Φ h) (x - Pi.single i 1) +
        hopCT_spec (hopCT_res Φ h) (x + Pi.single i 1)) := by
  rw [hopCT_res, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_add, Finsupp.add_apply, hopCT_spec_shift, hopCT_spec_shift, sub_neg_eq_add]

end resolvent

end Ising3D
