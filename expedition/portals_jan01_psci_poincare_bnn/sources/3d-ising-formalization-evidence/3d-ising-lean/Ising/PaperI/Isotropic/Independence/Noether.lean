import Ising.Shared.Foundations.Prelude

/-!
# The filtration bound from Noether normalisation (proof of Lemma `lem:hilbert`)

The proof of Lemma `lem:hilbert` of the combined manuscript (l.2241-2251) records the growth of
the degree filtration of the finitely generated domain `A = ℚ[z, h, …, h^{(r₀)}, s⁻¹]`:

> invoke Noether normalization [Eisenbud, Theorem 13.3]: setting `s₀ = dim A`, there exists a
> polynomial subalgebra `B = ℚ[t₁, …, t_{s₀}]` over which `A` is a finitely generated module.
> Choose `B`-module generators `e₁, …, e_D` of `A` containing `1`. For the algebra generators
> `xᵢ` of `A`, expand `xᵢ e_l = Σ_k M_{i,k,l}(t) e_k`, `C₀ = max(1, deg_t M_{i,k,l})`. Induction
> on the length of a monomial in the `xᵢ` then yields `A_n ⊆ Σ_k B_{≤ C₀ n} e_k` and
> `dim_ℚ A_n ≤ D binom(C₀ n + s₀, s₀) = O((n + 1)^{s₀}) = O((n + 1)^{r+1})`.

The library bypasses this step (box filtration, `artIndep_box_finrank_le`). Here it is stated
for a finitely generated domain `A` over a field `k` with algebra generators `x₁, …, x_q`; the
dimension `s₀` is the transcendence degree of `A` over `k`.

* `combQI_degFilt k x n`: the space `A_n` spanned by the monomials of total degree `≤ n` in the
  generators.
* `combQI_finrank_restrictTotalDegree`: there are `binom(m + s, s)` monomials of degree `≤ m`
  in `s` variables.
* `combQI_noether_expansion`: Noether normalisation `g : k[t₁, …, t_{s₀}] → A`, module
  generators `e₀ = 1, e₁, …, e_D`, the constant `C₀ ≥ 1` and the inclusion
  `A_n ⊆ Σ_l B_{≤ C₀ n} e_l`.
* `combQI_noether_finrank_le` (`dim_k A_n ≤ D binom(C₀ n + s₀, s₀)`) and
  `combQI_noether_finrank_O` (`dim_k A_n = O((n + 1)^s)` whenever `trdeg_k A ≤ s`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

universe u v

section Noether

variable {k : Type v} {A : Type u} [Field k] [CommRing A] [Algebra k A]

variable (k) in
/-- The degree filtration `A_n` of a `k`-algebra with chosen generators `x₁, …, x_q`: the
`k`-span of the monomials of total degree at most `n` in the `xᵢ`, i.e. the image under
evaluation at `x` of the polynomials of total degree `≤ n`. -/
def combQI_degFilt {q : ℕ} (x : Fin q → A) (n : ℕ) : Submodule k A :=
  (MvPolynomial.restrictTotalDegree (Fin q) k n).map (MvPolynomial.aeval x).toLinearMap

/-- Membership in `A_n`: the values at `x` of the polynomials of total degree `≤ n`. -/
theorem combQI_mem_degFilt {q : ℕ} (x : Fin q → A) (n : ℕ) (a : A) :
    a ∈ combQI_degFilt k x n ↔
      ∃ p : MvPolynomial (Fin q) k, p.totalDegree ≤ n ∧ MvPolynomial.aeval x p = a := by
  rw [combQI_degFilt, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp, rfl⟩

/-- The hockey-stick identity for multiset coefficients:
`Σ_{j ≤ m} multichoose(s, j) = binom(m + s, s)`. -/
theorem combQI_sum_multichoose (s m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.multichoose s j = Nat.choose (m + s) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.multichoose_eq]
    cases s with
    | zero => simp
    | succ t =>
      have h1 : t + 1 + (m + 1) - 1 = m + (t + 1) := by omega
      have h2 : m + 1 + (t + 1) = m + (t + 1) + 1 := by omega
      have h3 : (m + (t + 1)).choose (m + 1) = (m + (t + 1)).choose t :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [h1, h2, Nat.choose_succ_succ, h3, add_comm]

/-- **Counting monomials.** The space of polynomials of total degree at most `m` in `s`
variables has dimension `binom(m + s, s)`: the monomials of degree exactly `j` are counted by
`Finset.card_finsuppAntidiag_nat_eq_multichoose`. -/
theorem combQI_finrank_restrictTotalDegree (k : Type v) [Field k] (s m : ℕ) :
    Module.finrank k ↥(MvPolynomial.restrictTotalDegree (Fin s) k m) = Nat.choose (m + s) s := by
  classical
  set T : Finset (Fin s →₀ ℕ) := (Finset.range (m + 1)).biUnion fun j ↦
    (Finset.univ : Finset (Fin s)).finsuppAntidiag j with hT
  have hTmem : ∀ n : Fin s →₀ ℕ, n ∈ T ↔ (n.sum fun _ e ↦ e) ≤ m := by
    intro n
    simp only [hT, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag',
      Finset.subset_univ, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro h
      exact ⟨_, by omega, rfl⟩
  have hset : {n : Fin s →₀ ℕ | (n.sum fun _ e ↦ e) ≤ m} = ↑T := by
    ext n
    exact (hTmem n).symm
  have h1 : Module.finrank k ↥(MvPolynomial.restrictTotalDegree (Fin s) k m) =
      Nat.card ↥{n : Fin s →₀ ℕ | (n.sum fun _ e ↦ e) ≤ m} :=
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport k _)
  rw [h1, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hT, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ,
      Fintype.card_fin]
    exact combQI_sum_multichoose s m
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hi hj
    rw [Finset.mem_finsuppAntidiag] at hi hj
    exact hij (hi.1.symm.trans hj.1)

/-- **Noether normalisation and the expansion of the filtration** (the instance of
Eisenbud, Theorem 13.3, used in the manuscript). Let `A` be a domain generated over the field `k` by
`x₁, …, x_q`. There are `s₀` (the transcendence degree of `A`, the manuscript's `dim A`), an
injective finite homomorphism `g : B = k[t₁, …, t_{s₀}] → A`, elements `e₀ = 1, e₁, …, e_D` of
`A` and a constant `C₀ ≥ 1` such that every element of `A_n` is `Σ_l g(b_l) e_l` with
`b_l ∈ B` of total degree at most `C₀ n`: `A_n ⊆ Σ_l B_{≤ C₀ n} e_l`. (The `e_l` generate `A`
as a `B`-module: every element of `A` lies in some `A_n`.)

Proof: `exists_finite_inj_algHom_of_fg` (Mathlib's Noether normalisation); a finite spanning
family of `A` over `B`, prefixed by `1`; structure constants `e_l xᵢ = Σ g(M i l l₁) e_{l₁}` and
`C₀ = max(1, max deg M)`; induction on monomials (`MvPolynomial.induction_on_monomial`). The
transcendence degree is `s₀` because `A` is integral over `g(B)` (`lift_trdeg_add_eq`). -/
theorem combQI_noether_expansion [IsDomain A] {q : ℕ} (x : Fin q → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ (s₀ D C₀ : ℕ) (g : MvPolynomial (Fin s₀) k →ₐ[k] A) (e : Fin (D + 1) → A),
      Function.Injective g ∧ g.Finite ∧ (s₀ : Cardinal.{u}) = Algebra.trdeg k A ∧
      e 0 = 1 ∧ 1 ≤ C₀ ∧
      ∀ n : ℕ, ∀ a ∈ combQI_degFilt k x n, ∃ b : Fin (D + 1) → MvPolynomial (Fin s₀) k,
        (∀ l, (b l).totalDegree ≤ C₀ * n) ∧ a = ∑ l, g (b l) * e l := by
  classical
  have hft : Algebra.FiniteType k A := ⟨⟨Finset.univ.image x, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hx]⟩⟩
  obtain ⟨s₀, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let algB : Algebra (MvPolynomial (Fin s₀) k) A := g.toRingHom.toAlgebra
  have hmf : Module.Finite (MvPolynomial (Fin s₀) k) A := hfin
  have hsmul : ∀ (b : MvPolynomial (Fin s₀) k) (a : A), b • a = g b * a := fun b a ↦ by
    rw [Algebra.smul_def]
    rfl
  -- module generators, the first one being `1`
  obtain ⟨D, sgen, hspan⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s₀) k) (M := A)
  let e : Fin (D + 1) → A := Fin.cons 1 sgen
  have he0 : e 0 = 1 := rfl
  have hesucc : ∀ l : Fin D, e l.succ = sgen l := fun l ↦ rfl
  have hgen : ∀ a : A, ∃ b : Fin (D + 1) → MvPolynomial (Fin s₀) k,
      a = ∑ l, g (b l) * e l := by
    intro a
    have ha : a ∈ Submodule.span (MvPolynomial (Fin s₀) k) (Set.range sgen) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha
    refine ⟨Fin.cons 0 c, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, map_zero, zero_mul, zero_add, ← hc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.cons_succ, hesucc, hsmul]
  -- structure constants and the constant `C₀`
  have hM : ∀ (i : Fin q) (l : Fin (D + 1)), ∃ b : Fin (D + 1) → MvPolynomial (Fin s₀) k,
      e l * x i = ∑ l₁, g (b l₁) * e l₁ := fun i l ↦ hgen _
  choose M hMeq using hM
  set C₀ : ℕ := max 1 (Finset.univ.sup fun i : Fin q ↦ Finset.univ.sup fun l : Fin (D + 1) ↦
    Finset.univ.sup fun l₁ : Fin (D + 1) ↦ (M i l l₁).totalDegree) with hC₀
  have hMdeg : ∀ i l l₁, (M i l l₁).totalDegree ≤ C₀ := by
    intro i l l₁
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin q ↦ Finset.univ.sup
      fun l : Fin (D + 1) ↦ Finset.univ.sup fun l₁ : Fin (D + 1) ↦ (M i l l₁).totalDegree)
      (Finset.mem_univ i))
    refine le_trans ?_ (Finset.le_sup (f := fun l : Fin (D + 1) ↦ Finset.univ.sup
      fun l₁ : Fin (D + 1) ↦ (M i l l₁).totalDegree) (Finset.mem_univ l))
    exact Finset.le_sup (f := fun l₁ : Fin (D + 1) ↦ (M i l l₁).totalDegree) (Finset.mem_univ l₁)
  have hC1 : 1 ≤ C₀ := le_max_left _ _
  -- the spaces `W n = Σ_l B_{≤ C₀ n} e_l`
  let W : ℕ → Set A := fun n ↦ {a | ∃ b : Fin (D + 1) → MvPolynomial (Fin s₀) k,
    (∀ l, (b l).totalDegree ≤ C₀ * n) ∧ a = ∑ l, g (b l) * e l}
  have hgC : ∀ c : k, g (MvPolynomial.C c) = algebraMap k A c := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq]
    exact g.commutes c
  have hWC : ∀ (n : ℕ) (c : k), algebraMap k A c ∈ W n := by
    intro n c
    refine ⟨Pi.single 0 (MvPolynomial.C c), fun l ↦ ?_, ?_⟩
    · by_cases hl : l = 0
      · rw [hl, Pi.single_eq_same, MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
      · rw [Pi.single_eq_of_ne hl, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
    · rw [Finset.sum_eq_single 0 (fun l _ hl ↦ by
        rw [Pi.single_eq_of_ne hl, map_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, he0, mul_one, hgC]
  have hWadd : ∀ n a a₁, a ∈ W n → a₁ ∈ W n → a + a₁ ∈ W n := by
    rintro n _ _ ⟨b, hb, rfl⟩ ⟨b₁, hb₁, rfl⟩
    refine ⟨b + b₁, fun l ↦ ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hb l) (hb₁ l))
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Pi.add_apply, map_add, add_mul]
  have hWmono : ∀ n n₁, n ≤ n₁ → W n ⊆ W n₁ := by
    rintro n n₁ hnn _ ⟨b, hb, rfl⟩
    exact ⟨b, fun l ↦ (hb l).trans (Nat.mul_le_mul_left _ hnn), rfl⟩
  have hWmul : ∀ n (i : Fin q) a, a ∈ W n → a * x i ∈ W (n + 1) := by
    rintro n i _ ⟨b, hb, rfl⟩
    refine ⟨fun l₁ ↦ ∑ l, b l * M i l l₁, fun l₁ ↦ ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun l _ ↦ ?_
      calc (b l * M i l l₁).totalDegree
          ≤ (b l).totalDegree + (M i l l₁).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ C₀ * n + C₀ := add_le_add (hb l) (hMdeg i l l₁)
        _ = C₀ * (n + 1) := by ring
    · rw [Finset.sum_mul]
      calc ∑ l, g (b l) * e l * x i = ∑ l, ∑ l₁, g (b l) * (g (M i l l₁) * e l₁) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_assoc, hMeq, Finset.mul_sum]
        _ = ∑ l₁, ∑ l, g (b l) * (g (M i l l₁) * e l₁) := Finset.sum_comm
        _ = ∑ l₁, g (∑ l, b l * M i l l₁) * e l₁ := by
            refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_assoc]
  -- monomials, by induction on the monomial
  have hmono : ∀ (d : Fin q →₀ ℕ) (c : k), MvPolynomial.aeval x (MvPolynomial.monomial d c) ∈
      W (MvPolynomial.monomial d c).totalDegree := by
    refine MvPolynomial.induction_on_monomial
      (motive := fun p ↦ MvPolynomial.aeval x p ∈ W p.totalDegree) (fun c ↦ ?_)
      (fun p i hp ↦ ?_)
    · rw [MvPolynomial.aeval_C]
      exact hWC _ c
    · by_cases hp0 : p = 0
      · rw [hp0, zero_mul, map_zero, ← map_zero (algebraMap k A)]
        exact hWC _ 0
      · rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 (MvPolynomial.X_ne_zero i),
          MvPolynomial.totalDegree_X, map_mul, MvPolynomial.aeval_X]
        exact hWmul _ i _ hp
  have hWsum : ∀ n (t : Finset (Fin q →₀ ℕ)) (f : (Fin q →₀ ℕ) → A),
      (∀ d ∈ t, f d ∈ W n) → ∑ d ∈ t, f d ∈ W n := by
    intro n t f hf
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, ← map_zero (algebraMap k A)]
      exact hWC n 0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hWadd n _ _ (hf a (Finset.mem_insert_self a t))
        (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))
  have hfilt : ∀ n : ℕ, ∀ a ∈ combQI_degFilt k x n, a ∈ W n := by
    intro n a ha
    obtain ⟨p, hp, rfl⟩ := (combQI_mem_degFilt x n a).mp ha
    rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
    refine hWsum n _ _ fun d hd ↦ hWmono _ n ?_ (hmono d _)
    exact ((MvPolynomial.totalDegree_monomial_le d _).trans
      (MvPolynomial.le_totalDegree hd)).trans hp
  -- the transcendence degree: `A` is integral over `g(B)`
  have htr : (s₀ : Cardinal.{u}) = Algebra.trdeg k A := by
    have : IsScalarTower k (MvPolynomial (Fin s₀) k) A :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
    have : FaithfulSMul (MvPolynomial (Fin s₀) k) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have : Algebra.IsIntegral (MvPolynomial (Fin s₀) k) A := Algebra.IsIntegral.of_finite _ _
    have h0 : Algebra.trdeg (MvPolynomial (Fin s₀) k) A = 0 :=
      trdeg_eq_zero_iff.mpr inferInstance
    have h1 := lift_trdeg_add_eq k (MvPolynomial (Fin s₀) k) A
    rw [h0, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.lift_natCast, Cardinal.lift_zero, add_zero] at h1
    refine Cardinal.lift_injective.{v, u} ?_
    rw [Cardinal.lift_natCast]
    exact h1
  exact ⟨s₀, D, C₀, g, e, hinj, hfin, htr, he0, hC1, hfilt⟩

/-- **The filtration bound** (l.2248-2250): for a domain `A` generated over the field `k` by
`x₁, …, x_q`, with `s₀ = trdeg_k A`, there are `D` and `C₀ ≥ 1` such that
`dim_k A_n ≤ D binom(C₀ n + s₀, s₀)` for all `n`. -/
theorem combQI_noether_finrank_le [IsDomain A] {q : ℕ} (x : Fin q → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ s₀ D C₀ : ℕ, 1 ≤ C₀ ∧ (s₀ : Cardinal.{u}) = Algebra.trdeg k A ∧
      ∀ n : ℕ, Module.finrank k ↥(combQI_degFilt k x n) ≤ D * Nat.choose (C₀ * n + s₀) s₀ := by
  obtain ⟨s₀, D, C₀, g, e, -, -, htr, -, hC, hexp⟩ := combQI_noether_expansion x hx
  refine ⟨s₀, D + 1, C₀, hC, htr, fun n ↦ ?_⟩
  set V := MvPolynomial.restrictTotalDegree (Fin s₀) k (C₀ * n) with hV
  let Φ : (Fin (D + 1) → V) →ₗ[k] A :=
    ∑ l, (LinearMap.mulRight k (e l)) ∘ₗ g.toLinearMap ∘ₗ V.subtype ∘ₗ LinearMap.proj l
  have hle : combQI_degFilt k x n ≤ LinearMap.range Φ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := hexp n a ha
    refine ⟨fun l ↦ ⟨b l, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hb l)⟩, ?_⟩
    simp [Φ]
  calc Module.finrank k ↥(combQI_degFilt k x n)
      ≤ Module.finrank k ↥(LinearMap.range Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (Fin (D + 1) → V) := LinearMap.finrank_range_le Φ
    _ = (D + 1) * Module.finrank k V := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ = (D + 1) * Nat.choose (C₀ * n + s₀) s₀ := by
        rw [hV, combQI_finrank_restrictTotalDegree]

/-- **The filtration bound, `O`-form** (l.2250): `dim_k A_n = O((n + 1)^s)` for every
`s ≥ trdeg_k A`; in the manuscript `s₀ = dim A ≤ r + 1` and `s = r + 1`. -/
theorem combQI_noether_finrank_O [IsDomain A] {q : ℕ} (x : Fin q → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (s : ℕ)
    (hs : Algebra.trdeg k A ≤ (s : Cardinal.{u})) :
    ∃ C₁ : ℕ, ∀ n : ℕ, Module.finrank k ↥(combQI_degFilt k x n) ≤ C₁ * (n + 1) ^ s := by
  obtain ⟨s₀, D, C₀, -, htr, hb⟩ := combQI_noether_finrank_le x hx
  have hs₀ : s₀ ≤ s := by
    rw [← htr] at hs
    exact_mod_cast hs
  refine ⟨D * (C₀ + s₀) ^ s₀, fun n ↦ (hb n).trans ?_⟩
  have h1 : Nat.choose (C₀ * n + s₀) s₀ ≤ (C₀ * n + s₀) ^ s₀ := Nat.choose_le_pow _ _
  have h2 : C₀ * n + s₀ ≤ (C₀ + s₀) * (n + 1) := by nlinarith [Nat.zero_le (s₀ * n)]
  have h3 : (C₀ * n + s₀) ^ s₀ ≤ (C₀ + s₀) ^ s₀ * (n + 1) ^ s₀ := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h2 s₀
  have h4 : (n + 1) ^ s₀ ≤ (n + 1) ^ s := Nat.pow_le_pow_right (Nat.succ_pos n) hs₀
  calc D * Nat.choose (C₀ * n + s₀) s₀ ≤ D * ((C₀ + s₀) ^ s₀ * (n + 1) ^ s) :=
        Nat.mul_le_mul_left _ (h1.trans (h3.trans (Nat.mul_le_mul_left _ h4)))
    _ = D * (C₀ + s₀) ^ s₀ * (n + 1) ^ s := by ring

end Noether

end

end Ising3D
