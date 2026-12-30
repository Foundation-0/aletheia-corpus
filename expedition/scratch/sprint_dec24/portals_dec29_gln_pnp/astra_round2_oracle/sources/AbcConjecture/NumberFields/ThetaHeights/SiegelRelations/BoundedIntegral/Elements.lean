module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Filter Topology

private theorem exists_point_eq_zero_of_not_isUnit {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {u : B} (hu : ¬ IsUnit u) : ∃ y : B →ₐ[ℂ] ℂ, y u = 0 := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {u})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M) (Ideal.Quotient.mkₐ_surjective ℂ M)
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ M)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ M))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
  have hzero : Ideal.Quotient.mk M u = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl))
  simp [hzero]

theorem boundedIntegralOf_holds : BoundedIntegralOf := by
  intro hnear hinv A _ _ _ _ m k s r h C hh hbound
  by_contra hr
  let R := Algebra.adjoin ℂ (Set.range s)
  let K := FractionRing A
  let f : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hr isIntegral_zero
  have hr'0 : f r ≠ 0 := (map_ne_zero_iff f hf).2 hr0
  have hhr0 : f (h * r) ≠ 0 := (map_ne_zero_iff f hf).2 (mul_ne_zero hh hr0)
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hnot : ¬ IsIntegral R (f r) := fun hi =>
    hr ((isIntegral_algHom_iff (IsScalarTower.toAlgHom R A K) hf).1 hi)
  have hnu := hinv R K (f r) hr'0 hnot
  let B : Subalgebra ℂ K := Algebra.adjoin ℂ (Set.range (fun j => f (s j)) ∪ {(f r)⁻¹})
  have hBS : ∀ x ∈ B, x ∈ Algebra.adjoin R ({(f r)⁻¹} : Set K) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩ | hx
      · exact Subalgebra.algebraMap_mem _ (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : R)
      · exact Algebra.subset_adjoin hx
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply ℂ A K c]
      exact Subalgebra.algebraMap_mem _ (algebraMap ℂ R c)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hinvB : (f r)⁻¹ ∈ B := Algebra.subset_adjoin (Or.inr rfl)
  let u : B := ⟨(f r)⁻¹, hinvB⟩
  have hu : ¬ IsUnit u := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv' : (f r)⁻¹ * (v : K) = 1 := congrArg Subtype.val hv
    exact hnu (isUnit_iff_exists_inv.2 ⟨⟨v, hBS v v.2⟩, Subtype.ext hv'⟩)
  have : Algebra.FiniteType ℂ B := by
    have hfin : (Set.range (fun j => f (s j)) ∪ {(f r)⁻¹}).Finite :=
      (Set.finite_range _).union (Set.finite_singleton _)
    exact (Subalgebra.fg_iff_finiteType B).1 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  obtain ⟨y₀, hy₀⟩ := exists_point_eq_zero_of_not_isUnit hu
  let w := (f (h * r))⁻¹
  let D : Subalgebra ℂ K := f.range ⊔ Algebra.adjoin ℂ {w}
  have : Algebra.FiniteType ℂ D := by
    have hrange : f.range.FG := Algebra.map_top f ▸ (Algebra.FiniteType.out.map f)
    refine (Subalgebra.fg_iff_finiteType D).1 (hrange.sup ?_)
    simpa using Subalgebra.fg_adjoin_finset (R := ℂ) ({w} : Finset K)
  have hmemD : ∀ a, f a ∈ D := fun a => Algebra.mem_sup_left (f.mem_range_self a)
  have hwD : w ∈ D := Algebra.mem_sup_right (Algebra.subset_adjoin rfl)
  have hBD : B ≤ D := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨j, rfl⟩ | rfl)
    · exact hmemD _
    · have heq : (f r)⁻¹ = f h * w := by
        simp only [w, map_mul, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ ((map_ne_zero_iff f hf).2 hh), one_mul]
      rw [heq]
      exact mul_mem (hmemD h) hwD
  let ι := Subalgebra.inclusion hBD
  obtain ⟨x, -, hx⟩ := hnear B D ι (Subalgebra.inclusion_injective hBD) 1 one_ne_zero y₀
  let g : A →ₐ[ℂ] D := f.codRestrict D hmemD
  let φ : ℕ → A →ₐ[ℂ] ℂ := fun n => (x n).comp g
  have hφh : ∀ n, φ n h ≠ 0 := by
    intro n hzero
    have h1 : g h * (g r * ⟨w, hwD⟩) = 1 :=
      Subtype.ext (show f h * (f r * w) = 1 by
        rw [← mul_assoc, ← map_mul]
        exact mul_inv_cancel₀ hhr0)
    have h2 := congrArg (x n) h1
    rw [map_mul, map_one] at h2
    rw [show x n (g h) = 0 from hzero, zero_mul] at h2
    exact zero_ne_one h2
  have hs : ∀ j, ∃ c : ℂ, Tendsto (fun n => φ n (s j)) atTop (𝓝 c) := fun j =>
    ⟨_, hx ⟨f (s j), Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)⟩⟩
  choose c hc using hs
  have hu0 : Tendsto (fun n => x n (ι u)) atTop (𝓝 0) := hy₀ ▸ hx u
  have hprod : ∀ n, x n (ι u) * φ n r = 1 := by
    intro n
    have h1 : ι u * g r = 1 := Subtype.ext (show (f r)⁻¹ * f r = 1 from inv_mul_cancel₀ hr'0)
    show x n (ι u) * x n (g r) = 1
    rw [← map_mul, h1, map_one]
  have hlim : Tendsto (fun n => C * (1 + ∑ j, ‖φ n (s j)‖) ^ k) atTop
      (𝓝 (C * (1 + ∑ j, ‖c j‖) ^ k)) :=
    (((tendsto_finsetSum _ fun j _ => (hc j).norm).const_add 1).pow k).const_mul C
  have hev : ∀ᶠ n in atTop, ‖φ n r‖ ≤ C * (1 + ∑ j, ‖c j‖) ^ k + 1 :=
    (hlim.eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn =>
      (hbound _ (hφh n)).trans hn.le
  have hzero := hu0.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hev)
  simp only [hprod] at hzero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

end AbcNumberFields.ThetaHeights
