module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

private theorem eval_aeval_eq {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem coordFibre_finite {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : IsFiniteCoord P coord) (s : Fin d → ℂ) :
    (coordFibre P coord s).Finite := by
  classical
  choose E hEm hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, evalPair] at h0
  exact (Polynomial.mem_roots ((hEm i).map _).ne_zero).2 h0

private theorem exists_linear_injOn {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have hnull : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v hv
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have hall : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [hnull (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := hall.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun hne => hb (x, y) ⟨hx, hy⟩ hne ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem ae_linear_neBot (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem graphPresentationAtSmoothPointOf_holds : GraphPresentationAtSmoothPointOf := by
  intro hExists hA hB hC hD hE hF hG ι _ P hP h p hp hhp E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hΦp hΦV
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [hΦp]; exact hcov
  have hhP : h ∉ P := fun hm => hhp ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, 𝒢₀, h𝒢₀⟩ := hExists ι P hP h hhP
  have hrank := hC ι P h d 𝒢₀ hP h𝒢₀ E Φ V w₀ hV hw₀ hΦ hinj hΦV hcov'
  have hdisc : aeval 𝒢₀.coord 𝒢₀.disc ∉ P := h𝒢₀.2.2.2.1 _ h𝒢₀.2.2.1
  have hg : h * aeval 𝒢₀.coord 𝒢₀.disc ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim hhP hdisc
  have := ae_linear_neBot ι d
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := ((hD ι P h d 𝒢₀ hP h𝒢₀).and
    ((hE ι P h d 𝒢₀ hP h𝒢₀ _ p hg).and ((hF ι P h d 𝒢₀ hP h𝒢₀ p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj hΦV hcov' hrank)))).exists
  rw [hΦp] at ha4
  have hgood : ∀ x ∈ coordFibre P (linearCoord a) (fun j => eval p (linearCoord a j)),
      CoordInjectiveNear P (linearCoord a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, hhp⟩
    · have hgx : eval x (h * aeval 𝒢₀.coord 𝒢₀.disc) ≠ 0 := fun h0 => hxp (ha2 x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨ha3 x hx hxp ?_, hx1⟩
      rwa [eval_aeval_eq] at hx2
  obtain ⟨b, hb⟩ := exists_linear_injOn (coordFibre_finite ha1
    (fun j => eval p (linearCoord a j)))
  obtain ⟨𝒢, -, -, h𝒢, hdisc𝒢⟩ := hA ι P hP h d (linearCoord a) _ p ha1 hp
    (fun x hx => (hgood x hx).2) hb (hB ι P d (linearCoord a) p ha1 hp fun x hx => (hgood x hx).1)
  exact ⟨d, 𝒢, h𝒢, hdisc𝒢⟩

end AbcNumberFields.ThetaHeights
