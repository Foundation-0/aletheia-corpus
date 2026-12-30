import PCurvature.Monodromy.Scales.LiftingQuotients
import PCurvature.Monodromy.Scales.PolynomialFamily

noncomputable section
namespace PCurvatureTheory.Monodromy.Scales
open Hull Real Module MvPolynomial
open Filter hiding map map_map
variable {F ξ X Λ R : Type} [Field F] [NumberField F] {ι : F →+* ℂ} {𝒰 : Ultrafilter ℕ} [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)]
  [Fintype X] [Fintype Λ] [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] {z : ξ → ℂ}

theorem aeval_const (f : MvPolynomial ξ F) : aeval (algebraMap ℂ (CN 𝒰) ∘ z) (map (const ι 𝒰) f) = algebraMap ℂ _ (eval₂ ι z f) := by
  rw [aeval_def, eval₂_map, eval₂_comp_left]; rfl

theorem exists_subspace {k₀ k : ℕ} (hk : k ≤ k₀) {θ : MvPolynomial ξ ℂ →ₐ[ℂ] R} (onto : Function.Surjective θ)
    (ker : RingHom.ker θ ≤ point z ^ k₀ ⊔ closure ι z) (p : X → MvPolynomial ξ F) (Q : Λ → X → smallRing F top.1) (f : Λ → MvPolynomial ξ (FN ι 𝒰))
    (h : ∀ x, aeval (algebraMap ℂ (CN 𝒰) ∘ z) (map (const ι 𝒰) (p x) - ∑ l, FN.mk ι (Q l x) • f l) = 0) :
    ∀ᶠ C : ℝ in atTop, ∀ L : ℝ, ∀ᶠ N : ℕ in 𝒰, ∃ I : Submodule ℂ R, (∀ f ∈ point z ^ k, θ f ∈ I) ∧
      finrank ℂ I + finrank (CN 𝒰) (_ ⧸ point (algebraMap ℂ (CN 𝒰) ∘ z) ^ k ⊔ closure (algebraMap (FN ι 𝒰) _) (algebraMap ℂ (CN 𝒰) ∘ z)) = finrank ℂ R ∧
      Controls (fun x => θ (map ι (p x))) I (exp (C * N)) (exp (-L * N)) fun l x => ι ((Q l x).1 N) := by
  set J := point (algebraMap ℂ (CN 𝒰) ∘ z) ^ k ⊔ closure (algebraMap (FN ι 𝒰) _) (algebraMap ℂ (CN 𝒰) ∘ z)
  let u := (Ideal.Quotient.mkₐ ℂ J).comp (mapAlgHom (Algebra.ofId ℂ (CN 𝒰)))
  let w := (Ideal.Quotient.mkₐ (FN ι 𝒰) J).comp (mapAlgHom (Algebra.ofId (FN ι 𝒰) (CN 𝒰)))
  have same (f) : u (map ι f) = w (map (const ι 𝒰) f) := congrArg (Ideal.Quotient.mk J) ((map_map ..).trans (map_map (const ι 𝒰) (algebraMap _ _) f).symm)
  have rel (f) (h : aeval (algebraMap ℂ (CN 𝒰) ∘ z) f = 0) : w f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h))
  have pow : point z ^ k ≤ RingHom.ker u := fun f hf => by
    have : point z ≤ (point (algebraMap ℂ (CN 𝒰) ∘ z)).comap (map (algebraMap ℂ _)) := fun f (h : eval z f = 0) =>
      show eval _ _ = 0 by rw [eval_map, ← eval₂_comp, h, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.le_comap_pow _ k (Ideal.pow_right_mono this k hf)))
  obtain ⟨g, hg⟩ : ∃ g : R →ₐ[ℂ] _, ∀ f, g (θ f) = u f := ⟨_, θ.liftOfSurjective_apply onto u (ker.trans (sup_le ((Ideal.pow_le_pow_right hk).trans pow)
    (Ideal.map_le_iff_le_comap.2 fun f (h : eval₂ ι z f = 0) => (same f).trans (rel _ (by rw [aeval_const, h, map_zero])))))⟩
  have span : Submodule.span (CN 𝒰) (.range g) = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective (CN 𝒰) J a
    rw [a.as_sum, map_sum]
    refine sum_mem fun α _ => ?_
    rw [← mul_one (a.coeff α), ← smul_eq_mul, ← smul_monomial, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ (monomial α 1), by simp [hg, u]⟩)
  filter_upwards [exists_controls g span (fun x => θ (map ι (p x))) (fun l x => toModerate ι (Q l x)) (w ∘ f) fun x => by
    have := rel _ (h x)
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at this
    rwa [hg, same]] with C h L
  exact (h L).mono fun N ⟨I, h, h'⟩ => ⟨I, fun f hf => h _ ((hg f).trans (pow hf)), h'⟩

end PCurvatureTheory.Monodromy.Scales
