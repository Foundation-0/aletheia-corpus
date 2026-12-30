import PCurvature.Monodromy.Scales.Transcendence
import PCurvature.Monodromy.Scales.Closure
import PCurvature.Monodromy.PointClosure.Main
import PCurvature.Hull.Use.Orthogonal

namespace PCurvatureTheory.Monodromy
open MvPolynomial Module Hull Real Scales
open Filter hiding map
variable {F ξ : Type} [Field F] [NumberField F] [Fintype ξ] (ι : F →+* ℂ)

theorem exists_scale (z : ξ → ℂ) (hz : ∃ i, Transcendental ℚ (z i)) : ∃ d > 0, ∃ ν B : ℕ,
    ∀ (X : Type) [Fintype X] (p : X → MvPolynomial ξ F) (rel : Finset (MvPolynomial ξ F)), (∀ h ∈ rel, eval₂ ι z h = 0) →
    ∀ (k₀ : ℕ) (R : Type) [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] (θ : MvPolynomial ξ ℂ →ₐ[ℂ] R),
    Function.Surjective θ → RingHom.ker θ ≤ point z ^ k₀ ⊔ closure ι z → ∀ δ > (0 : ℝ),
    ∃ (𝒰 : Ultrafilter ℕ) (Λ : Type) (_ : Fintype Λ) (c : Λ → ℕ → ℂ) (Q : ℕ → Λ → X → F),
      (𝒰 : Filter ℕ) ≤ atTop ∧ Orthogonal 𝒰 ι c ∧ (∀ l x, Hull.Small 𝒰 (Q · l x)) ∧ ∀ L : ℝ, ∀ᶠ N : ℕ in 𝒰,
        (∀ l, exp (-δ * N) ≤ ‖c l N‖ ∧ ‖c l N‖ ≤ exp (δ * N)) ∧
        (∀ x, ‖eval₂ ι z (p x) - ∑ l, c l N * ι (Q N l x)‖ ≤ exp (-L * N)) ∧
        FromFamily (fun x => map ι (p x)) (map ι '' rel) d ν B (exp (δ * N)) (fun l x => ι (Q N l x)) ∧
        ∀ k ≤ k₀, ∃ I : Submodule ℂ R, (∀ f ∈ point z ^ k, θ f ∈ I) ∧ finrank ℂ I + (k + d - 1).choose d ≤ finrank ℂ R ∧
          Controls (fun x => θ (map ι (p x))) I (exp (δ * N)) (exp (-L * N)) (fun l x => ι (Q N l x)) := by
  obtain ⟨i, hz⟩ := hz
  obtain ⟨𝒰, top, hz⟩ := exists_transcendental ι hz
  obtain ⟨d, hd, ⟨ν, ζ, hζ⟩, jets⟩ := exists_dimension (algebraMap ℂ (CN 𝒰) ∘ z) ⟨i, hz⟩
  obtain ⟨B, family⟩ := exists_degree ζ
  refine ⟨d, hd, ν, B, fun X _ p rel hrel k₀ R _ _ _ θ onto ker δ hδ => ?_⟩
  let val := (aeval (R := FN ι 𝒰) (algebraMap ℂ (CN 𝒰) ∘ z)).toLinearMap
  let P := Submodule.span (FN ι 𝒰) (.range fun x => map (const ι 𝒰) (p x))
  have : FiniteDimensional (FN ι 𝒰) P := .span_of_finite _ (Set.finite_range _)
  obtain ⟨Λ, _, b, orth⟩ := exists_orthogonal (P.map val)
  let y x : P.map val := ⟨_, Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)⟩
  choose Q hQ using fun l x => FN.mk_surjective (b.repr (y x) l)
  choose f _ hf using fun l => (b l).2
  have sum (x) : val (map (const ι 𝒰) (p x)) = ∑ l, FN.mk ι (Q l x) • (b l).1 := by
    simpa only [hQ, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr (y x)).symm
  have near (x) : CN.mk (algebraMap ℂ _ (eval₂ ι z (p x))) = CN.mk (∑ l, (b l).1.out * toModerate ι (Q l x)) :=
    (aeval_const (p x)).symm.trans ((sum x).trans (by simp only [map_sum, map_mul, CN.mk_out, mul_comm (b _).1]; rfl))
  replace family := family p rel Q (fun h mem => (hζ _).2 (by rw [aeval_const, hrel h mem, map_zero])) fun a h l => by
    have : ∑ x, a x • y x = 0 := Subtype.ext (by simpa [y, val] using (hζ _).1 h)
    simpa [hQ] using congrArg (b.repr · l) this
  have control k (hk : k ∈ Set.Iic k₀) := exists_subspace hk onto ker p Q f fun x => show val _ = 0 by simp [sum, hf]
  obtain ⟨C, size⟩ := orth.moderate
  obtain ⟨T, ⟨control, le⟩, hT⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually
    (((Set.finite_Iic k₀).eventually_all.2 control).and (eventually_ge_atTop C))).and (eventually_gt_atTop 0)).exists
  refine ⟨𝒰.map (T * ·), Λ, ‹_›, _, fun N l x => (Q l x).1 (N / T), tendsto_atTop_mono (Nat.le_mul_of_pos_left · hT) (tendsto_id'.2 top.1),
    orthogonal_mul ι hT orth, fun l x => (small_mul hT).2 (by simp only [Nat.mul_div_cancel_left _ hT]; exact (Q l x).2), fun L => eventually_map.2 ?_⟩
  filter_upwards [size, eventually_all.2 fun x => CN.mk_eq.1 (near x) (-L * T), family (δ * T) (by positivity),
    (Set.finite_Iic k₀).eventually_all.2 fun k hk => control k hk (L * T)] with N size near family control
  simp only [Nat.mul_div_cancel_left _ hT, Nat.cast_mul, ← mul_assoc]
  refine ⟨fun l => ⟨le_trans (by rw [neg_mul δ]; gcongr) (size l).1, (size l).2.trans (by gcongr)⟩, fun x => by simpa using! near x, family, fun k hk => ?_⟩
  obtain ⟨I, mem, rank, h⟩ := control k hk
  exact ⟨I, mem, rank ▸ Nat.add_le_add_left (jets k) _, by rwa [neg_mul L]⟩

end PCurvatureTheory.Monodromy
