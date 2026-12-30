import PCurvature.Hull.Unit.Code.Limit
import PCurvature.Hull.Unit.Code.Marks
import PCurvature.Hull.Unit.Line.Main
import PCurvature.Hull.Unit.World.Main
import GaussianModel.AllRanks.AmbientModel.Existence

noncomputable section

namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Filter

variable [AnyUnit]

theorem exists_theta {L L' : Lin} [World L] [World L'] (W : AllFields AnyUnit.scale L) {C 𝒰} (charges : Theta.Marks.HasCharges L C)
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') : ∃ Θ : Integers.Theta L', Θ.primes = (AllFields.lim Λ fun _ => W).splitting.toPrimeDivisors := by
  obtain ⟨𝓜, _, div, _, B⟩ := exists_responses W
  have := marksSeparate 𝓜 B charges
  obtain ⟨u, u0, ne⟩ := Theta.exists_class ℚ
  let W' := AllFields.lim Λ fun _ => W
  obtain ⟨N, _, h, ne⟩ := exists_isTheta B u0 ne Λ ⟨W'.rat.div, W'.rat.div_nonneg, fun _ => (W'.rat.divisorDegree_div _).trans W'.unit_rat, W'.rat.div_inf⟩
    fun n p => by simp [W', div, AllFields.rat]
  obtain ⟨Z, q, A, lie, lip, -, same, -⟩ := h.exists_code Theta.ratPrimes ⟨_, _, ne⟩
  have := Theta.finite_ker q lie
  obtain ⟨X, u, h, ne⟩ := Integers.exists_invariant A lip
  refine ⟨⟨W'.splitting.toPrimeDivisors, X, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
    h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩, rfl⟩
  rw [show W'.splitting.div p = A.div p from (same p).symm]
  have e := Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

theorem exists_arith : ∃ (L : Lin) (_ : World L) (A : Grand.Arith L), A.τ = AnyUnit.scale := by
  obtain ⟨L, _, W, swaps, readings, sep, bits, C, kurt⟩ := AnyUnit.exists_world
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨Θ, primes⟩ := exists_theta W (Fields.NumberFieldEmbedding.hasCharges bits kurt) Λ
  obtain ⟨L₁, _, φ, -, large⟩ := Integers.largeExtensions.exists_large L₀ Θ.primes (Λ.hasSwaps_neutral fun _ => swaps)
  exact ⟨L₁, _, {
    τ := AnyUnit.scale, W := (AllFields.lim Λ fun _ => W).map φ, Θ := Θ.map φ.weak
    primes_eq := by rw [Grand.primeDivisorsOfAllFields, AllFields.splitting_map, Fields.Splitting.map_primes, ← primes]; rfl
    readings := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings)
    separating := (sep.stretch Λ).imp fun _ h => ⟨h.1, fun J ε p => (h.2 J ε p).mono fun _ h k g =>
      let ⟨X, x, h⟩ := h k g
      ⟨φ X, φ.neutral_iff.2 x, by simpa only [HardSubspace₂.moved, ← φ.map_right, ← φ.map_map, φ.excess_hom_eq] using h⟩⟩
    dvd n := AnyUnit.le_atTop (AnyUnit.dvd n.2) }, rfl⟩

end PCurvatureTheory.Hull.Thin
