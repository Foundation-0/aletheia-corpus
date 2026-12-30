import GaussianModel.FormsAsCovers.Correspondence.Irreducible
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.Main
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.CubicInduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.AutomorphicInduction

namespace FormsAsCovers.Close
open Filter LanglandsGroupTheory AutomorphicGLn.Statement AutomorphicGLn.Converse.Rational SteinbergRankThree.Full.Cases
open GaussianFoundations (Lin World)
open Maass.Legs (primesAbove eventually_primesAbove)
variable {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {k : Type} [Field k] [NumberField k] {Q : RationalCuspForms} {F : AllForms}

theorem placesOver_eq (p : Nat.Primes) : AutomorphicGLn.Input.placesOver k p = primesAbove k p := Finset.ext fun v => AutomorphicGLn.Input.mem_placesOver.trans
  ⟨fun e => Maass.Legs.mem_primesAbove_of_pow (e ▸ AutomorphicGLn.Converse.placeNorm_eq_pow v),
    fun m => (congrArg Nat.minFac (pnorm_eq_pow m)).trans (p.2.pow_minFac (primeDegree_pos v).ne')⟩

theorem primeDegree_eq (v : Place k) : primeDegree v = Weights.Field.resDegree v :=
  (congrArg ArithmeticFunction.cardFactors (AutomorphicGLn.Converse.placeNorm_eq_pow v)).trans (ArithmeticFunction.cardFactors_apply_prime_pow (AutomorphicGLn.Converse.prime_below v))

theorem exists_split [IsCyclotomicExtension {4} ℚ k] {p : ℕ} (prime : p.Prime) (h : p % 4 = 1) : ∃ v : Place k, ResidueFieldSize v = p := by
  have := Fact.mk prime
  obtain ⟨P, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers k) (Ideal.span {(p : ℤ)})
  have e : Ideal.absNorm P = p := by
    rw [← Ideal.pow_inertiaDeg p P, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p k P (m := 4) fun d => by
      have := Nat.le_of_dvd four_pos d; have := prime.two_le; omega, ← ZMod.natCast_mod, h]
    simp
  exact ⟨⟨P, inferInstance, by rintro rfl; simp [prime.ne_zero.symm] at e⟩, e⟩

variable (h : Equipped L) (K : AllSatisfyClassicalTheorems Q F) (π : Q.Form)
include h K

theorem isSimple_rational : IsSimple Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p) := fun β γ p q e => by
  obtain ⟨l, a⟩ := exists_rational_forms h K p
  obtain ⟨m, b⟩ := exists_rational_forms h K q
  have := congrArg Multiset.card <| params_injective K.1 (l := {π}) (l' := l + m) <| large_iff.1 <| large_place.2 <| by
    filter_upwards [e, a, b] with v e a b
    rw [params_add]; simpa [RationalCuspForms.params, a, b] using! e.2.2
  obtain ⟨v, ⟨x, y, -⟩, a, b⟩ := (e.and (a.and b)).exists
  have := l.card_pos.2 (by rintro rfl; exact x a)
  have := m.card_pos.2 (by rintro rfl; exact y b)
  simp only [Multiset.card_add, Multiset.card_singleton] at *; omega

theorem represents_of_baseChange [IsImaginaryQuadratic k] {α : Place k → Multiset ℂ} (r : Represents Θ α) {β : Place ℚ → Multiset ℂ}
    (same : ∀ᶠ p in cofinite, Q.α π (ResidueFieldSize p) = β p) (e : ∀ᶠ v in cofinite, ∀ (p : Place ℚ) (j : ℕ), ResidueFieldSize v = ResidueFieldSize p ^ j → α v = (β p).map (· ^ j)) :
    Represents Θ β := by
  obtain ⟨π', twist⟩ := (K.2 k).2.twist π
  refine (represents_of_mem h K (l := {π, π'}) (r.induce ?_) (by simp)).congr same
  filter_upwards [eventually_primesAbove.2 e, eventually_primesAbove.2 same, eventually_map.1 (large_iff.2 (eventually_zero_notMem K.1 {π, π'})),
    eventually_map.1 (large_le (eventually_unramified k))] with p e same zero good w m
  have norm : ResidueFieldSize w = p := LanglandsGroupTheory.Forms.pnorm_of_mem m
  rw [norm]
  refine ⟨zero, fun x => .trans ?_ ((prod_eulerPoly p.2 good (Q.α π p) x).symm.trans (Finset.prod_congr (placesOver_eq p) fun v n => ?_))⟩
  · simp [RationalCuspForms.params, eulerPoly, twist p p.2 (.inr (quadChar_ne_zero p.2 good))]
  · rw [e v n w (primeDegree v) (norm ▸ pnorm_eq_pow n), ← same w m, norm, primeDegree_eq]; rfl

end FormsAsCovers.Close
