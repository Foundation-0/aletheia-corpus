/- Reading edition
Combines bounds for integer polynomial operations and evaluation to derive an algebraic
size bound for roots of polynomials with bounded degree and coefficient size.
-/

module
public import P.Consequences.S.SpecializationOfBoundedAlgebraicTuples

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace AlgebraicRootSizeReduction

variable {σ τ : Type}

theorem bounded_X_sub_X (a b : σ) : Bounded2 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := polynomial_bound_properties2 σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, hAddBounded, -⟩ := polynomial_bound_properties2 σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact hAddBounded (BoundedSpecialisation.bounded_X a) (hneg (BoundedSpecialisation.bounded_X b))

theorem bounded_rename7 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g P P
  exact h hP f

theorem bounded_mul46 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g' P Q
  exact h hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g P P
  exact h hP k

theorem bounded_sum5 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact (h s f hf).1

theorem aeval_int_X {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem aeval_int_C {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end AlgebraicRootSizeReduction

theorem algebraic_root_size_bound : AlgebraicRootSizeReduction := by
  intro G G' hTorusMulJ hT E g R x _ hR hHomogenize hCoeffBound hx
  classical
  have hL : Lift G G' := IteratedLift.lift (i := 0) hTorusMulJ
  have hGProp : Size2.SpecialisationVanishingBound G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : IndependentParameterField := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let polyVars : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ polyVars := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, polyVars, y', RatFunc.algebraMap_X]
    · simp [w, polyVars, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, polyVars, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ polyVars := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', polyVars]
  have hAevalEq : aeval polyVars h = R := by
    simp only [h, polyVars, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval polyVars f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [AlgebraicRootSizeReduction.aeval_int_C (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, AlgebraicRootSizeReduction.aeval_int_X (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have hAevalNeZero : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, hAevalEq]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [AlgebraicRootSizeReduction.aeval_int_C (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, AlgebraicRootSizeReduction.aeval_int_X (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, AlgOfSize2 (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, BoundedSpecialisation.bounded_mono91 (by omega) (AlgebraicRootSizeReduction.bounded_X_sub_X _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, hHNe5, hHBound9, hHProp⟩ := hCoeffBound (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => hHNe5 (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), BoundedSpecialisation.bounded_mono91 (by omega) (AlgebraicRootSizeReduction.bounded_rename7 hHBound9 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [hHProp, map_zero])
  have hh : Bounded2 (2 * g + 2) h := by
    have := AlgebraicRootSizeReduction.bounded_sum5 (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => BoundedSpecialisation.bounded_mono91 (by have := i.2; omega)
        (AlgebraicRootSizeReduction.bounded_mul46 (BoundedSpecialisation.bounded_X _) (AlgebraicRootSizeReduction.bounded_pow (BoundedSpecialisation.bounded_X _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact BoundedSpecialisation.bounded_mono91 (by omega) this
  obtain ⟨H, hHNe5, hHBound9, hHs⟩ := hGProp E' (2 * g + 2) _ w Sum.inl h rfl hsize hh hAevalNeZero
  have hspec : Specialises2 w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval polyVars f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', BoundedSpecialisation.aeval_comp_ringHom_int, hf', map_zero]
  have hAevalZero : aeval w' h = 0 := by
    rw [hw', BoundedSpecialisation.aeval_comp_ringHom_int, hAevalEq]
    simpa using hx
  refine ⟨H, hHNe5, BoundedSpecialisation.bounded_mono91 ?_ hHBound9, hHs E.K w' hspec hAevalZero⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hTorusMulJ.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from hTorusMulJ.1.1 h1) (by norm_num)

end ArithmeticResults.LogCotangent2
