module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Chevalley
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)

namespace EliminationStepOf

def lastAsPoly {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem aeval_sumElim_eq_eval {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((lastAsPoly p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem eq_zero_of_eval_ratFuncX {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end EliminationStepOf

open EliminationStepOf in
theorem eliminationStepOf : EliminationStepOf := by
  intro hRank γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have hcardι : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, Bounded g (rename moveFirst (Y i)) := fun i => BoundedLaws.bounded_rename (hY i) _
  obtain ⟨μ, R, hμ, hμc, hR, hsol⟩ := hRank (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename moveFirst (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) hcardι hbounded
  have hμne : (lastAsPoly μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply hμc
    rw [aeval_sumElim_eq_eval, h0]
    simp
  have hRzero : ∀ r ∈ R, (lastAsPoly r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aeval_sumElim_eq_eval] at hr0
    exact eq_zero_of_eval_ratFuncX _ hr0
  have hpoly : BoundedPoly (AbcNumberFields.Chevalley.eliminantSize M g - 1) (lastAsPoly μ) :=
    BoundedLaws.boundedPoly_optionEquivLeft (BoundedLaws.bounded_rename hμ _)
  by_cases hS : AbcNumberFields.Chevalley.Soluble (fun i => rename moveFirst (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (AbcNumberFields.Chevalley.eliminantSize M g + 1),
        ((lastAsPoly μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine hμne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (AbcNumberFields.Chevalley.eliminantSize M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := lastAsPoly μ)).trans hpoly.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have hfun : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [hfun]
    refine (hsol (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aeval_sumElim_eq_eval, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aeval_sumElim_eq_eval, hRzero r hr]
      simp
  · right
    refine ⟨lastAsPoly μ, hpoly.1.trans (Nat.sub_le _ _),
      fun k => BoundedLaws.bounded_mono (Nat.sub_le _ _) (hpoly.2 k), hμne, ?_⟩
    intro y hy
    by_contra hne
    apply hS
    refine (hsol (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aeval_sumElim_eq_eval, Polynomial.eval_map_algebraMap]
      exact hne
    · intro r hr
      rw [aeval_sumElim_eq_eval, hRzero r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          moveFirst) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end AbcNumberFields.Extra.Towers.Normal.Chevalley
