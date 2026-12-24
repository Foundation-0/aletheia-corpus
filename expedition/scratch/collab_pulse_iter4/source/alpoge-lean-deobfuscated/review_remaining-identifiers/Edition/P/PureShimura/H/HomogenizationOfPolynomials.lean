/- Reading edition
Proves every polynomial of bounded total degree has a homogeneous companion whose zero set
matches the dehomogenized vanishing away from a chosen coordinate, and bounds prime ideal
dimensions via independent coordinates.
-/

import P.PureShimura.O.OptimalMaximalSubvarietyStatements
import P.PureShimura.I.ImageCardinalityAndEtaleLifting
import P.PureShimura.S.SpecialisationAndTranscendenceDimension
import P.PureShimura.A.AlgebraicRelationsFromDegreeBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.stepFiber
open MvPolynomial Set Siegel4.FiniteIndexZilberPink Siegel2.CountableSubfieldClosure
open Siegel2.F (transcendenceRank2 indepModIdeal definingIdealOver AdjointPairs coordForm formsOver hSegment)
variable {κ : Type} {w c : ℕ}
theorem dim_le_of_maximal_independent [Fintype κ] (k1_2 : AdjointPairs) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : indepModIdeal P j)
    (h : ∀ k, ¬ indepModIdeal P (Fin.cons k j : Fin (w + 1) → κ)) : transcendenceRank2 P ≤ w := by
  obtain ⟨f, g⟩ := ((k1_2 _ P p).1 _).1 le_rfl
  have hMkSurj := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [independent_iff_algebraicIndependent] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at hMkSurj i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := hMkSurj x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem exists_homogenization6 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (eval_div_eq_zero_iff q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem indexWeight : CountingToRelationsStep := fun v A κ _ X θ 𝒯 hTSet sp hSubSpec ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (coordForm θ) (v.tensor2 A κ X θ 𝒯 M).1
  have hCut : Siegel2.F.Closed2 X (coordForm θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.hLower8 A κ X θ).1 V hCut).1
  obtain ⟨K, hKCountable, hKAlgClosed, hZetaMemK, hClosureLeK⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countable_closure_finset (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countable_algebraicClosure _, isAlgClosed_algebraicClosure _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ formsOver θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => hClosureLeK (b m), d⟩
  obtain ⟨-, a3, hDimBound⟩ := v.hStep16 A κ X θ 𝒯 hTSet sp hSubSpec ζ M S
  have hTopSub := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K hKAlgClosed
  have hMemOwnFiber : ∀ p ∈ X, p ∈ Siegel2.F.pointClosureOver X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 hKCountable)
  have hWSubX : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have hMem := hWSubX m
  have lw : Siegel2.F.pointClosureOver X θ K p = W := by_contra fun n => by
    have lt : W ⊂ Siegel2.F.pointClosureOver X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (hTopSub p hMem).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (hTopSub p hMem).1 lt
    rw [(a3 K hKAlgClosed p hMem).2 W m l, (a3 K hKAlgClosed p hMem).2 _ (hMemOwnFiber p hMem) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p hMem)
  obtain ⟨r1, r2⟩ := (hTopSub p hMem).2 c₀ c0
  rw [lw] at r1 r2
  have hIndep : ∀ q ∈ X, Siegel2.F.pointClosureOver X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (Siegel2.F.dim X (coordForm θ) W) → κ, AlgebraicIndependent K (Siegel2.F.embed2 θ c₀ q ∘ j) →
      ¬ Siegel2.F.IsOptimalAt X θ sp {τ ∈ V | ∀ i, θ τ (j i) = Siegel2.F.embed2 θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.hFlag2 A κ X θ 𝒯 hTSet sp hSubSpec ζ M S K hKCountable hKAlgClosed V ⟨T, hT, e⟩ q u w c₀ j c1
  have hWSpec := fun W (u : Siegel2.F.Subvariety2 X (coordForm θ) W) (m : p ∈ W) => And.intro (((v.k2 A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.tensor2 A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := hWSpec W w.1 m
  obtain ⟨j, hj⟩ := ((v.k1_2 _ _ p1).1 _).1 p2.le
  have hLt := p2.trans_le (v.k1_2 _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize Siegel2.F.dim X (coordForm θ) W = d at j hj hLt N hIndep r2
  have R := exists_poly_degreeOf_le (w := d) (c := c) K (Siegel2.F.embed2 θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := countable_adjoin_properties K (Siegel2.F.embed2 θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (Siegel2.F.embed2 θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, Siegel2.F.embed2 θ c₀ p k ∈ algebraicClosure E ℂ := fun k => mem_algClosure_of_not_indep _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, hLSpec, hLAux⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p hMem) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, hLSpec.trans ?_, hLAux c₀⟩
    choose q hSpec54 _ using fun i => S.is_galois_of_algebraic_alg_closed (σ i) (s1 i ζ (e1 hZetaMemK)) p hMem
    have hInj : ∀ i i', Siegel2.NonzeroScalarProportional (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (orthogonal_of_chain (hSpec54 i).2.2 u (hSpec54 i').2.2)
    have := h _ (GradedForms.eval2 M.ne cut c₀ j fun i => Siegel2.F.embed2 θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => hInj i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := ratios_of_conjugate_orthogonal (hSpec54 i').2.2 c0
      have hProjEq : ∀ k, Siegel2.F.embed2 θ c₀ (q i') (j k) = Siegel2.F.embed2 θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((hDimBound _ (s1 i' ζ (e1 hZetaMemK))).2 p _ (hSpec54 i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := hIndep _ (hSpec54 i').2.1 lq c1 j (by rwa [show Siegel2.F.embed2 θ c₀ (q i') ∘ j = Siegel2.F.embed2 θ c₀ p ∘ j from funext hProjEq])
      simp only [hProjEq] at this
      exact ⟨⟨w.2.1 (lq.le (hMemOwnFiber _ (hSpec54 i').2.1)), fun k => ((congrArg (· * _) (hProjEq k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [hInj i i' z]
  rw [← r1] at R
  choose F hAtZero3 f1 f2 using exists_poly_totalDegree_le v.k1_2 p1 hj R
  choose Q cartanForm_map_one complement_mul_add using fun k => exists_homogenization6 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ hLt))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 cartanForm_map_one, rfl⟩, ⟨w.1, fun x u => ⟨hWSubX u, forall_mem_range.2 fun k => (complement_mul_add k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨hStep16, hLt2⟩ := hWSpec W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (hLt2.trans_le (dim_le_of_maximal_independent v.k1_2 hStep16 (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => hAtZero3 k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (complement_mul_add k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end PureShimura2.FiniteCoords.stepFiber
