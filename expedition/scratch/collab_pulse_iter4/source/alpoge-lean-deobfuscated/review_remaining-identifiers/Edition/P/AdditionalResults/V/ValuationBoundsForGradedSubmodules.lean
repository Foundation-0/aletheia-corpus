/- Reading edition
Bounds valuations of elements of spans, products and powers of finitely generated
submodules by maxima of generator valuations, then combines these estimates with Jacobian
bounds to control scaled valuations.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
import P.AdditionalResults.T.TraceBoundsAndIteratedOperators
set_option autoImplicit false

namespace DerivationHeights.ModPReduction.GradedModuleValuations
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter BoundContext Submodule BoundContext.InfiniteDepthScaling
noncomputable section
section
variable {k R L τ : Type} [Field k] [Field R] [Field L] [Algebra k L] {O : ValuationSubring L} {U U' : Submodule k L}
  {γ γ' : O.ValueGroup}
variable (O) in
def Control (U : Submodule k L) (γ : O.ValueGroup) : Prop := ∀ g ∈ U, O.valuation g ≤ γ
theorem span4 (h : Over k O) {s : Set L} (b : ∀ g ∈ s, O.valuation g ≤ γ) : Control O (span k s) γ := fun g m => by
  induction m using span_induction with
  | mem x hx => exact b x hx
  | zero => simp
  | add x y _ _ a c => exact O.valuation.map_add_le a c
  | smul c x _ a =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h c))).trans a
theorem span_range [Fintype τ] (h : Over k O) (X : τ → L) : Control O (span k (Set.range X)) (maxValuation2 O X) :=
  span4 h (Set.forall_mem_range.2 (valuation_le_sup_valuation O X))
theorem Control.mul (a : Control O U γ) (b : Control O U' γ') : Control O (U * U') (γ * γ') := fun _ m =>
  Submodule.mul_induction_on (C := fun g => O.valuation g ≤ γ * γ') m
    (fun x hx y hy => (map_mul _ _ _).trans_le (mul_le_mul' (a x hx) (b y hy))) fun _ _ => O.valuation.map_add_le
theorem prod18 (h : Over k O) (s : Finset τ) {U : τ → Submodule k L} {γ : τ → O.ValueGroup} (a : ∀ i, Control O (U i) (γ i)) :
    Control O (∏ i ∈ s, U i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span]
    exact span4 h (by simp)
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (a i).mul ih
theorem Control.pow (h : Over k O) (a : Control O U γ) (j : ℕ) : Control O (U ^ j) (γ ^ j) := by
  simpa only [Finset.prod_const, Finset.card_range] using prod18 h (Finset.range j) fun _ => a
theorem fg_finset_prod (s : Finset τ) {U : τ → Submodule k L} (a : ∀ i, (U i).FG) : (∏ i ∈ s, U i).FG :=
  Finset.prod_induction _ Submodule.FG (fun _ _ => FG.mul) (by rw [one_eq_span]; exact fg_span_singleton 1) fun i _ => a i
theorem push [Fintype τ] (f : R →+* L) {g : R} {X : τ → R} (h : (O.comap f).valuation g ≤ maxValuation2 (O.comap f) X) :
    O.valuation (f g) ≤ maxValuation2 O (f ∘ X) := by
  obtain ⟨o, e⟩ := exists_option_eq_sup_valuation (O.comap f) X
  rw [e, ValuationSubring.valuation_le_iff] at h
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)).trans ?_
  cases o with
  | none => simp
  | some i => exact valuation_le_sup_valuation O (f ∘ X) i
end

variable {ν : IsPlaneNorm} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  {S : FrameSetup2 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L) {O : ValuationSubring L}
section
variable {k : Type} [Field k] [Algebra k L]
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem G_fg (X : Fin l → R) (j j' : ℕ) : (S.G ι k X j j').FG :=
  ((fg_span ((Set.finite_range _).insert _)).pow _).mul (fg_finset_prod _ fun _ => (fg_span (Set.finite_range _)).pow _)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem G_bound (h : Over k O) (X : Fin l → R) (j j' : ℕ) {β : O.ValueGroup} (h1 : 1 ≤ β)
    (ht : ∀ i, O.valuation (algebraMap Ω L (S.t i)) ≤ β) : Control O (S.G ι k X j j') (β ^ j * ∏ i, maxValuation2 O (ι i ∘ X) ^ j') :=
  ((span4 h (Set.forall_mem_insert.2 ⟨(map_one _).trans_le h1, Set.forall_mem_range.2 ht⟩)).pow h j).mul
    (prod18 h _ fun _ => (span_range h _).pow h j')
end
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem E_fg : ∀ n a, (S.E n a).FG
  | 0, _ => (fg_span (Set.finite_range _)).pow _
  | n + 1, _ => ((fg_span (Set.finite_range _)).pow _).sup ((E_fg n _).map _)

variable [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R] [Algebra 𝕜 L] [IsScalarTower 𝕜 Ω L] {u : Fin ν.q ⊕ Fin m × Fin ν.κ → L}
  {D : Fin ν.q ⊕ Fin m × Fin ν.κ → Derivation 𝕜 L L} {i : Fin ν.q ⊕ Fin m × Fin ν.κ}
theorem over_comap2 (h : S.withinBounds 𝕜) (o : Over 𝕜 O) (j : Fin m) : Over 𝕜 (O.comap (ι j : R →+* L)) := fun c =>
  have := h.slotDegree
  ValuationSubring.mem_comap.2 ((congrArg (· ∈ O) (((ι j).restrictScalars 𝕜).commutes c)).mpr (o c))
theorem valuation_le_maxValuation_of_mem2 (h : S.withinBounds 𝕜) (o : Over 𝕜 O) (j : Fin m) {g : R} (mem : g ∈ insert 1 (Set.range (algebraMap Y R ∘ S.y))) :
    O.valuation (ι j g) ≤ maxValuation2 O (ι j ∘ S.x) :=
  push (ι j : R →+* L) (span_range (over_comap2 ι h o j) S.x g (h.lin mem))
theorem one_le_maxValuation (h : S.withinBounds 𝕜) (o : Over 𝕜 O) (j : Fin m) : 1 ≤ maxValuation2 O (ι j ∘ S.x) := by
  simpa using valuation_le_maxValuation_of_mem2 ι h o j (.inl rfl)
theorem valuation_mul_le_of_frame (logDerivativeBound_holds : LogDerivativeBound2 𝕜) (h : S.withinBounds 𝕜) (fr : Frame2 (k := 𝕜) u D) (coordWeight : IsUniformizingCoord 𝕜 O u i) (ht : ∀ j, algebraMap Ω L (S.t j) ∈ O) :
    O.valuation (base_scale_input D (S.Z ι) * u i) < (∏ j, maxValuation2 O (ι j ∘ S.x)) ^ (ν.κ + 1) := by
  have hy : ∀ j k, O.valuation (S.Z ι (.inr (j, k))) ≤ maxValuation2 O (ι j ∘ S.x) := fun j k => valuation_le_maxValuation_of_mem2 ι h coordWeight.1 j (.inr ⟨k, rfl⟩)
  obtain ⟨a, b⟩ := logDerivativeBound_holds L _ O u (S.Z ι) i D fr coordWeight
  rcases (Finset.one_le_prod' fun j (_ : j ∈ Finset.univ) => one_le_maxValuation ι h coordWeight.1 j).eq_or_lt with e | e
  · rw [← e, one_pow]
    refine b ?_
    rintro (j | ⟨j, k⟩)
    exacts [ht j, (O.valuation_le_one_iff _).1 ((hy j k).trans
      ((Finset.single_le_prod' (fun j _ => one_le_maxValuation ι h coordWeight.1 j) (Finset.mem_univ j)).trans e.ge))]
  · refine (a.trans ?_).trans_lt (pow_lt_pow_right₀ e (lt_add_one _))
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, ← Finset.prod_pow]
    refine (mul_le_of_le_one_left' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (ht j))).trans
      (Finset.prod_le_prod' fun j _ => ?_)
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.prod_le_pow_card Finset.univ _ _ fun k _ => hy j k
theorem valuation_bound_of_frame2 (logDerivativeBound_holds : LogDerivativeBound2 𝕜) (h : S.withinBounds 𝕜) (fr : Frame2 (k := 𝕜) u D) (coordWeight : IsUniformizingCoord 𝕜 O u i) {X : Fin l → R} {s l' a : ℕ} {b : Fin l' → Ω} (hs : 0 < s)
    (hb : Set.range S.t ⊆ Set.range b)
    (right_base_of_compatible_forms : ∀ O : ValuationSubring R, Over 𝕜 O → (∀ j, algebraMap Ω R (b j) ∈ O) → maxValuation2 O S.x ^ s ≤ maxValuation2 O X) {w : L}
    (e : O.valuation w = max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, maxValuation2 O (ι j ∘ X) ^ a)
    {I : Finset ℕ} (hI : ∀ r ∈ I, ν.κ + 1 ≤ a * r) :
    w ≠ 0 ∧ ((∀ g ∈ S.G ι 𝕜 X (ν.q * s) a, O.valuation g < O.valuation w) ∨
      ((∀ g ∈ S.G ι 𝕜 X (ν.q * s) a, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1)),
        O.valuation (η * base_scale_input D (S.Z ι) * u i) ^ s < O.valuation w ^ r)) := by
  obtain ⟨k, hk⟩ : ∃ k, X k ≠ 0 := by
    by_contra! z
    have a1 : 1 ≤ maxValuation2 ⊤ S.x := (map_one _).ge.trans (span_range (k := 𝕜) (O := ⊤) (fun _ => trivial) S.x 1 (h.lin (.inl rfl)))
    have a2 : maxValuation2 ⊤ X ≤ 0 := Finset.sup_le fun k _ => by simp [z]
    exact (((one_le_pow_of_one_le' a1 s).trans (right_base_of_compatible_forms ⊤ (fun _ => trivial) fun _ => trivial)).trans a2).not_gt zero_lt_one
  have p0 : 0 < ∏ j, maxValuation2 O (ι j ∘ X) ^ a := zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _
    (((O.valuation.pos_iff.2 ((map_ne_zero (ι j)).2 hk)).trans_le (valuation_le_sup_valuation O (ι j ∘ X) k)).ne'))
  have ht : ∀ j, O.valuation (algebraMap Ω L (S.t j)) ≤ max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) := fun j => by
    obtain ⟨j', e⟩ := hb ⟨j, rfl⟩
    exact e ▸ (valuation_le_sup_valuation O (algebraMap Ω L ∘ b) j').trans (le_max_right _ _)
  have hG := G_bound (S := S) ι coordWeight.1 X (ν.q * s) a (le_max_left _ _) ht
  refine ⟨O.valuation.pos_iff.1 (e ▸ mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) p0), ?_⟩
  rcases (le_max_left 1 (maxValuation2 O (algebraMap Ω L ∘ b))).eq_or_lt with β | β
  · have hbO : ∀ j, algebraMap Ω L (b j) ∈ O := fun j => (O.valuation_le_one_iff _).1
      ((valuation_le_sup_valuation O (algebraMap Ω L ∘ b) j).trans ((le_max_right _ _).trans β.ge))
    rw [← β] at e ht hG
    rw [one_pow, one_mul] at e hG
    refine .inr ⟨e ▸ hG, fun r hr η hη => ?_⟩
    have a1 := G_bound (S := S) ι coordWeight.1 S.x _ _ le_rfl ht η hη
    have a2 := valuation_mul_le_of_frame ι logDerivativeBound_holds h fr coordWeight fun j => (O.valuation_le_one_iff _).1 (ht j)
    have a3 : ∀ j, maxValuation2 O (ι j ∘ S.x) ^ s ≤ maxValuation2 O (ι j ∘ X) := fun j => map_sup_valuation_le O _ (· ^ s) (zero_pow hs.ne') fun k => by
      have := push (O := O) (ι j : R →+* L) (g := S.x k ^ s) (((map_pow _ _ _).trans_le (pow_le_pow_left' (valuation_le_sup_valuation _ S.x k) s)).trans
        (right_base_of_compatible_forms _ (over_comap2 ι h coordWeight.1 j) fun j' => ValuationSubring.mem_comap.2 (((ι j).commutes (b j')).symm ▸ hbO j')))
      rwa [map_pow, map_pow] at this
    have hProdMaxValPos : 0 < ∏ j, maxValuation2 O (ι j ∘ S.x) := zero_lt_one.trans_le (Finset.one_le_prod' fun j _ => one_le_maxValuation ι h coordWeight.1 j)
    rw [one_pow, one_mul, Finset.prod_pow] at a1
    have hValLtProdPow : O.valuation (η * base_scale_input D (S.Z ι) * u i) < (∏ j, maxValuation2 O (ι j ∘ S.x)) ^ (a * r) := by
      rw [mul_assoc, map_mul, ← Nat.sub_add_cancel (hI r hr), pow_add]
      exact (mul_le_mul_left a1 _).trans_lt (mul_lt_mul_of_pos_left a2 (pow_pos hProdMaxValPos _))
    refine (pow_lt_pow_left₀ hValLtProdPow zero_le' hs.ne').trans_le ?_
    rw [e, Finset.prod_pow, ← pow_mul _ a r, pow_right_comm, ← Finset.prod_pow _ s]
    exact pow_le_pow_left' (Finset.prod_le_prod' fun j _ => a3 j) _
  · exact .inl fun g hg => (hG g hg).trans_lt (e ▸ mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ β (Nat.mul_lt_mul_of_pos_right (lt_add_one _) hs)) p0)

end
end DerivationHeights.ModPReduction.GradedModuleValuations
