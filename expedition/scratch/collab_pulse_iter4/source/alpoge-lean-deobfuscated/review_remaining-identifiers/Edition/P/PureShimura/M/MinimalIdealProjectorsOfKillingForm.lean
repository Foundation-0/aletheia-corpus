/- Reading edition
Studies Killing-form self-adjoint idempotents onto minimal ideals of semisimple complex
subalgebras, proving orthogonality, scalar commutant action and Galois stability, and
shows commutant spans of rational subspaces stay semisimple.
-/

import P.PureShimura.A.ArithmeticPointBoundInputs
import P.PureShimura.A.AdjointCentralizerAlgebraFacts
import P.PureShimura.G.GaloisActionOnRationalTori
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Complex PureShimura2.L PureShimura2.LT PureShimura2.E.Estimates31
open SubdataAndModularForms (hMem8)
variable {n : ℕ} (L : LieLattice2 n) (S : Submodule ℂ (Vec2 n ℂ))

abbrev monoElt (a b : Vec2 n ℂ) : Vec2 n ℂ := ad L ℂ a *ᵥ b
abbrev bounded_generated_field_properties (a b : Vec2 n ℂ) : ℂ := a ⬝ᵥ killingMatrix2 L ℂ *ᵥ b
structure hasBoundedSpanningSet : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, monoElt L a b ∈ S
  remaining_condition : ∀ x, (∀ a ∈ S, monoElt L a x = 0) → ∀ a ∈ S, bounded_generated_field_properties L x a = 0
  inv : ∃ c : Vec2 n ℂ → Vec2 n ℂ, (∀ a b, c (monoElt L a (c b)) = monoElt L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, bounded_generated_field_properties L a (c a) = 0 → a = 0
structure RestIndex (e : SquareMatrix n ℂ) : Prop where
  id : e * e = e
  haStep : ∀ a b, bounded_generated_field_properties L (e *ᵥ a) b = bounded_generated_field_properties L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  defectIdeal : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ monoElt L a b = monoElt L a b
  min : ∀ W : Submodule ℂ (Vec2 n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → monoElt L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : SquareMatrix n ℂ} {a b x : Vec2 n ℂ}
theorem killing_bracket_invariant (a b x : Vec2 n ℂ) : bounded_generated_field_properties L (monoElt L a b) x = bounded_generated_field_properties L a (monoElt L b x) := by
  rw [bounded_generated_field_properties, monoElt, ad_mul_vec_antisymm, neg_dotProduct, killing_ad_mulVec_left, neg_neg]
theorem transpose_killing_comm_iff : eᵀ * killingMatrix2 L ℂ = killingMatrix2 L ℂ * e' ↔ ∀ a b, bounded_generated_field_properties L (e *ᵥ a) b = bounded_generated_field_properties L a (e' *ᵥ b) := by
  simp only [bounded_generated_field_properties, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], matrix_ext_of_dot_mul_vec⟩
theorem minimal_range_iff_minimalProjector (i : e * e = e) (s : ∀ a b, bounded_generated_field_properties L (e *ᵥ a) b = bounded_generated_field_properties L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, monoElt L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ RestIndex L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.defectIdeal a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace hasBoundedSpanningSet
variable (s : hasBoundedSpanningSet L S)
include s
theorem auxNode (h : ∀ b, bounded_generated_field_properties L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem newNodes (u : a ∈ S) (h : ∀ b ∈ S, bounded_generated_field_properties L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, bounded_generated_field_properties L a x = bounded_generated_field_properties L b x) : a = b := sub_eq_zero.1 (s.auxNode fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem ideal_killing_nondegenerate {I : Submodule ℂ (Vec2 n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, monoElt L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, bounded_generated_field_properties L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, hInv⟩ := s.inv
  refine fun w u k => s.newNodes (l u) (s.remaining_condition w fun a v => hInv _ ?_)
  have := i a v w u
  rw [killing_bracket_invariant, hInv (monoElt L w (c (monoElt L a w))) (by rw [c1, killing_bracket_invariant]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), bounded_generated_field_properties,
    mulVec_zero, dotProduct_zero]
end hasBoundedSpanningSet
namespace RestIndex
variable (h : RestIndex L S e)
include h
theorem hIdem4 (a : Vec2 n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.hIdem4 v, zero_mulVec v ▸ z⟩
theorem exists_scalar_mul (T : SquareMatrix n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ monoElt L a b = monoElt L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => scaled_C_zero_add_beta_le_C_zero_aux (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : hasBoundedSpanningSet L S)
include s
theorem auxNode (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → bounded_generated_field_properties L a b = 0) : a = 0 := s.auxNode fun b => by rw [← u, h.haStep, k _ (h.hIdem4 b)]
theorem act2 (N : ∀ b ∈ S, monoElt L a b ∈ S) (u : e *ᵥ b = b) : monoElt L a b = monoElt L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.newNodes (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((killing_bracket_invariant _ _ _).trans (Eq.symm ((killing_bracket_invariant _ _ _).trans (by
      rw [h.haStep, monoElt, ad_mul_vec_antisymm b, mulVec_neg, h.defectIdeal x v b u]))))))
theorem left_combined_of_linear_input (N : ∀ b ∈ S, monoElt L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ monoElt L a b = monoElt L a b := by
  rw [h.act2 s N u, h.defectIdeal _ (h.le a) b u]
theorem mul_eq_smul_one_of_reverse (N : ∀ b ∈ S, monoElt L a b ∈ S) (x : Vec2 n ℂ) : e *ᵥ monoElt L a x = monoElt L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.left_combined_of_linear_input s N (h.hIdem4 x), h.haStep, h.haStep, bounded_generated_field_properties, bounded_generated_field_properties, killing_ad_mulVec_left, killing_ad_mulVec_left]
  exact congrArg Neg.neg ((congrArg (bounded_generated_field_properties L x) (h.left_combined_of_linear_input s N (h.hIdem4 b)).symm).trans (h.haStep _ _).symm)
theorem hom (N : ∀ b ∈ S, monoElt L a b ∈ S) (x : Vec2 n ℂ) : e *ᵥ monoElt L a x = monoElt L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.mul_eq_smul_one_of_reverse s N, h.act2 s N (h.hIdem4 x)]
theorem eq_zero_of_bracket_zero_on_range (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → monoElt L b x = 0) : x = 0 :=
  s.newNodes (u ▸ h.le x) (s.remaining_condition x fun a v => (h.act2 s (s.sub a v) u).trans (k _ (h.hIdem4 a)))
theorem lieCenter (c : ω ∈ adCentralizer L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ monoElt L a b = monoElt L a (ω *ᵥ b) := fun a b => by rw [monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, mem_centralizer_iff3.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.newNodes (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.remaining_condition _ fun a v => by
      rw [monoElt, mulVec_sub, sub_eq_zero]
      refine (h.mul_eq_smul_one_of_reverse s (s.sub a v) _).symm.trans ?_
      rw [monoElt, mulVec_mulVec b, ← mem_centralizer_iff3.1 c, ← ad_mulVec_of_mem c, h.defectIdeal _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.exists_scalar_mul ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.haStep, bounded_generated_field_properties, killingForm_centralizer_symm c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, bounded_generated_field_properties,
    smul_dotProduct]
  exact congrArg _ (h.haStep _ _).symm
theorem trace_zero_on_real_span (h' : RestIndex L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, RestIndex L S e → RestIndex L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.defectIdeal a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.eq_zero_of_bracket_zero_on_range s (h.hIdem4 _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.defectIdeal _ (h'.le a) b u
  rw [monoElt, ad_mul_vec_antisymm, neg_eq_zero, ← monoElt, ← h.act2 s (s.sub _ (h'.le a)) u] at z
  have hFixed : e' *ᵥ monoElt L (e' *ᵥ a) b = monoElt L (e' *ᵥ a) b := by
    rw [monoElt, ad_mul_vec_antisymm, mulVec_neg, h'.defectIdeal b (u ▸ h.le b) _ (h'.hIdem4 a)]
  rw [← k h h' _ u1 hFixed z, h'.haStep, h.haStep, k h' h _ hFixed u1 z, h'.haStep]
end RestIndex
theorem proj {M : Submodule ℂ (Vec2 n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, bounded_generated_field_properties L w x = 0) → w = 0) :
    ∃ e : SquareMatrix n ℂ, e * e = e ∧ (∀ a b, bounded_generated_field_properties L (e *ᵥ a) b = bounded_generated_field_properties L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using exists_killing_orthogonal_projection M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, bounded_generated_field_properties L z x = bounded_generated_field_properties L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, bounded_generated_field_properties, bounded_generated_field_properties, f2 a _ (f1 b), killing_symm, f2 b _ (f1 a), killing_symm]
theorem hasBoundedSpanningSet.exists_scaled_trace_projection (s : hasBoundedSpanningSet L S) : ∃ T : Finset (SquareMatrix n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ RestIndex L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux using fun e : {e | RestIndex L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.trace_zero_on_real_span s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (scaled_C_zero_add_beta_le_C_zero_aux i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | RestIndex L S e}
  have mt : ∀ e, e ∈ {e | RestIndex L S e}.toFinset ↔ RestIndex L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | RestIndex L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, monoElt L a b ∈ V)
    (S ⊓ ⨅ e : {e | RestIndex L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.trace_zero_on_real_span s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.hIdem4 a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.mul_eq_smul_one_of_reverse s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.ideal_killing_nondegenerate m.1.2.1 m.1.2.2)
  have f := (minimal_range_iff_minimalProjector e1 e2).1 m
  exact scaled_C_zero_add_beta_le_C_zero_aux ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem map_mulVec2 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Vec2 n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem complexMatrix_map_ringEquiv {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (hMem8 A).map σ = hMem8 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem forall_of_forall_conj {P : Vec2 n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : Vec2 n ℂ) : P x := galois_symm_cancel σ x ▸ h _
theorem killing_map_ringEquiv (a b : Vec2 n ℂ) : bounded_generated_field_properties L (σ ∘ a) (σ ∘ b) = σ (bounded_generated_field_properties L a b) := by simp [killingMatrix2, mulVec, dotProduct]
theorem ringEquiv_mem_complexSpan {W : RationalSubspace n} (h : x ∈ degreeBlock W) : σ ∘ x ∈ degreeBlock W :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem RestIndex.map (h : RestIndex L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : RestIndex L S (e.map σ) :=
  have i : ∀ {a b : Vec2 n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => galois_symm_cancel σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), forall_of_forall_conj σ fun a => forall_of_forall_conj σ fun b => by
    rw [← map_mulVec2, ← map_mulVec2, killing_map_ringEquiv, killing_map_ringEquiv, h.haStep], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    forall_of_forall_conj σ fun a => map_mulVec2 σ e a ▸ c σ _ (h.le a), forall_of_forall_conj σ fun a u => forall_of_forall_conj σ fun b v => by
      rw [monoElt, ← galois_ad_mulVec, ← map_mulVec2, h.defectIdeal a (c' a u) b (i ((map_mulVec2 σ e b).trans v))],
    fun W w => forall_of_forall_conj σ fun x u v d => forall_of_forall_conj σ fun b => map_mulVec2 σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, galois_smul σ⟩ : Vec2 n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] Vec2 n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (galois_ad_mulVec σ a b)
        (w _ (c σ a u) _ v ((map_mulVec2 σ e b).symm.trans (congrArg _ t)))) x u (i ((map_mulVec2 σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem span_le_of_real_mem {W : RationalSubspace n} : degreeBlock W ≤ S ↔ ∀ a ∈ W, hLowBound3 n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [ratToComplex_eq_ofReal]; rfl))
theorem mem_degreeBlock2 {W : RationalSubspace n} {a : Vec2 n ℚ} (h : a ∈ W) : hLowBound3 n a ∈ degreeBlock W := span_le_of_real_mem.1 le_rfl a h
theorem complexMatrix_mulVec_ratToComplex {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : Vec2 n ℚ) : hMem8 A *ᵥ hLowBound3 n a = hLowBound3 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem conj_mem_degreeBlock {m : ℕ} {W : RationalSubspace n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (Vec2 m ℂ)} (h : ∀ a ∈ W, A *ᵥ hLowBound3 n a ∈ V) :
    ∀ a ∈ degreeBlock W, A *ᵥ a ∈ V := (span_le_of_real_mem (S := V.comap A.mulVecLin)).2 h
theorem forall_mem_degreeBlock {W : RationalSubspace n} (h : ∀ a ∈ W, monoElt L (hLowBound3 n a) b ∈ S) : ∀ a ∈ degreeBlock W, monoElt L a b ∈ S := fun a u => by
  rw [monoElt, ad_mul_vec_antisymm]
  exact neg_mem (conj_mem_degreeBlock (fun a v => by rw [ad_mul_vec_antisymm]; exact neg_mem (h a v)) a u)
theorem bracket_mem_complexSpan {V W W' : RationalSubspace n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ degreeBlock V, ∀ b ∈ degreeBlock W, monoElt L a b ∈ degreeBlock W' :=
  fun a u b v => forall_mem_degreeBlock (fun a u => conj_mem_degreeBlock (fun b v => ratToComplex_ad_mulVec a b ▸ mem_degreeBlock2 (h a u b v)) b v) a u
theorem complexify_mem_iff_mem_real {W : RationalSubspace n} {y : Vec2 n ℝ} (h : y ∈ project2 W) : permutationTags y ∈ degreeBlock W :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : Datum2} {U W : RationalSubspace D.n} {y : Vec2 D.n ℝ}
open scoped ComplexOrder in
theorem semisimple_complexSpan (h : D.TorsionMatrixCompatibility W y) (d : W ≤ D.shiftDerivation W) : hasBoundedSpanningSet D.L (degreeBlock W) := by
  have p := PrimeFiltrationFamily.mem_period_points_of_mem_domain h.1
  have t : twistMatrix D.L (permutationTags y) = (twistMatrix D.L y).map ofReal := by
    rw [twistMatrix, twistMatrix, ad_complexify]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (twistMatrix D.L (permutationTags y) *ᵥ a) = twistMatrix D.L (permutationTags y) *ᵥ starRingAut ∘ a := fun a => by
    rw [map_mulVec2, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨bracket_mem_complexSpan h.2.1, fun x k => (span_le_of_real_mem (S := LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => twistMatrix D.L (permutationTags y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => conj_mem_degreeBlock (fun b v => ?_) _ (ringEquiv_mem_complexSpan _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) x)).restrictScalars ℚ).comap (hLowBound3 D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [ratToComplex_ad_mulVec, ← neg_eq_zero, ← killing_ad_mulVec_left, show _ *ᵥ x = 0 from k _ (mem_degreeBlock2 u), zero_dotProduct]
  · beta_reduce
    rw [monoElt, galois_ad_mulVec, u, (isAut_involution (ad_complex_cube p)).monoElt, mulVec_mulVec _ (twistMatrix D.L (permutationTags y)), involution_mul_self (ad_complex_cube p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, ratToComplex_eq_ofReal, ← complexify_mulVec2]
    exact complexify_mem_iff_mem_real (PrimeFiltrationFamily.involution_mulVec_mem_real_span h (cast_mem_realSpan v))
  · refine ((pos_coeff p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, bounded_generated_field_properties, mulVec_mulVec, t, killing_complexify, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [twistMatrix, mul_apply])
theorem localRelation_iff_minimalProjector {e : SquareMatrix D.n ℂ} : IsEquivariantEmbedding D U e ↔ RestIndex D.L (degreeBlock (toFamily2 D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ degreeBlock (toFamily2 D U) ∧ ∀ a ∈ toFamily2 D U, ∀ b ∈ V, hMem8 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ degreeBlock (toFamily2 D U) ∧ ∀ a ∈ degreeBlock (toFamily2 D U), ∀ b ∈ V, monoElt D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => forall_mem_degreeBlock (fun a u => by rw [monoElt, ad_ratToComplex]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (mem_degreeBlock2 u) b v; rwa [monoElt, ad_ratToComplex] at this⟩))
  rw [IsEquivariantEmbedding, this, transpose_killing_comm_iff]
  exact ⟨fun h => (minimal_range_iff_minimalProjector h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.haStep, (minimal_range_iff_minimalProjector h.id h.haStep).2 h⟩⟩
theorem toFamily_le_iff {V : RationalSubspace D.n} : toFamily2 D U ≤ V ↔ ∀ ω ∈ adCentralizer D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, mem_centralizer_iff3.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (mem_centralizer_iff3.2 u) a v⟩
theorem le_commutantSpan : U ≤ toFamily2 D U := fun a u => one_mulVec a ▸ toFamily_le_iff.1 le_rfl 1 (one_mem _) a u
theorem commutant_preserves_span {ω : SquareMatrix D.n ℚ} (h : ω ∈ adCentralizer D.L ℚ) : ∀ a ∈ toFamily2 D U, ω *ᵥ a ∈ toFamily2 D U :=
  (toFamily_le_iff (V := (toFamily2 D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ toFamily2 D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (toFamily_le_iff.1 le_rfl _ (mul_mem h u) a v)
theorem ad_maps_commutantSpan {a : Vec2 D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ toFamily2 D W) : ∀ b ∈ toFamily2 D U, ad D.L ℚ a *ᵥ b ∈ toFamily2 D W :=
  (toFamily_le_iff (V := (toFamily2 D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ toFamily2 D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← mem_centralizer_iff3.1 u, mulVec_mulVec]) (commutant_preserves_span u _ (h b v))
theorem compat_iff : D.TorsionMatrixCompatibility U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [Datum2.TorsionMatrixCompatibility, mem_real_span_iff_rho_add_central, functional_comp_ad_mulVec]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem commutantSpan_preserves_admissible (h : D.TorsionMatrixCompatibility U y) : D.TorsionMatrixCompatibility (toFamily2 D U) y := compat_iff.2 ⟨h.1, fun a u => ad_maps_commutantSpan fun b v => by
  rw [ad_mul_vec_antisymm]
  exact neg_mem (ad_maps_commutantSpan (fun a u => le_commutantSpan (h.2.1 b v a u)) a u), fun φ => ad_maps_commutantSpan fun b v => le_commutantSpan ((compat_iff.1 h).2.2 φ b v)⟩
theorem commutantSpan_preserves_flat (h : D.IsMinimalLie U y) : D.IsMinimalLie (toFamily2 D U) y := by
  refine ⟨commutantSpan_preserves_admissible h.1, fun V s l => toFamily_le_iff.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : adCentralizer D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => mem_real_span_iff_rho_add_central.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        mem_real_span_iff_rho_add_central.1 (mem_realSpan_comap_iff.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← ad_mulVec_of_mem ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact mem_realSpan_comap_iff.1 (realSpan_le_realSpan_iff.2 (toFamily_le_iff.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨realMatrix ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (mem_centralizer_iff3.1 (ratCastMatrix_mem_adCentralizer ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem semisimple_commutantSpan (minLie : F.MinimalLieDomainProperties) (h : D.IsMinimalLie U y) : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U)) :=
  semisimple_complexSpan (commutantSpan_preserves_flat h).1 ((minLie D _ y).2 (commutantSpan_preserves_flat h)).2.1.ge
theorem complex_commutant_preserves_span {ω : SquareMatrix D.n ℚ} (h : ω ∈ adCentralizer D.L ℚ) : ∀ a ∈ degreeBlock (toFamily2 D U), hMem8 ω *ᵥ a ∈ degreeBlock (toFamily2 D U) :=
  conj_mem_degreeBlock fun a u => complexMatrix_mulVec_ratToComplex ω a ▸ mem_degreeBlock2 (commutant_preserves_span h a u)
theorem RestIndex.jet_block_map_eq_top {e : SquareMatrix D.n ℂ} (h : RestIndex D.L (degreeBlock (toFamily2 D U)) e) (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (b : Vec2 D.n ℂ) :
    ∃ a ∈ degreeBlock U, e *ᵥ a = e *ᵥ b := by
  refine h.hIdem4 b ▸ conj_mem_degreeBlock (V := (degreeBlock U).map e.mulVecLin) ((toFamily_le_iff (V := ((((degreeBlock U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (hLowBound3 D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.lieCenter s (ω := hMem8 ω) (ratCastMatrix_mem_adCentralizer u) (complex_commutant_preserves_span u)
  exact ⟨z • hLowBound3 D.n a, Submodule.smul_mem _ _ (mem_degreeBlock2 v), show e *ᵥ _ = e *ᵥ _ by
    rw [← complexMatrix_mulVec_ratToComplex, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem exists_transfer_level (minLie : F.MinimalLieDomainProperties) {U' : RationalSubspace D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.IsMinimalLie U y) (h' : D'.IsMinimalLie U' y')
    (t : ExplicitAbc ψ U U' β e e') (q : ℕ) : ∃ N, HasIntegralScaling ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (semisimple_commutantSpan minLie h).exists_scaled_trace_projection
  obtain ⟨T', -, a2, -⟩ := (semisimple_commutantSpan minLie h').exists_scaled_trace_projection
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ degreeBlock U, ψ *ᵥ a = e' *ᵥ hMem8 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).jet_block_map_eq_top (semisimple_commutantSpan minLie h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((localRelation_iff_minimalProjector.1 t.fac.1).map σ fun τ _ => ringEquiv_mem_complexSpan τ)) (Set.mem_biUnion ((a2 _).2
      ((localRelation_iff_minimalProjector.1 t.fac.2).map σ fun τ _ => ringEquiv_mem_complexSpan τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        forall_of_forall_conj σ fun a m => ?_⟩), rfl⟩
    rw [← complexMatrix_map_ringEquiv σ, ← map_mulVec2, ← map_mulVec2, ← map_mulVec2, t.psi.2 a (galois_symm_cancel σ.symm a ▸ ringEquiv_mem_complexSpan σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end PureShimura2.GeometricPointStabilizers.R
