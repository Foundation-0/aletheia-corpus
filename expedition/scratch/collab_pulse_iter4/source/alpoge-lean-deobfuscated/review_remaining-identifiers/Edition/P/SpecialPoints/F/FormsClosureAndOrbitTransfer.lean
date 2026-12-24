/- Reading edition
Shows forms are closed under constants, sums, products and powers, relates frame vanishing
under translation, and proves that cut-out weight bounds transfer to normalizing
overgroups.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.P.PolynomialGrowthAutomorphicForms

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.FormAlgebra
open Matrix PureShimura2 HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.HasLocalProductExpansion (isAut_unipotent_real arithmeticAction_mem_of_terms arithmeticAction_mul_apply arithmetic_action_inv_apply2)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt)
variable {D : Datum2} {Γ Γ' : Subgroup (IntGL D.n)} {k k' : ℕ} {f f' : Frame2 D.L D.y₀ → ℂ} {γ : IntGL D.n}

def modularAction (γ : IntGL D.n) (F : Frame2 D.L D.y₀) : Frame2 D.L D.y₀ := (hgZero2 ℂ γ * of F :)
theorem actOn_mul (γ δ : IntGL D.n) (F : Frame2 D.L D.y₀) : modularAction (γ * δ) F = modularAction γ (modularAction δ F) := by
  rw [modularAction, cast_integral_matrix_mul, Matrix.mul_assoc]; rfl
theorem modular_action_one3 (F : Frame2 D.L D.y₀) : modularAction 1 F = F := by rw [modularAction, cast_integral_matrix_one, Matrix.one_mul]; rfl
theorem isForm_one : IsForm2 D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem isForm_zero : IsForm2 D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem isForm_mul (a : IsForm2 D.L D.y₀ Γ k f) (b : IsForm2 D.L D.y₀ Γ k' f') : IsForm2 D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem isForm_add (a : IsForm2 D.L D.y₀ Γ k f) (b : IsForm2 D.L D.y₀ Γ k f') : IsForm2 D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem isForm_pow (a : IsForm2 D.L D.y₀ Γ k f) (j : ℕ) : IsForm2 D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact isForm_one
  | succ j h => rw [pow_succ]; exact isForm_mul h a
theorem isForm_prod {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → Frame2 D.L D.y₀ → ℂ} (a : ∀ i, IsForm2 D.L D.y₀ Γ (k i) (f i)) :
    IsForm2 D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact isForm_one
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact isForm_mul (a i) h
theorem isForm_comp_of_conjugation (h : IsAut2 D.L D.y₀ γ) (a : IsForm2 D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : IsForm2 D.L D.y₀ Γ' k (f ∘ modularAction γ) :=
  ⟨a.holo.comp (fun F _ => ((EntrywiseAnalyticAt.const (hgZero2 ℂ γ)).mul (EntrywiseAnalyticAt.of2 F)).stack.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, frame_of_aut h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (hgZero2 ℂ γ) (of B) g).symm).trans (a.wt _ _ (frame_of_aut h u) g d),
    fun β v _ B u => (congrArg f (show modularAction γ (modularAction β B) = modularAction (γ * β * γ⁻¹) (modularAction γ B) by
      rw [← actOn_mul, ← actOn_mul, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (frame_of_aut h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (modularAction γ B)‖ ^ 2 * ‖det A‖ ^ k) (killing_form_invariant h (of B)).symm).trans_le
      (c _ _ (frame_of_aut h u))⟩
theorem frame_vanishing_translate (lv : F.CanonicalHeights2) (h : γ ∈ D.level2 1) {x} : (∀ B, IsAdaptedFrame2 D.L D.y₀ x B → f (modularAction γ B) = 0) ↔
    ∀ B, IsAdaptedFrame2 D.L D.y₀ (act2 γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (modularAction γ⁻¹ B) ((congrArg (IsAdaptedFrame2 D.L D.y₀ · _) (arithmetic_action_inv_apply2 γ x)).mp (frame_of_aut (isAut_unipotent_real lv (inv_mem h)) u))
    rwa [← actOn_mul, mul_inv_cancel, modular_action_one3] at this, fun z _ u => z _ (frame_of_aut (isAut_unipotent_real lv h) u)⟩
theorem tor (fr : HasLocalProductExpansion.LocalStructureStatement) {x} (u : x ∈ D.X) : ∃ B₀, IsAdaptedFrame2 D.L D.y₀ x B₀ ∧ ∀ Γ k f, IsForm2 D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, IsAdaptedFrame2 D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, hWitnessCondition, hWitnessBound, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f hWitnessBound).trans ((mul_eq_zero_iff_right (pow_ne_zero k hWitnessCondition)).1 ((a.wt _ _ (h x u).1 w hWitnessCondition).trans z))

open Polynomial in
theorem eq_zero_of_power_sums_eq_zero {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem exists_finite_coset_reps {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem cut_out_orbit_transfer (lv : F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) : CutOutOrbitTransfer := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have hLambdaAction := fun γ (u : γ ∈ Λ) => isAut_unipotent_real lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ modularAction γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, isForm_comp_of_conjugation (hLambdaAction _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨act2 γ⁻¹ x, hV.ge ⟨arithmeticAction_mem_of_terms lv (l1 (inv_mem u)) v.1,
      fun f w => (frame_vanishing_translate lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using arithmetic_action_inv_apply2 γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, IsForm2 D.L D.y₀ Λ k p) ∧ ∀ x ∈ orbitSet Λ V, ∀ B, IsAdaptedFrame2 D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ arithmeticAction_mem_of_terms lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨arithmeticAction_mem_of_terms lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (frame_vanishing_translate lv (l1 (inv_mem u))).2
      (by rw [arithmetic_action_inv_apply2]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, hRepCondition, hRepMem, hCosetCover⟩ := exists_finite_coset_reps fun γ u => s2 γ (hLambdaAction γ u)
  replace hRepCondition := hRepCondition.trans s1
  obtain ⟨B₀, hBasePointMem, hBasePointCondition⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (modularAction (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (hRepMem q), _, hV.ge
    ⟨arithmeticAction_mem_of_terms lv (l1 (hRepMem q)) u.1, fun f w => (hT f w).elim fun k a => (frame_vanishing_translate lv (l1 (hRepMem q))).1 (hBasePointCondition _ _ _ (isForm_comp_of_conjugation (hLambdaAction _ (hRepMem q)) a.2 (n _ (hRepMem q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (arithmetic_action_inv_apply2 _ y).symm⟩
  choose f f1 f2 using this
  choose k k1_2 k2 using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ IsForm2 D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ orbitSet Λ V, ∀ B, IsAdaptedFrame2 D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => k1_2 q).trans (Nat.mul_le_mul_right δ hRepCondition),
      isForm_prod Finset.univ fun q => isForm_comp_of_conjugation (hLambdaAction _ (hRepMem q)) (k2 q) (n _ (hRepMem q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (hCosetCover γ a).1
    exact (frame_vanishing_translate lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (actOn_mul _ _ B).symm).trans (((k2 q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (hCosetCover 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ hBasePointMem).symm.trans (eq_zero_of_power_sums_eq_zero (fun q => h (modularAction (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ modularAction (o q)) ^ (j + 1)) (IsForm2 D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => isForm_add) isForm_zero fun q _ => isForm_pow (isForm_comp_of_conjugation (hLambdaAction _ (hRepMem q)) h1 (n _ (hRepMem q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ modularAction (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le hRepCondition)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ hBasePointMem)
  · obtain ⟨π, p⟩ := (hCosetCover μ v).2
    have e : ∀ q, h (modularAction (o (π q)) (modularAction μ B)) = h (modularAction (o q) B) := fun q => (congrArg h (show _ = modularAction (o (π q) * μ * (o q)⁻¹) (modularAction (o q) B) by
      rw [← actOn_mul, ← actOn_mul, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (frame_of_aut (hLambdaAction _ (hRepMem q)) w))
    exact (Finset.sum_apply (modularAction μ B) _ _).trans (((π.sum_comp fun q => h (modularAction (o q) (modularAction μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ modularAction (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (hRepMem q) v, z, b, (congrArg (act2 (o q)) e).trans
      (arithmeticAction_mul_apply _ _ z).symm⟩ _ (frame_of_aut (hLambdaAction _ (hRepMem q)) w))).trans (zero_pow j.succ_ne_zero)
end PureShimuraBounds2.B.FormAlgebra
