/- Reading edition
Studies sets cut out by invariant forms, showing unions remain cut out, Galois conjugate
cones stay inside, level invariance of cones, and bounded coset representatives for
congruence subgroups.
-/

import P.SpecialPoints.L.LocalEquivalenceHeightBoundStatements
import P.SpecialPoints.O.OrbitDescentAndMultiplicityLayers
import P.SpecialPoints.T.ThetaLevelCountingTransfer
import P.SpecialPoints.A.AlgebraicPolynomialEquationDescent
import P.SpecialPoints.F.FormsClosureAndOrbitTransfer
import P.SpecialPoints.S.ShortCosetWordsAndMatrixBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.ChartBounds
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix MvPolynomial Set PureShimuraBounds2.B.FormAlgebra HermitianTransfer.B HermitianTransfer.FrameTransport
variable {D : Datum2} {Γ Γ' : Subgroup (IntGL D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → Frame2 D.L D.y₀ → ℂ} {γ t : IntGL D.n} {y y' : Vec2 D.n ℝ}
  {V W : Set (Vec2 D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem le_partition2 {f} (l : Γ' ≤ Γ) (z : IsForm2 D.L D.y₀ Γ k f) : IsForm2 D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem is_form_eval_homogeneous (h : ∀ i, IsForm2 D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    IsForm2 D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => isForm_add) isForm_zero fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := isForm_mul (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (isForm_prod Finset.univ fun i => isForm_pow (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem cut_out_by_forms_of_cut_out_over_field (h : ∀ i, IsForm2 D.L D.y₀ Γ k (Θ i)) (c : CutOutOverField2 D.L D.y₀ Θ K δ V) : CutOutInWeight2 D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), is_form_eval_homogeneous h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (termModel.joinedRays P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (termModel.joinedRays P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem cutOut_finset_union (fr : LocalStructureStatement) {ι : Type} (S : Finset ι) {f : ι → Set (Vec2 D.n ℝ)} (h : ∀ i ∈ S, CutOutInWeight2 D.L D.y₀ Γ δ (f i)) :
    CutOutInWeight2 D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, isForm_one⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', isForm_mul z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem mem_of_galois_conj_cone (c : CutOutOverField2 D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' cone2 D.L D.y₀ Θ {y} = cone2 D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : PureShimura2.F.CanonicalHeights2)
include lv
theorem cone_invariant_of_level (h : ∀ i, IsForm2 D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.level2 M) (g : γ ∈ Γ) (y : Vec2 D.n ℝ) :
    cone2 D.L D.y₀ Θ {act2 γ y} = cone2 D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, cone2 D.L D.y₀ Θ {y} ⊆ cone2 D.L D.y₀ Θ {act2 γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, modularAction γ B, frame_of_aut (isAut_unipotent_real lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [arithmetic_action_inv_apply2])).antisymm (c γ g y)
theorem norm2 : ∀ γ ∈ D.level2 1, ∀ β ∈ D.level2 M, γ * β * γ⁻¹ ∈ D.level2 M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨isAut_unipotent_real lv (mul_mem (mul_mem g (mem_level_one_of_isAut lv (isAut_unipotent_real lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem exists_bounded_coset_rep (hg : congruenceGeneration D 1 b) (finiteIndex : Index2 D.L D.y₀ Γ s) (g : γ ∈ D.level2 1) :
    ∃ t ∈ D.level2 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := finiteIndex.2
  obtain ⟨Q, _, o, hQSpec, hCardLe, -, hReps, -⟩ := B.LayeredIndex.exists_coset_reps_card_eq_index (Λ := D.level2 1) fun γ g => t2 γ (isAut_unipotent_real lv g)
  have : Nonempty Q := ⟨(hReps 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, hLSpec, hLCount⟩ := Ackermann2.exists_short_coset_word (Γ.subgroupOf (D.level2 1)) (hCardLe.trans_ne Fintype.card_ne_zero) {g | CellAssignment b (g : IntGL D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.level2 1 ∧ CellAssignment b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.level2 1 => (⟨x, hy⟩ : D.level2 1) ∈ Submonoid.closure {g : D.level2 1 | CellAssignment b (g : IntGL D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.level2 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (Ackermann2.list_prod_and_inv_entry_bounds l l1 i j).2.trans ?_, hLCount⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (hLSpec.le.trans (hCardLe.trans_le (hQSpec.trans t1)))
theorem translate_span_bounded (g : t ∈ D.level2 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (Vec2 D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (matrixCentralizer '' A))) (o : D.n * (a * ω) ≤ ω') :
    ComplexityAtMost2 D.L D.y₀ Γ ω' (orbitSet Γ (act2 t '' domain2 D.L D.y₀ (Submodule.span ℚ (matrixCentralizer '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (matrixCentralizer '' _)) ∧ _ = orbitSet Γ (domain2 D.L D.y₀ (Submodule.span ℚ (matrixCentralizer '' _)))
  rw [show matrixCentralizer '' ((t.1 *ᵥ ·) '' A) = (hgZero2 ℚ t).mulVecLin '' (matrixCentralizer '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (matrixCentralizer '' A) = U at h
  have e : realMatrix (hgZero2 ℚ t) = hgZero2 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ project2 (U.map (hgZero2 ℚ t).mulVecLin) ↔ ∃ y ∈ project2 U, act2 t y = x := fun x => by
    rw [L.map_real_span_mem, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨arithmeticAction_mem_of_terms lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, cast_matrix_intertwines_ad (isAut_unipotent_real lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (arithmetic_action_inv_apply2 t y)).mp (arithmeticAction_mem_of_terms lv (inv_mem g) u.1), v⟩, rfl⟩
end PureShimuraBounds2.FinitenessProof.ChartBounds
