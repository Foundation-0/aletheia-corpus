module

public import AbcConjecture.Foundations.JetTheory.OrthogonalCopies.WordVanishing

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard FiniteLengthSystem
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [RkLat L] {x y : Fil L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem jointLaw_eq_of_normalCorner (h : ∀ a b, val (x.step a ⊓ y.step b) = normalCorner p q r a b) :
    Fil.law2 x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem inner_eq_mul_of_normalCorner (h : ∀ a b, val (x.step a ⊓ y.step b) = normalCorner p q r a b) : ip x y = p * q := by
  have l2 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := l2.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [Fil.ip_eq_integral_law2, jointLaw_eq_of_normalCorner h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((l2.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem val_inf_of_corner (h : ∀ a b, val (x.step a ⊓ y.step b) = normalCorner p q r a b) (h0 : ip x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← Fil.jointLaw_Ici_prod_univ x y, jointLaw_eq_of_normalCorner h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← Fil.jointLaw_univ_prod_Ici x y, jointLaw_eq_of_normalCorner h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, normalCorner]
  rcases mul_eq_zero.1 ((inner_eq_mul_of_normalCorner h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem length_inf_eq_mul_of_disjoint {I I' : Finset Name} {x x' : LeveledPartitionParty Name} (h : x.IsOn I) (h' : x'.IsOn I')
    (hd : Disjoint I I') (a b : ℝ) :
    lg ((W.F x).step a ⊓ (W.F x').step b) = lg ((W.F x).step a) * lg ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact val_inf_of_corner hn (W.inner_eq_zero_of_disjoint₂ h h' hd) a b

theorem party_exists_partition_copies_disjoint {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) :
    ∃ (g : ℕ → Ren) (J : ℕ → Finset Name), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsOn (J i) := by
  choose g _ _ hg using fun c => exists_renaming_copy c I
  refine ⟨g, fun c => I.image (Name.emb c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.copy c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (Name.emb_inj e).1.symm

theorem disjoint_biUnion_range {J : ℕ → Finset Name} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem inInvariantPolarCone_of_plus {x : LeveledPartitionParty Name} (h : x.Plus) : InInvariantPolarCone (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJ, on⟩ := party_exists_partition_copies_disjoint hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.mv_F (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : LeveledPartitionParty Name, y.IsOn ((Finset.range N).biUnion J) ∧
      boxSum (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.zero, LeveledPartitionParty.isOn_zero, W.F_zero.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, ey⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjoint_biUnion_range hJ N)
      · rw [boxSum, ey, e, W.add _ _ _ _ hy (on N) (disjoint_biUnion_range hJ N)]
  refine inInvariantPolarCone_of_orthogonal_copies g fun N => ?_
  obtain ⟨y, hy, ey⟩ := sum N
  rw [ey, e, W.inner_eq_zero_of_disjoint₂ hy (on N) (disjoint_biUnion_range hJ N)]

theorem inner_F_eq_zero_of_livesOff {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) {y : W.M.F} (hy : LivesOff W I y) :
    ip (W.F x) y = 0 := by
  refine inner_eq_zero_of_steps₂ (inInvariantPolarCone_of_plus ⟨I, h⟩) (livesOn_F h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [inner_ind_eq_mul_mean_of_indep (length_inf_eq_mul_of_disjoint h' h hd.symm b), (W.mean_F ⟨I, h⟩).1, mul_zero]

def centeredIndicator₂ (U : W.M.Sub Unit) : W.M.F := (Fil.ind U).addConst (-lg U)

theorem smul_centeredIndicator (g : Ren) (U : W.M.Sub Unit) : g • centeredIndicator₂ U = centeredIndicator₂ ((W.act.hom g).app Unit U) := by
  rw [centeredIndicator₂, centeredIndicator₂, W.act_length, W.smul_def, W.mv_addConst]
  exact congrArg (Fil.addConst · _)
    (Fil.mapVal_ind _ (W.act_length g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem powerFunctional_centeredIndicator (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    fv (centeredIndicator₂ U) S = lg (M := W.M) (S ⊓ U.pow ι) - lg S * lg U := by
  rw [centeredIndicator₂, powerFunctional_ind_addConst]; ring

theorem inner_centeredIndicator (U : W.M.Sub Unit) (y : W.M.F) : ip (centeredIndicator₂ U) y = ip (Fil.ind U) y - lg U * y.mean := by
  rw [centeredIndicator₂, Fil.inner_addConst_left]; ring

theorem inner_centeredIndicator_eq_zero {U V : W.M.Sub Unit} (h : lg (U ⊓ V) = lg U * lg V) : ip (centeredIndicator₂ U) (centeredIndicator₂ V) = 0 := by
  have m : mass (W.M.Sub Unit) = 1 := W.mass
  rw [inner_centeredIndicator, centeredIndicator₂, Fil.inner_addConst_right, Fil.inner_indicator_indicator₂, Fil.mean_addConst, Fil.mean_ind, Fil.mean_ind, m]
  simp only [val_eq_length, h]
  ring

theorem livesOn_centeredIndicator {I : Finset Name} {y : W.M.F} (h : LivesOn I y) (a : ℝ) : LivesOn I (centeredIndicator₂ (y.step a)) :=
  fun g J hg hd => by rw [smul_centeredIndicator, ← W.mv_step, ← W.smul_def, h g J hg hd]

theorem inner_centeredIndicator_box {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) (a : ℝ) {y z : W.M.F}
    (hy : LivesOff W I y) (hz : LivesOff W I z) :
    ip (centeredIndicator₂ ((W.F x).step a)) (y ⊞₂ z) = ip (centeredIndicator₂ ((W.F x).step a)) y + ip (centeredIndicator₂ ((W.F x).step a)) z := by
  have add : ip (W.F x) (y ⊞₂ z) = ip (W.F x) y + ip (W.F x) z := by
    rw [inner_F_eq_zero_of_livesOff h hy, inner_F_eq_zero_of_livesOff h hz, inner_F_eq_zero_of_livesOff h ((cone_livesOff I).1.box y hy z hz), add_zero]
  simp only [inner_centeredIndicator, Fil.inner_indicator_step_box add, Fil.mean_box]
  ring

variable [W.IsDense]

theorem inN_centeredIndicator {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) (a : ℝ) : InInvariantPolarCone (centeredIndicator₂ ((W.F x).step a)) := by
  obtain ⟨g, J, hJ, on⟩ := party_exists_partition_copies_disjoint h
  have e : ∀ i, g i • centeredIndicator₂ ((W.F x).step a) = centeredIndicator₂ ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [smul_centeredIndicator, W.act_F _ _ _ ⟨I, h⟩]
  refine inInvariantPolarCone_of_orthogonal_copies g fun N => ?_
  simp only [e]
  have off : ∀ i < N, LivesOff W (J N) (centeredIndicator₂ ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (livesOn_centeredIndicator (livesOn_F (on i)) a).off (hJ hi.ne')
  have part : ∀ n ≤ N, ip (centeredIndicator₂ ((W.F (x.move (g N).1)).step a))
      (boxSum (fun i => centeredIndicator₂ ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact coneInner_zero_right _
    | succ n ih =>
      rw [boxSum, inner_centeredIndicator_box (on N) a ((cone_livesOff _).1.boxSum fun i hi => off i (by omega)) (off n hn),
        ih (by omega), inner_centeredIndicator_eq_zero (length_inf_eq_mul_of_disjoint (on N) (on n) (hJ (by omega)) a a), add_zero]
  rw [coneInner_comm, part N le_rfl]

theorem length_inf_pow_of_subOff {I : Finset Name} {U : W.M.Sub Unit} (hU : U ∈ stepsOn LeveledPartitionParty.Plus W.F I)
    {S : W.M.Sub ι} (hS : SubOff W I S) : lg (M := W.M) (S ⊓ U.pow ι) = lg S * lg U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, PP.Word (stepsOff W I) ι T → lg (M := W.M) (T ⊓ U.pow ι) = lg T * lg U := by
    intro T hT
    rw [← sub_eq_zero, ← powerFunctional_centeredIndicator]
    refine powerFunctional_eq_zero_of_word (inN_centeredIndicator h a) (livesOn_centeredIndicator (livesOn_F h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← powerFunctional_unit, powerFunctional_centeredIndicator, PP.Sub.pow_unit, length_inf_eq_mul_of_disjoint h' h hd.symm, sub_self]
  have le : lg U ≤ 1 := (length_mono₂ le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, near⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := ValLat.abs_val_inf_sub_le_d1 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := ValLat.abs_val_sub_le_d1 S T
  simp only [val_eq_length, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |lg T * lg U - lg S * lg U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (length_nonneg₃ U)]
    nlinarith [abs_nonneg (lg S - lg T)]
  linarith [abs_sub_le (lg (M := W.M) (S ⊓ U.pow ι)) (lg T * lg U) (lg S * lg U)]

theorem inner_eq_zero_of_livesOn_livesOff {I : Finset Name} {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x) (hy : LivesOff W I y) :
    ip x y = 0 := by
  refine inner_eq_zero_of_steps₂ hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [inner_ind_eq_mul_mean_of_indep fun a => ?_, mean_eq_zero_of_inInvariantPolarCone hN, mul_zero]
  have := length_inf_pow_of_subOff hU (hx.off hd.symm a)
  rwa [PP.Sub.pow_unit, inf_comm, mul_comm] at this

end AbcFoundations.JetTheory
