module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Line

@[expose] public section

open Filter
noncomputable section
namespace AbcFoundations.WittJets.WordInduction
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem mem_weightSpan_iff {k : ℕ →₀ ℤ} {c : ℤ} {v : AA p m} : v ∈ onW p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem shearLinear_mem_weightSpan {k : ℕ →₀ ℤ} {a : ℕ} {u : AA p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : AA p m}
    (hv : v ∈ onW p m k c) : shL a u v ∈ onW p m k c := by
  rw [mem_weightSpan_iff] at hv ⊢
  intro l hl
  rw [shearLinear_apply, Finsupp.add_apply, Finsupp.smul_apply, hv l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [hv a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem grMap_basisShear₂ {k : ℕ →₀ ℤ} {a : ℕ} {u : AA p m} (hu : ∀ l, k l ≠ k a → u l = 0) : GrMap (basisShear a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => shearLinear_mem_weightSpan hu hv) fun v hv => ?_
  refine ⟨shL a (-u) v, shearLinear_mem_weightSpan (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) hv, ?_⟩
  have := shearLinear_neg_shearLinear a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem isAdmissibleModule_span₂ (v : AA p m) : IsAdmissibleModule (sp v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem move_span (g : FinitaryGLZModPow p m) (v : AA p m) : mv g (sp v) = sp (g.1 v) := by
  rw [mv, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem homog_single_span {a : ℕ} {v : AA p m} (hv : v a = 0) : Homog (Finsupp.single a 1) (sp v) := by
  have h : sp v ≤ onW p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, mem_weightSpan_iff]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem sim_cases {L : Type*} [RkLat L] {q : ℕ} {x y : ℕ → ι → Fil L} (P : ι → Prop)
    (h : Sim q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : Sim q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : Sim q x y := by
  refine Sim.of_cases P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem sim_chain {L : Type*} [RkLat L] {q : ℕ} {x x' : ℕ → ι → Fil L} {T S U : ℕ → ι → ValuePreservingAut L} {E : ValuePreservingAut L}
    (A : Sim q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : Sim q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    Sim q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (Sim.of_eq fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((Sim.of_eq fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (Sim.of_eq fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem fp_lines {a : ℕ} {v : ι → AA p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    FamilyLevelFixedProperty (X.nl a) p fun _ i => X.ζ (sp (v i)) := by
  have := fin.to_subtype
  refine FamilyLevelFixedProperty.of_cases (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (sp (v i))) =
      fun _ _ => X.ζ (sp (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.moduleWeightFixedProperty_single_line (h i₀)).fam _

theorem tor_smul {N : Lvl Ω} {y : Ω.F} (h : N.Keeps y) (D : ℕ) (t : (Kb p)ˣ) : ofUnit (N.tor p D t) • y = y :=
  unit_smul_eq fun a => Lvl.stab_fn (h a) _

theorem commute_tor {g : FinitaryGLZModPow p m} {k : ℕ →₀ ℤ} (h : GrMap g k k) (D : ℕ) (t : (Kb p)ˣ) :
    Commute (X.a g) (ofUnit ((X.wl k).tor p D t)) := by
  rw [commute_iff_eq, X.a_mul_tor, X.moveLevel_weightLevel h]

theorem step {a : ℕ} (ha : a ≠ 0) (t : ι → (Kb p)ˣ) {s : ℕ → ι → (End Ω)ˣ} {v : ι → AA p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.nl 0).CommutesWithLevel₂ (s D i).1) (sa : ∀ D i, (X.nl a).CommutesWithLevel₂ (s D i).1)
    (sE : ∀ D i, Commute (X.a (basisShear 0 (eA a))) (ofUnit (s D i))) :
    Sim p (fun D i => (ofUnit ((X.nl 0).tor p D (t i))⁻¹ * X.a (basisShear 0 (eA a)) * ofUnit ((X.nl 0).tor p D (t i))) •
        ofUnit (s D i) • X.ζ (sp (eA 0 + v i)))
      fun D i => ofUnit ((X.nl a).tor p D (t i) * s D i) • X.ζ (sp (eA 0 + (eA a + v i))) := by
  have F0 : FamilyLevelFixedProperty (X.nl 0) p fun D i => ofUnit (s D i) • X.ζ (sp (eA 0 + v i)) :=
    (fp_lines X (v := fun i => eA 0 + v i)
      ((fin.image (eA 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).unit s0
  have Ka : ∀ D i, (X.nl a).Keeps (ofUnit (s D i) • X.ζ (sp (eA 0 + v i))) := fun D i =>
    (sa D i).keeps (X.weightedLevel_keeps_zeta_of_homog (isAdmissibleModule_span₂ _) (homog_single_span (by simp [va, ha])))
  have fin' : (Set.range fun i => eA 0 + (eA a + v i)).Finite :=
    (fin.image fun w => eA 0 + (eA a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have G0 := (fp_lines X (a := 0) fin' fun i => by simp [v0, ha]).unit s0
  have Ga := (fp_lines X (a := a) fin' fun i => by simp [va, ha]).unit sa
  have hE : ∀ D i, X.a (basisShear 0 (eA a)) • ofUnit (s D i) • X.ζ (sp (eA 0 + v i)) =
      ofUnit (s D i) • X.ζ (sp (eA 0 + (eA a + v i))) := fun D i => by
    rw [← mul_smul, (sE D i).eq, mul_smul, X.a_zeta _ (isAdmissibleModule_span₂ _), move_span, basisShear_apply]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (basisShear 0 (eA a)))
      (ofUnit ((X.wl (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine commute_tor X (grMap_basisShear₂ fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := ExactModuleSystem.sim_tor_add F0 (FamilyLevelFixedProperty.of_keeps Ka) t
  have B := ExactModuleSystem.sim_tor_add G0 Ga t
  simp only [map_mul, map_inv] at A B ⊢
  exact (sim_chain A B (fun D i => tor_smul (Ka D i) D (t i)) hE fun D i => hT D (t i)).trans
    (Sim.of_eq fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def tors (𝔞 : List (ℕ × (ι → Kb p))) (D : ℕ) (i : ι) : (End Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.nl l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def vec (m : ℕ) (𝔞 : List (ℕ × (ι → Kb p))) (i : ι) : AA p m := (𝔞.map fun l => if l.2 i = 0 then 0 else eA l.1).sum
def rhs (𝔞 : List (ℕ × (ι → Kb p))) (D : ℕ) (i : ι) : Ω.F := ofUnit (tors X 𝔞 D i) • X.ζ (sp (eA 0 + vec m 𝔞 i))

variable {𝔞 𝔞' : List (ℕ × (ι → Kb p))} {l : ℕ × (ι → Kb p)} {i : ι}
theorem tors_cons_zero (h : l.2 i = 0) (D : ℕ) : tors X (l :: 𝔞) D i = tors X 𝔞 D i := by simp [tors, h]
theorem tors_cons (h : l.2 i ≠ 0) (D : ℕ) :
    tors X (l :: 𝔞) D i = (X.nl l.1).tor p D (Units.mk0 _ h) * tors X 𝔞 D i := by simp [tors, h]
theorem vec_cons_zero (h : l.2 i = 0) : vec m (l :: 𝔞) i = vec m 𝔞 i := by simp [vec, h]
theorem vec_cons (h : l.2 i ≠ 0) : vec m (l :: 𝔞) i = eA l.1 + vec m 𝔞 i := by simp [vec, h]

theorem finite_vec (𝔞 : List (ℕ × (ι → Kb p))) : (Set.range (vec m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (eA l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (vec_cons_zero h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (vec_cons h).symm⟩

theorem vec_apply {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : vec m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [vec_cons_zero hl]
    · rw [vec_cons hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem tors_induction {P : (End Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.nl l.1).tor p D t)) (i : ι) : P (tors X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem nl_com_tors (a D : ℕ) (i : ι) : (X.nl a).CommutesWithLevel₂ (tors X 𝔞 D i).1 :=
  tors_induction X (P := fun u => (X.nl a).CommutesWithLevel₂ u.1) (fun _ => Commute.one_right _) (fun _ _ => Lvl.CommutesWithLevel₂.mul)
    (fun _ _ _ => X.weightLevel_commute _ _ _) i

theorem commute_shear_tors {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (basisShear 0 (eA a))) (ofUnit (tors X 𝔞 D i)) := by
  refine tors_induction X (P := fun u => Commute (X.a (basisShear 0 (eA a))) (ofUnit u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commute_tor X (grMap_basisShear₂ fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem familyLevelFixedProperty_rhs (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : FamilyLevelFixedProperty (X.nl 0) p (rhs X 𝔞) :=
  (fp_lines X (v := fun i => eA 0 + vec m 𝔞 i)
    (((finite_vec 𝔞).image (eA 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [vec_apply h0]).unit fun D i => nl_com_tors X 0 D i

theorem rhs_eq_of_perm (h : 𝔞.Perm 𝔞') (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X 𝔞' D i := by
  have hv : vec m 𝔞 i = vec m 𝔞' i := (h.map _).sum_eq
  have ht : tors X 𝔞 D i = tors X 𝔞' D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.weightLevel_commute _ _ _ _)
  rw [rhs, rhs, hv, ht]

theorem gam_smul_rhs_sim_rhs_cons (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    Sim p (fun D i => X.gam 0 (eA l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h0' : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine sim_cases (fun i => l.2 i = 0) (Sim.of_eq fun D i => ?_) ?_
  · rw [rhs, rhs, tors_cons_zero X i.2, vec_cons_zero i.2, i.2, X.gam_zero, one_smul]
  · have S := step X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => tors X 𝔞 D i) (v := fun i => vec m 𝔞 i)
      ((finite_vec 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => vec_apply h0' _)
      (fun i => vec_apply ha _) (fun D i => nl_com_tors X _ D _) (fun D i => nl_com_tors X _ D _)
      fun D i => commute_shear_tors X h0' ha D _
    refine (Sim.of_eq fun D i => ?_).trans (S.trans (Sim.of_eq fun D i => ?_))
    · rw [ExactModuleSystem.gam, dite_eq_right i.2, rhs]
    · rw [rhs, tors_cons X i.2, vec_cons i.2]
end Right

end AbcFoundations.WittJets.WordInduction
