module
public import AbcConjecture.Foundations.WittJets.ExactJets.StepFunctionDensity
public import AbcConjecture.Foundations.JetTheory.WindowJets.Shear
import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import all AbcConjecture.Foundations.JetTheory.WindowJets

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.StepJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def profileOnLowDigits (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : Digits W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : UniformVariablePoint W n := digitSum D n (profileOnLowDigits γ j)

theorem isBoundedBorelProfile_profileOnLowDigits {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (j i : ℕ) : IsBoundedBorelProfile p (profileOnLowDigits γ j i) := by
  unfold profileOnLowDigits
  split_ifs
  exacts [h, WindowJets.isBoundedBorelProfile_zero]

variable {D : Digits W} [W.IsDense] {E : NameSampleSpace → ZMod (p ^ n)}

theorem inner_low_eq_min_mul (hp : 7 ≤ p) (hE : Unif E) {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') (hj : j ≤ n) :
    ip (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * profileInnerProduct p γ γ' := by
  rw [low, low, (digitSum_add (isBoundedBorelProfile_profileOnLowDigits h j) (isBoundedBorelProfile_profileOnLowDigits h' j') 1 hE).2.2, D.m_log (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => profileInnerProduct p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [profileOnLowDigits, h₁, h₂, ite_true, profileInnerProduct]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [profileOnLowDigits, h₁.not_gt]

theorem exists_opp (D : Digits W) (hE : Unif E) :
    ∃ Ξ', Fil.Opp (ResidueFiltrationSum W n E) Ξ' ∧ ∀ y ∈ WindowJets.digitCone D E, Fil.Keeps (ResidueFiltrationSum W n E) Ξ' y := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨opp, -, -, keeps, -⟩ := xi_opp (D := D) hE hB
  refine ⟨_, opp, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact keeps γ hγ

omit [W.IsDense] in
theorem low_mem {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (j : ℕ) : low D n γ j E ∈ WindowJets.digitCone D E :=
  ⟨_, isBoundedBorelProfile_profileOnLowDigits h j, rfl⟩

section One
variable (h : JetTheory.Par p η l) (L : Levels D η l)
include h
theorem near_jet (hj : j ≤ n) (hE : Unif E) : Near (ResidueFiltrationSum W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).read_up h hj).2.2.2.2.2 E hE
theorem nrm_jet (hj : j ≤ n) (hE : Unif E) : nrm ((L.G j).up n E) ^ 2 = j * wd η :=
  (L.good j).nrm_sq h (WindowStep.unif_red hj hE)
theorem inner_jet_nonneg₂ (hj : j ≤ n) (hE : Unif E) {u : W.M.F} (hu : Fix E u) : 0 ≤ ip ((L.G j).up n E) u :=
  inner_nonneg_of_le_self ((L.good j).read_up h hj).1 ((L.good j).read_up h hj).2.1 hE (hu.inPlus hE.1)
theorem le_inner_jet (hj : j ≤ n) (hE : Unif E) {y : UniformVariablePoint W n} (hy : Eqv y) (le : ShiftLe ((L.G j).up n) y) :
    j * wd η ≤ ip ((L.G j).up n E) (y E) := by
  obtain ⟨isNormalPoint₂, -, leF, -⟩ := (L.good j).read_up h hj
  have := norm_sq_sub_le_inner (ϱ := 1) isNormalPoint₂ (by simpa only [one_smul] using leF) hE.1 (f := id) hE (hy.fix hE)
    (leUpToDist_iff_leShift.1 (le_iff.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, nrm_jet h L hj hE] at this
theorem sh_jet (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (WindowJets.sh_one.2 (L.le_up h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using WindowStep.lift_shift h (L.good j') hj hG' hE
end One

section Two
variable (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (L : Levels D η l) (L' : Levels D η' l')
include h h'
theorem inner_jets_le_min_mul_pip_oneA (hj : j ≤ n) (hj' : j' ≤ n) (hE : Unif E) :
    ip ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * profileInnerProduct p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨Ξ', opp, keeps⟩ := exists_opp D hE
  rw [← inner_low_eq_min_mul (D := D) h.p7 hE (isBoundedBorelProfile_windowIndicator η l) (isBoundedBorelProfile_windowIndicator η' l') hj]
  exact (near_inner_le_and_near_box opp (keeps _ (low_mem (isBoundedBorelProfile_windowIndicator η l) j)) (keeps _ (low_mem (isBoundedBorelProfile_windowIndicator η' l') j'))
    (near_jet h L hj hE) (near_jet h' L' hj' hE)).1
theorem le_inner_jet_of_window_subset (sub : win η' l' ⊆ win η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : Unif E) :
    j * wd η' ≤ ip ((L'.G j).up n E) ((L.G j').up n E) := by
  have isNormalPoint₂ := fun i (hi : i ≤ n) => WindowStep.isNormalPoint_up hi (L'.good i).isNormalPoint₂
  have top := (WindowStep.isNormalPoint_up hj' (L.good j').isNormalPoint₂).eqv
  exact le_inner_jet h' L' (hj.trans hj') hE top (ShiftLe.trans (isNormalPoint₂ j (hj.trans hj')).eqv (isNormalPoint₂ j' hj') top
    (L'.le_up h' hj hj') (WindowStep.le_up hj' (add_le h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem lo_pos (h : JetTheory.Par p η l) : 0 < lo η l := mul_pos (by linarith [h.l2]) (by linarith [h.η4])
omit [Fact p.Prime] in
theorem lo_lt_hi (h : JetTheory.Par p η l) : lo η l < hi η l := by rw [lo, hi]; nlinarith [h.η0, h.l2]
omit [Fact p.Prime] in
theorem short (h : JetTheory.Par p η l) : 5 * hi η l < 6 * lo η l := by rw [lo, hi]; nlinarith [h.η4, h.l2]
omit [Fact p.Prime] in
theorem wd_eq (h : JetTheory.Par p η l) : wd η = Real.log (hi η l) - Real.log (lo η l) := by
  have l0 : l ≠ 0 := ne_of_gt (by linarith [h.l2])
  rw [← Real.log_div ((lo_pos h).trans (lo_lt_hi h)).ne' (lo_pos h).ne', lo, hi, mul_div_mul_left _ _ l0, wd]

omit [Fact p.Prime] in
theorem windowIndicator_mul (η l η' l' μ : ℝ) : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hi η l) (hi η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ win η l <;> by_cases b : μ ∈ win η' l' <;> simp [windowIndicator, a, b, ← win.eq_1]
theorem pip_oneA_eq_zero_of_disjoint (h : min (hi η l) (hi η' l') ≤ max (lo η l) (lo η' l')) :
    profileInnerProduct p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp [profileInnerProduct, windowIndicator_mul, Set.Ioo_eq_empty h.not_gt]
theorem pip_oneA_eq_wd_of_inter (h : JetTheory.Par p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hi η'' l'' = min (hi η l) (hi η' l')) : profileInnerProduct p (windowIndicator η l) (windowIndicator η' l') = wd η'' := by
  rw [← h.integral_windowIndicator_moments.1, profileInnerProduct]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [windowIndicator_mul, ← a, ← b]
  by_cases c : μ ∈ win η'' l'' <;> simp [windowIndicator, c, ← win.eq_1]

theorem jet_add (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (h'' : JetTheory.Par p η'' l'') (L : Levels D η l)
    (L' : Levels D η' l') (L'' : Levels D η'' l'') (a : lo η' l' = lo η l) (b : hi η' l' = lo η'' l'')
    (c : hi η'' l'' = hi η l) (hj : j ≤ n) (hE : Unif E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : win η' l' ⊆ win η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (lo_lt_hi h'').le)
  have sub'' : win η'' l'' ⊆ win η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (lo_lt_hi h').le) c.le
  have h₁ := le_inner_jet_of_window_subset h h' L L' sub' le_rfl hj hE
  have h₂ := le_inner_jet_of_window_subset h h'' L L'' sub'' le_rfl hj hE
  have h₃ := inner_jets_le_min_mul_pip_oneA h' h'' L' L'' hj hj hE
  rw [pip_oneA_eq_zero_of_disjoint ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := coneInner_box_superadditive ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : wd η = wd η' + wd η'' := by rw [wd_eq h, wd_eq h', wd_eq h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq, nrm_box_sq, nrm_jet h L hj hE, nrm_jet h' L' hj hE, nrm_jet h'' L'' hj hE, add]
  rw [coneInner_comm] at h₁ h₂
  linarith

variable (D) in
theorem exists_part (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ hi η l) : ∃ η' l', JetTheory.Par p η' l' ∧ lo η' l' = a ∧ hi η' l' = b ∧ Nonempty (Levels D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_hi h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := exists_window₂ h.p7 (h₁.trans ha) hab (hb.trans h₂) (by linarith [short h])
  exact ⟨η', l', h', e₁, e₂, exists_levels h'⟩

def Below (L' : Levels D η' l') (L : Levels D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : NameSampleSpace → ZMod (p ^ n)⦄, Unif E → ∀ ⦃u : W.M.F⦄, Fix E u →
    ip u ((L'.G j).up n E) ≤ ip u ((L.G j).up n E)

theorem below_of_cut (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (h'' : JetTheory.Par p η'' l'') (L : Levels D η l)
    (L' : Levels D η' l') (L'' : Levels D η'' l'') (a : lo η' l' = lo η l) (b : hi η' l' = lo η'' l'')
    (c : hi η'' l'' = hi η l) : Below L' L ∧ Below L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [jet_add h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (coneInner_box_superadditive _ _ _)
  · exact le_add_of_nonneg_right (coneInner_comm u _ ▸ inner_jet_nonneg₂ h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (coneInner_comm u _ ▸ inner_jet_nonneg₂ h' L' hj hE hu)

theorem exists_right (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) (L : Levels D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < hi η l) :
    ∃ η' l', JetTheory.Par p η' l' ∧ lo η' l' = a ∧ hi η' l' = hi η l ∧ ∃ L' : Levels D η' l', Below L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_part D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_part D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (below_of_cut h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem exists_left (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) (L : Levels D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ hi η l) :
    ∃ η' l', JetTheory.Par p η' l' ∧ lo η' l' = lo η l ∧ hi η' l' = b ∧ ∃ L' : Levels D η' l', Below L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_part D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_part D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (below_of_cut h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem le_inner_jets (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (hI : win η l ⊆ WindowInterval p) (L : Levels D η l)
    (L' : Levels D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : Unif E) :
    j * profileInnerProduct p (windowIndicator η l) (windowIndicator η' l') ≤ ip ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (WindowStep.isNormalPoint_up hj' (L'.good j').isNormalPoint₂).eqv.fix hE
  rcases le_or_gt (min (hi η l) (hi η' l')) (max (lo η l) (lo η' l')) with dis | lt
  · rw [pip_oneA_eq_zero_of_disjoint dis, mul_zero]
    exact inner_jet_nonneg₂ h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, bel₁⟩ := exists_right h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : win η₁ l₁ ⊆ WindowInterval p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, bel₂⟩ := exists_left h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : win η₂ l₂ ⊆ win η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [pip_oneA_eq_wd_of_inter h₂ (a₂.trans a₁) b₂, coneInner_comm]
  exact ((le_inner_jet_of_window_subset h' h₂ L' L₂ sub hj hj' hE).trans_eq (coneInner_comm _ _)).trans
    ((bel₂ (hj.trans hj') hE fix).trans (bel₁ (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem profileInner_symm (γ γ' : ℝ → ℝ≥0) : profileInnerProduct p γ γ' = profileInnerProduct p γ' γ := by simp only [profileInnerProduct, mul_comm]

theorem inner_jets (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (hI : win η l ⊆ WindowInterval p) (hI' : win η' l' ⊆ WindowInterval p)
    (L : Levels D η l) (L' : Levels D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Unif E) :
    ip ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * profileInnerProduct p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (inner_jets_le_min_mul_pip_oneA h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact le_inner_jets h h' hI L L' le hj' hE
  · rw [min_eq_right le, profileInner_symm, coneInner_comm]
    exact le_inner_jets h' h hI' L' L le hj hE

end AbcFoundations.WittJets.StepJets
