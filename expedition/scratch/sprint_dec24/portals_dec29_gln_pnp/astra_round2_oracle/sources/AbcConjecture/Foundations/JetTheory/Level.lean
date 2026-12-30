module

public import AbcConjecture.Foundations.JetTheory.BandLawByMoments
public import AbcConjecture.Foundations.JetTheory.CutAndMeetMaps
import AbcConjecture.Foundations.JetTheory.GradedStructure.DigitChart

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

abbrev UniformVariablePoint (W : ResData p) (j : ℕ) : Type := (NameSampleSpace → ZMod (p ^ j)) → W.M.F
def ResidueFiltrationSum (W : ResData p) (j : ℕ) : UniformVariablePoint W j := fun E => finsetBoxSum (Finset.range j) fun i => FZ W (red p i ∘ E)
def XiOpp (W : ResData p) (j : ℕ) (B : Blk) : UniformVariablePoint W j := fun E =>
  finsetBoxSum (Finset.range j) fun i => FZ W (fun ω => (E ω).val / p ^ i) ⊞₂ B.neg W
def digitSum (D : Digits W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : UniformVariablePoint W j := fun E =>
  finsetBoxSum (Finset.range j) fun i => D.band (γ i) (dig p i ∘ E)
abbrev UniformVariablePoint.up {j : ℕ} (n : ℕ) (x : UniformVariablePoint W j) : UniformVariablePoint W n := fun E => x (red p j ∘ E)
def fOf {j : ℕ} (G : UniformVariablePoint W j) : UniformVariablePoint W (j + 1) := fun L => FZ W (dig p 0 ∘ L) ⊞₂ G (hiD p j ∘ L)
variable (D : Digits W) (η l : ℝ)
def LevelAuxiliaryPoint (j : ℕ) : UniformVariablePoint W j := digitSum D j fun _ => windowIndicator η l
def LevelPoint₆ (j : ℕ) : UniformVariablePoint W j := digitSum D j fun _ => 1 - windowIndicator η l
def LiftedLevelPoint (j : ℕ) : UniformVariablePoint W (j + 1) := fun L => LevelPoint₆ D η l j (hiD p j ∘ L)
def levelDigitProfile (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ * windowIndicator η l else 0
def dg (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : UniformVariablePoint W (j + 1) := digitSum D (j + 1) (levelDigitProfile η l j ϱ γ)

structure Good (j : ℕ) (G : UniformVariablePoint W j) : Prop where
  isNormalPoint₂ : IsNormalPoint G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, Unif E → G (fun ω => β * E ω) = G E
  flat : ShiftLe G G
  near : ∀ E, Unif E → Near (ResidueFiltrationSum W j E) (G E) (LevelAuxiliaryPoint D η l j E)
  mass : ∀ E, Unif E → ip (FZ W E) (G E) = j * wd η
  le_f : ShiftLe (G.up (j + 1)) (fOf G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open GradedStructure
private theorem range_sub {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem fix_digit_band {j i : ℕ} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedBorelProfile p γ) : Fix (dig p i ∘ E) (D.band γ (dig p i ∘ E)) := (D.eqv γ hγ).fix (uniform_digit hE hi)
omit [W.IsDense] in
private theorem fix_Xi {j : ℕ} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : Fix E (ResidueFiltrationSum W j E) :=
  (cone_fix E).1.finsetBoxSum₂ fun _ _ => (fix_varFiltration (hE.1.comp _)).mono (funOf_comp _ E)

theorem xi_opp {j : ℕ} {B : Blk} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) (hB : B.GeneratesBlock E) :
    Fil.Opp (ResidueFiltrationSum W j E) (XiOpp W j B E) ∧ (InInvariantPolarCone (ResidueFiltrationSum W j E) ∧ Fix E (ResidueFiltrationSum W j E)) ∧
      (InInvariantPolarCone (XiOpp W j B E) ∧ B.LivesOnBlock (XiOpp W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedBorelProfile p (γ i)) → Fil.Keeps (ResidueFiltrationSum W j E) (XiOpp W j B E) (digitSum D j γ E)) ∧
      ∀ y, B.Off W y → Fil.Keeps (ResidueFiltrationSum W j E) (XiOpp W j B E) y := by
  have gr := fun i (hi : i ∈ Finset.range j) => exists_grading_digits (W := W) hE hB (range_sub hi)
    (varFiltration_reduction_eq_low_digits (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.neg W) (varFiltration_div_eq_high_digits (Finset.mem_range.1 hi).le))
  obtain ⟨opp, inN, inN', keeps⟩ := boxSum_grading (Finset.range j) (fun i hi => (gr i hi).1)
    (fun i hi k hk => by
      obtain ⟨opp, -, -, digit, neg, -⟩ := gr i hi
      have mem := fun s => FZ_digits_mem_cone hE (s := s) (isCone_par opp) fun a ha => digit a ha _ (fix_varFiltration (hE.1.comp _))
      rw [varFiltration_reduction_eq_low_digits (Finset.mem_range.1 hk).le, varFiltration_div_eq_high_digits (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range_sub hk), Par.box opp (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (gr i hi).2.1) fun i hi => (gr i hi).2.2.1
  have opp' : Fil.Opp (ResidueFiltrationSum W j E) (XiOpp W j B E) := opp
  refine ⟨opp, ⟨inN, fix_Xi hE⟩, ⟨inN', (cone_on B).1.finsetBoxSum₂ fun i _ => (cone_on B).1.box _ ?_ _ B.on_top.2⟩,
    fun γ hγ => (opp'.keeps_iff _).2 (keeps _ fun i hi => ?_),
    fun y hy => (opp'.keeps_iff _).2 (keeps _ fun i hi => (gr i hi).2.2.2.2.2 y hy)⟩
  · have fn := funOf_comp (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((fix_varFiltration (hE.1.funOf fn)).mono fn).on hB.ge
  · exact (isCone_par (gr i hi).1).finsetBoxSum₂ fun a ha => (gr i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (fix_digit_band hE (Finset.mem_range.1 ha) (hγ a))
theorem eqv_Xi (j : ℕ) : Eqv (ResidueFiltrationSum W j) := fun g E hE => by
  rw [ResidueFiltrationSum, renaming_smul_finsetBoxSum]
  exact boxSum_congr₂ fun i _ => smul_varFiltration g (hE.1.comp _)

private theorem uniform_digit_highDigits {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    Unif (dig p 0 ∘ L) ∧ Unif (hiD p j ∘ L) ∧ Indep (dig p 0 ∘ L) (hiD p j ∘ L) :=
  unif_pair_iff.1 (unif_bij hL (bijective_digit_hiD j))
private theorem digit_comp_hiD {j : ℕ} (i : ℕ) (L : NameSampleSpace → ZMod (p ^ (j + 1))) :
    dig p i ∘ hiD p j ∘ L = dig p (i + 1) ∘ L := funext fun _ => digit_hiD i j _
omit [W.IsDense] in
private theorem varFiltration_reduction_succ {i j : ℕ} (hi : i ≤ j) {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    FZ W (red p (i + 1) ∘ L) = FZ W (dig p 0 ∘ L) ⊞₂ FZ W (red p i ∘ hiD p j ∘ L) := by
  rw [← (varFiltration_pair ((uniform_digit_highDigits hL).2.2.mono (fun _ _ e => e) (funOf_comp _ _))).1]
  refine varFiltration_congr (fun _ _ e => (red_eq_red (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, digit_hiD] using (red_eq_red hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (red_eq_red (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((red_eq_red hi).2 fun a ha => by
      simpa only [Function.comp, digit_hiD] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem varFiltration_eq_digit_box_highDigits {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    FZ W L = FZ W (dig p 0 ∘ L) ⊞₂ FZ W (hiD p j ∘ L) := by
  simpa only [Function.comp_def, red_self] using varFiltration_reduction_succ (W := W) le_rfl hL

theorem xi_succ {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    ResidueFiltrationSum W (j + 1) L = (j : ℝ≥0) • FZ W (dig p 0 ∘ L) ⊞₂ ResidueFiltrationSum W j (hiD p j ∘ L) ∧
    ResidueFiltrationSum W (j + 1) L = ResidueFiltrationSum W j (red p j ∘ L) ⊞₂ FZ W (red p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := exists_flat_digits (W := W) hL
  have low : ∀ i < j + 1, FZ W (red p i ∘ L) ∈ 𝒦 := fun i hi =>
    varFiltration_reduction_eq_low_digits (W := W) (E := L) hi.le ▸ FZ_digits_mem_cone hL (isCone flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, FZ W (red p i ∘ hiD p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [varFiltration_reduction_eq_low_digits (Finset.mem_range.1 hi).le]
    exact FZ_digits_mem_cone (uniform_digit_highDigits hL).2.1 (isCone flat)
      (fun a ha => digit_comp_hiD a L ▸ digit (a + 1) (by omega)) (range_sub hi)
  constructor
  · rw [ResidueFiltrationSum, boxSum_range_succ_shift flat low, varFiltration_reduction_eq_low_digits (Nat.zero_le _), Finset.range_zero, FZ_digits_empty, zero_box,
      boxSum_congr₂ fun i hi => varFiltration_reduction_succ (Finset.mem_range.1 hi).le hL,
      boxSum_box_distrib flat (fun _ _ => digit 0 (by omega)) high, boxSum_const₂ flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [ResidueFiltrationSum, boxSum_range_succ flat low]
    refine congrArg (· ⊞₂ _) (boxSum_congr₂ fun i hi => congrArg _ (funext fun ω => ?_))
    exact (red_red (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem exists_flat_bands (D : Digits W) {j : ℕ} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) :
    ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ (∀ γ, IsBoundedBorelProfile p γ → ∀ i < j, D.band γ (dig p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, InInvariantPolarCone x :=
  let ⟨𝒦, flat, mem, inN, _⟩ := D.flat (unif_digits hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (inN x hx).1⟩

theorem isNormalPoint_digitSum {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedBorelProfile p (γ i)) : IsNormalPoint (digitSum D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [digitSum, renaming_smul_finsetBoxSum]
    exact boxSum_congr₂ fun i hi => D.eqv _ (h i) g _ (uniform_digit hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, inN⟩ := exists_flat_bands D hE
    exact inN _ ((isCone flat).finsetBoxSum₂ fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem digitSum_add {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedBorelProfile p (γ i)) (h' : ∀ i, IsBoundedBorelProfile p (γ' i)) (c : ℝ≥0)
    {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : digitSum D j (γ + γ') E = digitSum D j γ E ⊞₂ digitSum D j γ' E ∧
      digitSum D j (c • γ) E = c • digitSum D j γ E ∧
      ip (digitSum D j γ E) (digitSum D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_bands D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => uniform_digit hE (Finset.mem_range.1 hi)
  unfold digitSum
  refine ⟨?_, ?_, ?_⟩
  · rw [← boxSum_box_distrib flat m m']
    exact boxSum_congr₂ fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [smul_boxSum₂]
    exact boxSum_congr₂ fun i hi => D.smul (h i) (u i hi) c
  · rw [inner_boxF_eq_sum flat ((isCone flat).finsetBoxSum₂ m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coneInner_comm, inner_boxF_eq_sum flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, coneInner_comm, D.inner_band_eq_integral (h i) (h' i) (u i hi)]
    intro k hk hki
    exact N_var (indep_digit_of_ne hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.isNormalPoint₂ (h' i)).inN _ (u i hi)) ((D.eqv _ (h' i)).fix (u i hi)) ((D.eqv _ (h k)).fix (u k hk))
theorem digitSum_one {j : ℕ} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : digitSum D j (fun _ => 1) E = FZ W E := by
  obtain ⟨𝒦, flat, digit⟩ := exists_flat_digits (W := W) hE
  rw [FZ_eq_FZ_digits_range, FZ_digits_eq_boxF hE flat digit subset_rfl]
  exact boxSum_congr₂ fun i hi => D.one _ (uniform_digit hE (Finset.mem_range.1 hi))
theorem digitSum_up {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) {E : NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif E) : (digitSum D j γ).up n E = digitSum D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_bands D hE
  unfold UniformVariablePoint.up digitSum
  beta_reduce
  rw [boxSum_range_of_zero flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.zero (uniform_digit hE hi')]]
  refine boxSum_congr₂ fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => digit_red (Finset.mem_range.1 hi) h _)
private theorem digitSum_succ {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) {L : NameSampleSpace → ZMod (p ^ (j + 1))}
    (hL : Unif L) : digitSum D (j + 1) γ L =
      D.band (γ 0) (dig p 0 ∘ L) ⊞₂ digitSum D j (fun i => γ (i + 1)) (hiD p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_bands D hL
  unfold digitSum
  simp only [digit_comp_hiD]
  exact boxSum_range_succ_shift flat fun i hi => mem _ (hγ i) i hi
theorem near_up {j n : ℕ} (h : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) {x x' : W.M.F}
    (hx : Fix (red p j ∘ E) x) (hx' : Fix (red p j ∘ E) x') (hn : Near (ResidueFiltrationSum W j (red p j ∘ E)) x x') :
    Near (ResidueFiltrationSum W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, red_self] using hn
  | succ n h ih =>
    have hE' : Unif (red p n ∘ E) := hE.comp (balanced_red n.le_succ)
    have e : red p j ∘ E = red p j ∘ red p n ∘ E := funext fun ω => (red_red h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := exists_is hE'
    have keeps : ∀ {y : W.M.F}, Fix (red p n ∘ E) y → Fil.Keeps (B.top W) (B.neg W) y := fun hy =>
      Blk.keeps_on (hy.on hB.ge)
    rw [(xi_succ hE).2, ← hB.top]
    exact near_box_end (ih hE' hx hx' hn) B.opp B.opp (keeps (hx.mono (funOf_comp _ _))) (keeps (fix_Xi hE'))
      (keeps (hx'.mono (funOf_comp _ _))) (keeps (fix_Xi hE'))
theorem Near.dig {j : ℕ} {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) {x : W.M.F} (h : Near (ResidueFiltrationSum W j E) x (digitSum D j γ E)) :
    (∀ t : ℝ≥0, InInvariantPolarCone (x ⊞₂ t • ResidueFiltrationSum W j E)) ∧ HasSubGaussianMoments x := by
  obtain ⟨B, hB⟩ := exists_is hE
  obtain ⟨opp, n, n', keeps, -⟩ := xi_opp (D := D) hE hB
  refine ⟨Near.inN opp (keeps γ hγ) h ((isNormalPoint_digitSum hγ).inN E hE) fun q hq => ?_, ?_⟩
  · exact (N'_inv opp ⟨n.1, n.2.onFin hE.1⟩ ⟨n'.1, n'.2.onFin⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_bands D hE
    have sub := D.subGaussian hp (unif_digits hE) (fun i => γ i) fun i => hγ i
    rw [← boxSum_range_eq_univ_fin flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [HasSubGaussianMoments, h.law.1, h.law.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem windowIndicator_eq_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ win η l <;> simp [windowIndicator, h]
private theorem isBoundedBorelProfile_one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
private theorem isBoundedBorelProfile_compl (η l : ℝ) : IsBoundedBorelProfile p (1 - windowIndicator η l) := isBoundedBorelProfile_one.sub (isBoundedBorelProfile_windowIndicator (p := p) η l).1
private theorem windowIndicator_add_compl (η l : ℝ) : windowIndicator η l + (1 - windowIndicator η l) = 1 :=
  funext fun μ => by rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]
theorem isBoundedBorelProfile_levelDigitProfile {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedBorelProfile p γ) (i : ℕ) : IsBoundedBorelProfile p (levelDigitProfile η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, IsBoundedBorelProfile p γ → IsBoundedBorelProfile p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, IsBoundedBorelProfile.const 0]
  exact ((ite _ ((isBoundedBorelProfile_windowIndicator η l).smul ϱ)).add (ite _ (hγ.mul (isBoundedBorelProfile_compl η l)))).add
    (ite _ (hγ.mul (isBoundedBorelProfile_windowIndicator η l)))
private theorem integrable_profile₂ (D : Digits W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.m_mass
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_mul (D : Digits W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_profile₂ D (hγ.mul hγ')
private theorem sum_levelDigitProfile (j : ℕ) (ϱ ϱ' : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (levelDigitProfile η l j ϱ γ i μ * levelDigitProfile η l j ϱ' γ' i μ : ℝ) =
      ϱ * ϱ' * (j * windowIndicator η l μ) + γ μ * γ' μ := by
  rcases windowIndicator_eq_zero_or_one η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [levelDigitProfile, ite_apply, h, hi]]
    simp [levelDigitProfile, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * ϱ' : ℝ)) fun i hi => by
      simp [levelDigitProfile, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [levelDigitProfile, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem Par.three (h : Par p η l) : 3 ≤ p := le_trans (by norm_num) h.p7
theorem inner_digitPoint₂ (h : Par p η l) {j : ℕ} {ϱ ϱ' : ℝ≥0} {γ γ'} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
    {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) : ip (dg D η l j ϱ γ L) (dg D η l j ϱ' γ' L) =
      ϱ * ϱ' * (j * wd η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure₂ p := by
  rw [dg, dg, (digitSum_add (isBoundedBorelProfile_levelDigitProfile hγ) (isBoundedBorelProfile_levelDigitProfile hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    integrable_mul D (isBoundedBorelProfile_levelDigitProfile hγ i) (isBoundedBorelProfile_levelDigitProfile hγ' i)]
  simp only [sum_levelDigitProfile]
  rw [integral_add (((integrable_profile₂ D (isBoundedBorelProfile_windowIndicator η l)).const_mul _).const_mul _) (integrable_mul D hγ hγ'),
    integral_const_mul, integral_const_mul, D.m_log h.three, h.integral_windowIndicator_moments.1]

section YC
variable {j : ℕ} {E : NameSampleSpace → ZMod (p ^ j)}
private theorem isNormalPoint_Yd : IsNormalPoint (LevelAuxiliaryPoint D η l j) := isNormalPoint_digitSum fun _ => isBoundedBorelProfile_windowIndicator η l
private theorem isNormalPoint_Cd : IsNormalPoint (LevelPoint₆ D η l j) := isNormalPoint_digitSum fun _ => isBoundedBorelProfile_compl η l
private theorem Yd_box_Cd_eq_FZ (hE : Unif E) : LevelAuxiliaryPoint D η l j E ⊞₂ LevelPoint₆ D η l j E = FZ W E := by
  rw [← digitSum_one (D := D) hE, ← windowIndicator_add_compl η l]
  exact (digitSum_add (fun _ => isBoundedBorelProfile_windowIndicator η l) (fun _ => isBoundedBorelProfile_compl η l) 0 hE).1.symm
private theorem inner_Yd_Cd_eq_zero (hE : Unif E) : ip (LevelAuxiliaryPoint D η l j E) (LevelPoint₆ D η l j E) = 0 := by
  rw [LevelAuxiliaryPoint, LevelPoint₆, (digitSum_add (fun _ => isBoundedBorelProfile_windowIndicator η l) (fun _ => isBoundedBorelProfile_compl η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]
private theorem norm_levelAuxiliaryPoint_sq (h : Par p η l) (hE : Unif E) : nrm (LevelAuxiliaryPoint D η l j E) ^ 2 = j * wd η := by
  have sq : ∀ μ, (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := fun μ => by
    rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]
  rw [← coneInner_self, LevelAuxiliaryPoint, (digitSum_add (fun _ => isBoundedBorelProfile_windowIndicator η l) (fun _ => isBoundedBorelProfile_windowIndicator η l) 0 hE).2.2]
  simp [sq, D.m_log h.three, h.integral_windowIndicator_moments.1]
private theorem inner_levelPoint_eq_norm_sq (hE : Unif E) : ip (FZ W E) (LevelPoint₆ D η l j E) = nrm (LevelPoint₆ D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => isBoundedBorelProfile_compl (p := p) η l
  rw [← coneInner_self, ← digitSum_one (D := D) hE, LevelPoint₆, (digitSum_add (fun _ => isBoundedBorelProfile_one) compl 0 hE).2.2,
    (digitSum_add compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]
end YC

section F
variable {j : ℕ} {A A' : UniformVariablePoint W j}
private theorem isNormalPoint_fOf (hA : IsNormalPoint A) : IsNormalPoint (fOf A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits hL
  · rw [fOf, g_box, smul_varFiltration g e.1, hA.eqv g _ L₁]
    rfl
  · exact (N_box_var ind (inInvariantPolarCone_variableFiltration e.1) (fix_varFiltration e.1) (hA.eqv.fix L₁)).2 (hA.inN _ L₁)
omit [W.IsDense] in
private theorem fOf_up {n : ℕ} (h : j ≤ n) (A : UniformVariablePoint W j) : (fOf A).up (n + 1) = fOf (A.up n) := funext fun L => by
  have e₁ : dig p 0 ∘ red p (j + 1) ∘ L = dig p 0 ∘ L := funext fun ω => digit_red (by omega) (by omega) _
  have e₂ : hiD p j ∘ red p (j + 1) ∘ L = red p j ∘ hiD p n ∘ L := funext fun ω => (red_hiD' h _).symm
  simp only [UniformVariablePoint.up, fOf, e₁, e₂]
private theorem split_pair {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L')) {x y : W.M.F}
    (hx : Fix (hiD p j ∘ L) x) (hy : Fix (hiD p j ∘ L') y) :
    (FZ W (dig p 0 ∘ L) ⊞₂ x) ⊞₂ (FZ W (dig p 0 ∘ L') ⊞₂ y) = FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    Unif (pair (hiD p j ∘ L) (hiD p j ∘ L')) ∧
    Indep (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) (pair (hiD p j ∘ L) (hiD p j ∘ L')) := by
  have all : Unif (pair (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) (pair (hiD p j ∘ L) (hiD p j ∘ L'))) :=
    (unif_bij hL ((bijective_digit_hiD j).prodMap (bijective_digit_hiD j))).comp
      (balanced_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := unif_pair_iff.1 all
  obtain ⟨e, e', ind'⟩ := unif_pair_iff.1 low
  have hx := hx.mono (funOf_fst _ (hiD p j ∘ L'))
  have hy := hy.mono (funOf_snd (hiD p j ∘ L) _)
  refine ⟨?_, (N_cancel_var ind (inInvariantPolarCone_variableFiltration low.1) (fix_varFiltration low.1) hx hy).2, high, ind⟩
  rw [(varFiltration_pair ind').1]
  exact (N_prod_var ind (inInvariantPolarCone_variableFiltration e.1) (inInvariantPolarCone_variableFiltration e'.1) ((varFiltration_pair (W := W) ind').1 ▸ inInvariantPolarCone_variableFiltration low.1)
    ((fix_varFiltration e.1).mono (funOf_fst _ _)) ((fix_varFiltration e'.1).mono (funOf_snd _ _)) hx hy).2.2
private theorem fOf_le (hA : Eqv A) (hF : ShiftLe A (FZ W)) (hA' : Eqv A') (h : ShiftLe A A') : ShiftLe (fOf A) (fOf A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := hiD_add (p := p) j
  have hS := unif_add hL
  have high := fun {M : NameSampleSpace → ZMod (p ^ (j + 1))} (hM : Unif (pair M L')) =>
    unif_pair_iff.1 (unif_pair_map hM (balanced_hiD j) (balanced_hiD j))
  have fix' := hA'.fix (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := split_pair hS (hA.fix (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := split_pair hL (hA.fix (high hL).1) fix'
  have sum := (unif_pair_iff.1 (unif_add u)).1
  have fn : FunOf (fun ω => (hiD p j ∘ L) ω + (hiD p j ∘ L') ω) (pair (hiD p j ∘ L) (hiD p j ∘ L')) :=
    funOf_comp (fun c : _ × _ => c.1 + c.2) _
  have low : FZ W (pair (dig p 0 ∘ fun ω => L ω + L' ω) (dig p 0 ∘ L')) = FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) := by
    refine varFiltration_congr (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, digit_zero_add] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := FZ_box_translate_of_le hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [fOf, fOf, fOf, s₁, s₂, t₁, low, ← h _ _ u, (N_cancel_var ind (inInvariantPolarCone_variableFiltration loc) (fix_varFiltration loc)
    ((hA.fix sum).mono fn) (fix'.mono (funOf_snd _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem good_zero (h : Par p η l) : Good D η l 0 fun _ => 0 where
  isNormalPoint₂ := ⟨fun g _ _ => g_zero g, fun _ _ => inInvariantPolarCone_zero⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  near _ _ := near_of_eq (t := 0) (congrArg (· ⊞₂ _) (boxSum_empty _).symm)
  mass _ _ := by simp
  le_f _ _ _ := rfl
namespace Good
variable (h : Par p η l) {j : ℕ} {G : UniformVariablePoint W j} (hG : Good D η l j G)
include h hG
theorem nrm_sq {E} (hE : Unif E) : nrm (G E) ^ 2 = j * wd η := by rw [(hG.near E hE).law.2.1, norm_levelAuxiliaryPoint_sq h hE]
theorem compl {E} (hE : Unif E) : G E ⊞₂ LevelPoint₆ D η l j E = FZ W E ∧ ip (G E) (LevelPoint₆ D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_is hE
  obtain ⟨opp, -, -, keeps, -⟩ := xi_opp (D := D) hE hB
  have le := inner_le_inner_add_dRay_mul_norm (x := G E) opp (keeps _ fun _ => isBoundedBorelProfile_windowIndicator η l) (keeps _ fun _ => isBoundedBorelProfile_compl η l)
  change ip (G E) (LevelPoint₆ D η l j E) ≤ ip (LevelAuxiliaryPoint D η l j E) (LevelPoint₆ D η l j E) + dRay _ _ (LevelAuxiliaryPoint D η l j E) * _ at le
  rw [hG.near E hE, zero_mul, add_zero, inner_Yd_Cd_eq_zero hE] at le
  have top := nrm_box_sq (LevelAuxiliaryPoint D η l j E) (LevelPoint₆ D η l j E)
  rw [Yd_box_Cd_eq_FZ hE, inner_Yd_Cd_eq_zero hE, norm_levelAuxiliaryPoint_sq h hE] at top
  have sq := dist_sq_eq (FZ W E) (G E ⊞₂ LevelPoint₆ D η l j E)
  rw [mass_add hE (hG.isNormalPoint₂.eqv.fix hE) (isNormalPoint_Cd.eqv.fix hE), nrm_box_sq, hG.nrm_sq h hE, hG.mass E hE, inner_levelPoint_eq_norm_sq hE,
    top] at sq
  have nonneg := sq_nonneg (dist (FZ W E) (G E ⊞₂ LevelPoint₆ D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem le_F : ShiftLe G (FZ W) :=
  le_congr (le_box hG.isNormalPoint₂ hG.isNormalPoint₂.eqv isNormalPoint_Cd.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.compl h hE).1
theorem read_up {n : ℕ} (hn : j ≤ n) : IsNormalPoint (G.up n) ∧ ShiftLe (G.up n) (G.up n) ∧ ShiftLe (G.up n) (FZ W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, Unif E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, Unif E → ip (FZ W E) (G.up n E) = j * wd η) ∧
    ∀ E, Unif E → Near (ResidueFiltrationSum W n E) (G.up n E) (digitSum D n (fun i => if i < j then windowIndicator η l else 0) E) := by
  have low := fun {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) => hE.comp (balanced_red hn)
  refine ⟨isNormalPoint_comp_balanced hG.isNormalPoint₂ (balanced_red hn), le_comp hG.flat (balanced_red hn) (red_add hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := unif_pair_iff.1 hE
    have := FZ_box_translate_of_le hG.isNormalPoint₂.eqv (hG.le_F h) (low u) (ind.mono (funOf_comp _ _) fun _ _ e => e) (red p j)
    rw [box_comm, box_comm (G.up n E)]
    simpa only [UniformVariablePoint.up, Function.comp_def, red_add hn] using this
  · obtain ⟨β', hβ⟩ := isUnit_red hn β.isUnit
    simpa only [UniformVariablePoint.up, Function.comp_def, red_mul hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := exists_is hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := unif_pair_iff.1 (unif_pair_digits_sdiff hE (Finset.range_subset_range.2 hn))
    have fix : Fix (digitsAtPlaces p (Finset.range j) E) (G.up n E) := (hG.isNormalPoint₂.eqv.fix (low hE)).mono
      (funOf_digits_of_forall fun _ _ e => (red_eq_red hn).2 (by simpa using e))
    rw [← hB.top, split.ends.1, h₁.top, h₂.top, box_comm, inner_box_eq_of_indep ind.symm (inInvariantPolarCone_variableFiltration u'.1) (fix_varFiltration u'.1)
      (fix_varFiltration u.1) fix, ← varFiltration_reduction_eq_low_digits hn, hG.mass _ (low hE)]
  · rw [← digitSum_up hn (fun _ => isBoundedBorelProfile_windowIndicator η l) hE]
    exact near_up hn hE (hG.isNormalPoint₂.eqv.fix (low hE)) (isNormalPoint_Yd.eqv.fix (low hE)) (hG.near _ (low hE))
theorem f_normalPoint : IsNormalPoint (fOf G) := isNormalPoint_fOf hG.isNormalPoint₂
theorem f_compl {L} (hL : Unif L) : fOf G L ⊞₂ LiftedLevelPoint D η l j L = FZ W L := by
  obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits hL
  rw [fOf, LiftedLevelPoint, ← (N_cancel_var ind (inInvariantPolarCone_variableFiltration e.1) (fix_varFiltration e.1) (hG.isNormalPoint₂.eqv.fix L₁) (isNormalPoint_Cd.eqv.fix L₁)).2,
    (hG.compl h L₁).1, varFiltration_eq_digit_box_highDigits hL]
theorem f_mass {L} (hL : Unif L) : ip (FZ W L) (fOf G L) = Real.log p + j * wd η ∧
    nrm (fOf G L) ^ 2 = Real.log p + j * wd η := by
  obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits hL
  have prod := fun {y : W.M.F} (hy : Fix (hiD p j ∘ L) y) =>
    (prod_ray ind (inInvariantPolarCone_variableFiltration e.1) (fix_varFiltration e.1) hy (hG.isNormalPoint₂.eqv.fix L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, norm_sq_varFiltration e.1, e.H, ZMod.card] at prod
  rw [varFiltration_eq_digit_box_highDigits hL, ← coneInner_self, fOf, prod (fix_varFiltration L₁.1), prod (hG.isNormalPoint₂.eqv.fix L₁), hG.mass _ L₁, coneInner_self,
    hG.nrm_sq h L₁]
  exact ⟨rfl, rfl⟩
theorem f_unit (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Unif L) : fOf G (fun ω => β * L ω) = fOf G L := by
  obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits hL
  obtain ⟨κ, hκ⟩ := hiD_mul j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := isUnit_red j.le_succ β.isUnit
  obtain ⟨u, ind'⟩ := ind.symm.shear L₁ fun _ => β'.mulLeft
  have low : FZ W (dig p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = FZ W (dig p 0 ∘ L) := by
    refine varFiltration_congr (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, digit_zero_mul] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((isUnit_iff_digit_zero_ne_zero _).1 β.isUnit) e]
  have carry := FZ_box_translate_of_le hG.isNormalPoint₂.eqv (hG.le_F h) u ind' κ
  rw [fOf, fOf, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem f_flat : ShiftLe (fOf G) (fOf G) := fOf_le hG.isNormalPoint₂.eqv (hG.le_F h) hG.isNormalPoint₂.eqv hG.flat
theorem f_le_F : ShiftLe (fOf G) (FZ W) :=
  le_congr (fOf_le hG.isNormalPoint₂.eqv (hG.le_F h) equivariant_varFiltration (hG.le_F h)) (fun _ _ => rfl) fun _ hL => (varFiltration_eq_digit_box_highDigits hL).symm
theorem f_shift {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L')) :
    fOf G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = fOf G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, indL⟩ := unif_pair_iff.1 hL
  obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits u
  have high := unif_pair_map hL (balanced_hiD j) (balanced_red j.le_succ)
  obtain ⟨-, low, ind'⟩ := unif_pair_iff.1 high
  have ind₃ : Indep (dig p 0 ∘ L) (pair (hiD p j ∘ L) (red p j ∘ L')) :=
    ((indL.symm.mono (funOf_comp (red p j) L') (funOf_comp (fun x => (dig p 0 x, hiD p j x)) L)).assoc ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (N_cancel_var (y := y) ind₃ (inInvariantPolarCone_variableFiltration e.1) (fix_varFiltration e.1) hy
    ((hG.isNormalPoint₂.eqv.fix low).mono (funOf_snd _ _))).2
  have shift : fOf G (fun ω => L ω + p * L' ω) =
      FZ W (dig p 0 ∘ L) ⊞₂ G fun ω => (hiD p j ∘ L) ω + (red p j ∘ L') ω := by
    simp only [fOf, Function.comp_def, ← up_red, hiD_add_up]
  rw [shift, fOf, UniformVariablePoint.up, ← cancel ((hG.isNormalPoint₂.eqv.fix L₁).mono (funOf_fst _ _)), ← hG.flat _ _ high,
    cancel ((hG.isNormalPoint₂.eqv.fix (unif_pair_iff.1 (unif_add high)).1).mono (funOf_comp (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem isNormalPoint_Cp : IsNormalPoint (LiftedLevelPoint D η l j) := isNormalPoint_comp_balanced isNormalPoint_Cd (balanced_hiD j)
theorem inner_fOf_up_and_inner_Cp_up {L} (hL : Unif L) : ip (fOf G L) (G.up (j + 1) L) = j * wd η ∧
    ip (LiftedLevelPoint D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, InInvariantPolarCone (a • fOf G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨isNormalPoint₂, flat, le, -, mass, -⟩ := hG.read_up h j.le_succ
  have fix := (hG.f_normalPoint h).eqv.fix hL
  have fixC := (isNormalPoint_Cp (D := D) (η := η) (l := l)).eqv.fix hL
  have h₂ := norm_sq_sub_le_inner isNormalPoint₂ (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (leShift_of_le hG.le_f hL)
  rw [Function.id_comp, zero_mul, sub_zero, UniformVariablePoint.up, hG.nrm_sq h (hL.comp (balanced_red j.le_succ))] at h₂
  have h₀ := inner_nonneg_of_le_self isNormalPoint₂ flat hL (fixC.inPlus hL.1)
  have h₁ := coneInner_box_superadditive (G.up (j + 1) L) (fOf G L) (LiftedLevelPoint D η l j L)
  rw [hG.f_compl h hL, coneInner_comm _ (FZ W L), mass L hL] at h₁
  have e₁ : ip (G.up (j + 1) L) (fOf G L) = j * wd η := by linarith
  have e₂ : ip (G.up (j + 1) L) (LiftedLevelPoint D η l j L) = 0 := by linarith
  refine ⟨(coneInner_comm _ _).trans e₁, (coneInner_comm _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := exists_is hL
  obtain ⟨opp, inN, on, keeps⟩ := cmp ⟨(hG.f_normalPoint h).inN L hL, fix.on hB.ge⟩ ⟨isNormalPoint_Cp.inN L hL, fixC.on hB.ge⟩
    ((hG.f_compl h hL).trans hB.top.symm)
  have kept := (keeps _ ((isNormalPoint₂.eqv.fix hL).on hB.ge)).2 (by rw [hB.top, coneInner_comm, mass L hL, e₁, e₂, add_zero])
  rw [box_comm]
  exact (N'_shift opp ⟨(hG.f_normalPoint h).inN L hL, fix.onFin hL.1⟩ ⟨inN, on.onFin⟩ ((isNormalPoint₂.inN L hL).smul b)
    ((opp.keeps_iff _).2 (Par.smul ((opp.keeps_iff _).1 kept) b)) a).1
theorem Cp_isNormalPoint : IsNormalPoint (LiftedLevelPoint D η l j) := isNormalPoint_Cp
theorem f_near {L} (hL : Unif L) : Near (ResidueFiltrationSum W (j + 1) L) (fOf G L) (dg D η l j 1 1 L) ∧
    Near (ResidueFiltrationSum W (j + 1) L) (G.up (j + 1) L) (dg D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := uniform_digit_highDigits hL
  constructor
  · have first : levelDigitProfile η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (windowIndicator_add_compl η l)
      rcases j with _ | j <;> simp [levelDigitProfile, add_comm]
    have rest : digitSum D j (fun i => levelDigitProfile η l j 1 1 (i + 1)) (hiD p j ∘ L) = LevelAuxiliaryPoint D η l j (hiD p j ∘ L) := by
      refine boxSum_congr₂ fun i hi => congrArg (D.band · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [levelDigitProfile, hj, hj.ne]
      · simp [levelDigitProfile, ← hj]
    rw [dg, digitSum_succ (isBoundedBorelProfile_levelDigitProfile isBoundedBorelProfile_one) hL, first, rest, D.one _ e, (xi_succ hL).1]
    exact near_box ind (inInvariantPolarCone_variableFiltration e.1) (fix_varFiltration e.1) (fix_Xi L₁) (hG.isNormalPoint₂.eqv.fix L₁) (isNormalPoint_Yd.eqv.fix L₁) j
      (hG.near _ L₁)
  · have prof : levelDigitProfile η l j 1 0 = fun i => if i < j then windowIndicator η l else 0 := funext fun i => by simp [levelDigitProfile]
    rw [dg, prof]
    exact (hG.read_up h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem le_f_succ {G' : UniformVariablePoint W (j + 1)} (hG' : IsNormalPoint G') (hF : ShiftLe G' (FZ W)) (h₁ : ShiftLe (G.up (j + 1)) G')
    (h₂ : ShiftLe G' (fOf G)) : ShiftLe (G'.up (j + 2)) (fOf G') := by
  obtain ⟨isNormalPoint₂, -, le, -⟩ := hG.read_up h j.le_succ
  have up : ShiftLe (G'.up (j + 2)) ((fOf G).up (j + 2)) :=
    le_comp h₂ (balanced_red (j + 1).le_succ) (red_add (j + 1).le_succ)
  rw [fOf_up j.le_succ] at up
  exact ShiftLe.trans (hG'.eqv.comp (balanced_red (j + 1).le_succ)) (isNormalPoint_fOf isNormalPoint₂) (isNormalPoint_fOf hG').eqv up
    (fOf_le isNormalPoint₂.eqv le hG'.eqv h₁)
end Good

end AbcFoundations.JetTheory
