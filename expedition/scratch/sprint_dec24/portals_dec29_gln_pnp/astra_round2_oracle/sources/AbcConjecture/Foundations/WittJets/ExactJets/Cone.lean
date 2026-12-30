module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.WittJets.ExactJets.ProfileIntegrals
public import AbcConjecture.Foundations.JetTheory.WindowJets.ProductOfCones
import AbcConjecture.Foundations.JetTheory.GradedStructure.DigitChart
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import AbcConjecture.Foundations.JetTheory.LiftCone.Frame

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W}

def rest (D : Digits W) (n : ℕ) : UniformVariablePoint W n := digitSum D n fun _ => 1 - oneI p

open AbcFoundations.JetTheory.GradedStructure in
private theorem mass_up [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) {x : W.M.F}
    (hx : Fix (red p j ∘ E) x) : ip (FZ W E) x = ip (FZ W (red p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.exists_is
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := unif_pair_iff.1 (unif_pair_digits_sdiff hE (Finset.range_subset_range.2 hj))
  have fix : Fix (digitsAtPlaces p (Finset.range j) E) x :=
    hx.mono (funOf_digits_of_forall fun _ _ e => (red_eq_red hj).2 (by simpa using e))
  rw [← hB.top, split.ends.1, h₁.top, h₂.top, box_comm,
    inner_box_eq_of_indep ind.symm (inInvariantPolarCone_variableFiltration u'.1) (fix_varFiltration u'.1) (fix_varFiltration u.1) fix, ← varFiltration_reduction_eq_low_digits hj]

namespace Sys
variable (S : Sys D)

def gens (n : ℕ) (E : NameSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, IsWindowProfile p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = rest D n E ∨ x = FZ W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : UniformVariablePoint W n := fun E =>
  S.Z (lam • oneI p - γ) n E ⊞₂ lam • rest D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : NameSampleSpace → ZMod (p ^ n)} {lam : ℝ≥0}

theorem G_self (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => red_self _)
theorem G_up (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := WindowStep.up_up h h' _
theorem G_zero (hγ : IsWindowProfile p γ) (hE : Unif E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (WindowStep.unif_red n.zero_le hE)
theorem isNormalPoint_exactJet (hγ : IsWindowProfile p γ) (hj : j ≤ n) : IsNormalPoint (S.G γ n j) := WindowStep.isNormalPoint_up hj (S.isNormalPoint₂ γ j hγ)
theorem G_fix (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) : Fix (red p j ∘ E) (S.G γ n j E) :=
  (S.isNormalPoint₂ γ j hγ).eqv.fix (WindowStep.unif_red hj hE)
theorem G_unit (hγ : IsWindowProfile p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : Unif E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := WindowStep.unit_up hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem G_near (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) :
    Near (ResidueFiltrationSum W n E) (S.G γ n j E) (digitSum D n (fun i => if i < j then γ else 0) E) := by
  have low := WindowStep.unif_red hj hE
  rw [← digitSum_up hj (fun _ => hγ.1) hE]
  exact near_up hj hE (S.G_fix hγ hj hE) ((isNormalPoint_digitSum fun _ => hγ.1).eqv.fix low) (S.near γ j _ hγ low)
theorem G_mass (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) : ip (FZ W E) (S.G γ n j E) = j * profileLogIntegral p γ :=
  (mass_up hj hE (S.G_fix hγ hj hE)).trans (S.mass γ j _ hγ (WindowStep.unif_red hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isBoundedBorelProfile_low (hγ : IsWindowProfile p γ) (j i : ℕ) : IsBoundedBorelProfile p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, WindowJets.isBoundedBorelProfile_zero]
omit [W.IsDense] in
private theorem isBoundedBorelProfile_off : IsBoundedBorelProfile p (1 - oneI p) := WindowJets.isBoundedBorelProfile_one.sub (profile_oneI (p := p)).1.1
omit [W.IsDense] in
private theorem mul_off (hγ : IsWindowProfile p γ) (μ : ℝ) : (γ μ * (1 - oneI p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ WindowInterval p
  · simp [oneI, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem indicator_add_one_sub_indicator : oneI p + (1 - oneI p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ WindowInterval p <;> simp [oneI, hμ]
omit [W.IsDense] in
private theorem le_top (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • oneI p := fun μ => by
  by_cases hμ : μ ∈ WindowInterval p
  · simpa [oneI, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem profile_co (hγ : IsWindowProfile p γ) (lam : ℝ≥0) : IsWindowProfile p (lam • oneI p - γ) := (profile_oneI.smul lam).sub hγ.1.1

theorem isNormalPoint_rest (n : ℕ) : IsNormalPoint (rest D n) := isNormalPoint_digitSum fun _ => isBoundedBorelProfile_off

include S in
private theorem inner_digitSum_low_eq_sum (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedBorelProfile p (δ i)) :
    ip (digitSum D n (low γ j) E) (digitSum D n δ E) = ∑ i ∈ Finset.range j, profileInnerProduct p γ (δ i) := by
  rw [(digitSum_add (isBoundedBorelProfile_low hγ j) hδ 1 hE).2.2, D.m_log (by have := S.p7; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), profileInnerProduct]
include S in
private theorem inner_digitSum_low_low (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hj : j ≤ n) (hE : Unif E) :
    ip (digitSum D n (low γ j) E) (digitSum D n (low γ' j') E) = (min j j' : ℕ) * profileInnerProduct p γ γ' := by
  rw [S.inner_digitSum_low_eq_sum hγ hj hE (isBoundedBorelProfile_low hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, profileInnerProduct],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem inner_digitSum_low_rest (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) :
    ip (digitSum D n (low γ j) E) (rest D n E) = 0 := by
  rw [rest, S.inner_digitSum_low_eq_sum hγ hj hE fun _ => isBoundedBorelProfile_off]
  simp only [profileInnerProduct, mul_off hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem inner_digitSum_low_eq_profileLogIntegral (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) :
    ip (digitSum D n (low γ j) E) (FZ W E) = j * profileLogIntegral p γ := by
  rw [← digitSum_one (D := D) hE, S.inner_digitSum_low_eq_sum hγ hj hE fun _ => WindowJets.isBoundedBorelProfile_one]
  simp [profileInnerProduct, profileLogIntegral]

private inductive Gen (S : Sys D) (n : ℕ) (E : NameSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jet {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsWindowProfile p γ) (hj : j ≤ n) : Gen S n E (S.G γ n j E) (digitSum D n (low γ j) E)
  | rest : Gen S n E (rest D n E) (rest D n E)
  | top : Gen S n E (FZ W E) (FZ W E)

omit [W.IsDense] in
private theorem cone_iff {x : W.M.F} : Cone (S.gens n E) x ↔ ∃ y, Span (Gen S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.jet hγ hj)⟩, ⟨_, .gen .rest⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | jet hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | rest => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem G_le_level (hγ : IsWindowProfile p γ) (hj : j ≤ j') (hj' : j' ≤ n) : ShiftLe (S.G γ n j) (S.G γ n j') :=
  WindowJets.sh_one.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem Gen.fix {S : Sys D} (hE : Unif E) {x y : W.M.F} (h : Gen S n E x y) : Fix E x := by
  cases h with
  | jet hγ hj => exact (S.isNormalPoint_exactJet hγ hj).eqv.fix hE
  | rest => exact (isNormalPoint_rest n).eqv.fix hE
  | top => exact fix_varFiltration hE.1

private theorem ge_jet (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hE : Unif E) {x y : W.M.F} (hx : Gen S n E x y) :
    ip (digitSum D n (low γ j) E) y ≤ ip (S.G γ n j E) x := by
  have fix := hx.fix hE
  cases hx with
  | jet hγ' hj' => exact ((S.inner_digitSum_low_low hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | rest =>
    exact (S.inner_digitSum_low_rest hγ hj hE).trans_le (inner_nonneg_of_le_self (S.isNormalPoint_exactJet hγ hj) (S.G_le_level hγ le_rfl hj) hE (fix.inPlus hE.1))
  | top => rw [S.inner_digitSum_low_eq_profileLogIntegral hγ hj hE, coneInner_comm, S.G_mass hγ hj hE]

private theorem gen_ge (hE : Unif E) {x y x' y' : W.M.F} (hx : Gen S n E x y) (hx' : Gen S n E x' y') :
    ip y y' ≤ ip x x' := by
  cases hx with
  | jet hγ hj => exact S.ge_jet hγ hj hE hx'
  | rest =>
    cases hx' with
    | jet hγ hj => rw [coneInner_comm, coneInner_comm (rest D n E)]; exact S.ge_jet hγ hj hE .rest
    | rest => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | jet hγ hj => rw [coneInner_comm, coneInner_comm (FZ W E)]; exact S.ge_jet hγ hj hE .top
    | rest => exact le_rfl
    | top => exact le_rfl

private theorem exists_gens (hE : Unif E) : ∃ Ξ', Gens (ResidueFiltrationSum W n E) Ξ' (WindowJets.digitCone D E) (Gen S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_is
  obtain ⟨opp, -, -, keeps, -⟩ := xi_opp (D := D) hE hB
  refine ⟨XiOpp W n B E, opp, WindowJets.flat_digitCone hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.gen_ge hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact keeps γ hγ
  · cases hx with
    | jet hγ hj => exact ⟨_, isBoundedBorelProfile_low hγ _, rfl⟩
    | rest => exact ⟨_, fun _ => isBoundedBorelProfile_off, rfl⟩
    | top => exact ⟨_, fun _ => WindowJets.isBoundedBorelProfile_one, (digitSum_one hE).symm⟩
  · cases hx with
    | jet hγ hj => exact S.G_near hγ hj hE
    | rest => exact Near.refl _ _
    | top => exact Near.refl _ _

theorem flat_gens (hE : Unif E) : FlatCone {x | Cone (S.gens n E) x} ∧
    ∀ x, Cone (S.gens n E) x → InInvariantPolarCone x ∧ Fix E x := by
  obtain ⟨_, G⟩ := S.exists_gens hE
  simp only [S.cone_iff]
  refine ⟨G.flatCone_span, fun x ⟨y, hx⟩ => ⟨?_, hx.mem_cone (cone_fix E).1 fun _ _ h => h.fix hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.span_mem hx
  simpa using ((G.span_near hx).dig hE (by have := S.p7; omega) hγ).1 0

theorem G_add (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hj : j ≤ n) (hE : Unif E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.exists_gens hE
  refine G.span_unique (.gen (.jet (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (digitSum_add (isBoundedBorelProfile_low hγ j) (isBoundedBorelProfile_low hγ' j) 1 hE).1]
  exact .box (.gen (.jet hγ hj)) (.gen (.jet hγ' hj))
theorem G_smul (hγ : IsWindowProfile p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : Unif E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.exists_gens hE
  refine G.span_unique (.gen (.jet (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    WindowJets.digitSum_smul hE (isBoundedBorelProfile_low hγ j)]
  exact .smul c (.gen (.jet hγ hj))
omit [W.IsDense] in
private theorem G_mem (hγ : IsWindowProfile p γ) (hj : j ≤ n) : Cone (S.gens n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem G_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, IsWindowProfile p (f i)) (hj : j ≤ n) (hE : Unif E) :
    S.G (∑ i ∈ s, f i) n j E = finsetBoxSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.G_smul IsWindowProfile.zero 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsWindowProfile p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert (S.flat_gens hE).1 ha fun i hi => S.G_mem (hf i hi) hj, Finset.sum_insert ha,
      S.G_add (hf a (Finset.mem_insert_self a s)) (IsWindowProfile.sum hs) hj hE, ih hs]
theorem top_box_rest (hE : Unif E) : S.G (oneI p) n n E ⊞₂ rest D n E = FZ W E := by
  obtain ⟨_, G⟩ := S.exists_gens hE
  refine G.span_unique ?_ (.gen .top)
  have formal : digitSum D n (low (oneI p) n) E ⊞₂ rest D n E = FZ W E := by
    rw [rest, ← (digitSum_add (isBoundedBorelProfile_low profile_oneI n) (fun _ => isBoundedBorelProfile_off) 1 hE).1, ← digitSum_one (D := D) hE]
    exact WindowJets.digitSum_congr (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, indicator_add_one_sub_indicator]) E
  rw [← formal]
  exact .box (.gen (.jet profile_oneI le_rfl)) (.gen .rest)

private theorem le_box {x y y' z : UniformVariablePoint W n} (hx : IsNormalPoint x) (hy : Eqv y) (hy' : Eqv y') (h : ShiftLe x y)
    (hz : ∀ E, Unif E → y E ⊞₂ y' E = z E) : ShiftLe x z :=
  le_iff.2 (leUpToDist_iff_leShift.2 fun E hE => hz E hE ▸ LeShift.box hx (hy.fix hE) (hy'.fix hE) (leUpToDist_iff_leShift.1 (le_iff.1 h) E hE))

theorem G_le (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    ShiftLe (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.sub hγ.1.1
  refine le_box (S.isNormalPoint_exactJet hγ (hj.trans hj')) (S.isNormalPoint_exactJet hγ hj').eqv (S.isNormalPoint_exactJet diff hj').eqv (S.G_le_level hγ hj hj')
    fun E hE => ?_
  rw [← S.G_add hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem smul_top_box_rest (lam : ℝ≥0) (hE : Unif E) :
    S.G (lam • oneI p) n n E ⊞₂ lam • rest D n E = lam • FZ W E := by
  rw [S.G_smul profile_oneI lam le_rfl hE, ← smul_box, S.top_box_rest hE]

theorem G_le_F (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : ShiftLe (S.G γ n j) fun E => lam • FZ W E :=
  le_box (S.isNormalPoint_exactJet hγ hj) (S.isNormalPoint_exactJet (profile_oneI.smul lam) le_rfl).eqv ((isNormalPoint_rest n).eqv.smul lam)
    (S.G_le hγ (profile_oneI.smul lam) (le_top hγ le) hj le_rfl) fun _ => S.smul_top_box_rest lam

private theorem co_mem (hγ : IsWindowProfile p γ) (lam : ℝ≥0) : Cone (S.gens n E) (S.co γ lam n E) := by
  rw [co, ← S.G_self]
  exact (S.G_mem (profile_co hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem isNormalPoint_co (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (n : ℕ) : IsNormalPoint (S.co γ lam n) :=
  ⟨(S.isNormalPoint₂ _ n (profile_co hγ lam)).eqv.box ((isNormalPoint_rest n).eqv.smul lam),
    fun _ hE => ((S.flat_gens hE).2 _ (S.co_mem hγ lam)).1⟩
theorem box_co (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) (hE : Unif E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • FZ W E := by
  rw [co, ← S.G_self, ← (S.flat_gens hE).1.assoc (S.G_mem hγ le_rfl) (S.G_mem (profile_co hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.G_add hγ (profile_co hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (le_top hγ le), S.smul_top_box_rest lam hE]
theorem inner_jet_complement (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : Unif E) :
    ip (S.G γ n j E) (S.co γ lam n E) = j * (lam * profileLogIntegral p γ - profileInnerProduct p γ γ) := by
  have add := (S.flat_gens hE).1.add _ (S.G_mem hγ le_rfl) _ (S.co_mem hγ lam) _ (S.G_mem hγ hj)
  rw [S.box_co hγ le hE, coneInner_smul_right, coneInner_comm, S.G_mass hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem exists_many {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif fun ω α => E α ω) : ∃ ℒ : Set W.M.F, FlatCone ℒ ∧ (∀ α x, Cone (S.gens n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, InInvariantPolarCone x ∧ Fix (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.gens n (E α)) x → Cone (S.gens n (E α')) x' → ip x x' = 0 := by
  obtain ⟨unif, ind⟩ := unif_pi_iff.1 hE
  have one := fun α => S.flat_gens (unif α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := exists_prodCone ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    N_var (unif_pair_iff.1 (WindowJets.unif_two hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end Sys
end AbcFoundations.WittJets
