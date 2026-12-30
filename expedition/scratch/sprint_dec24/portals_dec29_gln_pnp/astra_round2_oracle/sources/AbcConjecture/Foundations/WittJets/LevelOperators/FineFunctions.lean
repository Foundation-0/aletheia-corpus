module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
import AbcConjecture.Foundations.WittJets.LevelOperators.FineMesh.Lucas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory FineAux
variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{0} K} {X : Type} [MeasurableSpace X]

def Per {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem Per.apply_red {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Per p D f) (a : ℝ) : f (red p D a) = f a :=
  periodic_red hf a

def Lvl.IsFinePeriodic (N : Lvl M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, IsSimp f → Per p D f → Shifts (N.fn f) y y (c / (p : ℝ) ^ D)

namespace Lvl.IsFinePeriodic
variable {N N' : Lvl M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem of_keeps (h : N.Keeps y) : N.IsFinePeriodic p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact Shifts.of_stab fun a => stab_fn (h a) f
theorem mono (h : N.IsFinePeriodic p D c y) (hc : c ≤ c') : N.IsFinePeriodic p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem neg (h : N.IsFinePeriodic p D c y) : N.neg.IsFinePeriodic p D c y := fun f hf hp => by
  rw [neg_fn]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.IsFinePeriodic p D c y) (h' : N.IsFinePeriodic p D c' y') : N.IsFinePeriodic p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem near (h : N.IsFinePeriodic p D c y) (h' : Near y y' (c' / (p : ℝ) ^ D)) : N.IsFinePeriodic p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).near_left h'.symm).near_right h').mono (le_of_eq (by ring))
theorem unit (h : N.IsFinePeriodic p D c y) {u : (End M)ˣ} (hu : N.CommutesWithLevel₂ u.1) : N.IsFinePeriodic p D c (ofUnit u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem map_iff {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) : (N.map h).IsFinePeriodic p D c (homFiltration h y) ↔ N.IsFinePeriodic p D c y := by
  simp only [Lvl.IsFinePeriodic, ← homEnd_fn, shifts_homFiltration]
theorem cancel (hy : N'.Keeps y) (h₁ : N'.Keeps N.up) (h₂ : N'.Keeps N.dn) (h : N.IsFinePeriodic p D c (y ⊞₂ N'.up)) :
    N.IsFinePeriodic p D c y :=
  fun f hf hp => (h f hf hp).cancel N'.opp hy hy (com_iff_stab_up_step_and_dn_step.1 (com_fn_of_keeps h₁ h₂ f)).2
end Lvl.IsFinePeriodic

section Cell
variable {C : CellAlg X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : IsL2 C h₁) (H₂ : IsL2 C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem IsL2.add : IsL2 C (h₁ + h₂) := ⟨H₁.meas.add H₂.meas, H₁.mem.add H₂.mem⟩
include H₁ in
theorem IsL2.mul (a : ℝ) : IsL2 C fun x => a * h₁ x := ⟨H₁.meas.const_mul a, H₁.mem.const_mul a⟩
theorem shifts_biperiodic (F₁ : (cellLevel H₁).IsFinePeriodic p D c y) (F₂ : (cellLevel H₂).IsFinePeriodic p D c' y) {φ : ℝ × ℝ → K} (hφ : IsSimp φ)
    (p₁ : ∀ b, Per p D fun a => φ (a, b)) (p₂ : ∀ a, Per p D fun b => φ (a, b)) :
    Shifts (cfn C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (IsSimp f ∧ Per p D f) ∧ (IsSimp g ∧ Per p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : IsSimp (1 : ℝ → K) ∧ Per p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, IsSimp f ∧ Per p D f → IsSimp g ∧ Per p D g → IsSimp (f * g) ∧ Per p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      IsSimp (T.indicator (1 : ℝ → K) ∘ red p D) ∧ Per p D (T.indicator (1 : ℝ → K) ∘ red p D) :=
    fun T hT => ⟨(IsSimp.indicator hT).comp (measurable_red p D),
      fun a => congrArg (T.indicator 1) (red_periodic p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (red p D (h₁ x), red p D (h₂ x)) :=
    funext fun x => (((p₁ _).apply_red _).trans ((p₂ _).apply_red _)).symm
  rw [e]
  refine shifts_of_span (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.meas).map₂ (hg.1.comp H₂.meas) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [cellCalculus_mul (hf.1.comp H₁.meas) (hg.1.comp H₂.meas), ← cellLevel_fn H₁ hf.1, ← cellLevel_fn H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (spanSets S)) (measurable_of_mem fun T hT => ?_)
      (measurable_of_mem fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem fp_add (F₁ : (cellLevel H₁).IsFinePeriodic p D c y) (F₂ : (cellLevel H₂).IsFinePeriodic p D c' y) : (cellLevel (H₁.add H₂)).IsFinePeriodic p D (c + c') y := by
  intro f hf hp
  rw [cellLevel_fn _ hf]
  have hφ : IsSimp fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, Per p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, Per p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := shifts_biperiodic H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem near_tor_add (hp : p ≠ 0) (F₁ : (cellLevel H₁).IsFinePeriodic p D c y) (F₂ : (cellLevel H₂).IsFinePeriodic p D c' y) (t : Kˣ) :
    Near (ofUnit ((cellLevel (H₁.add H₂)).tor p D t) • y) (ofUnit ((cellLevel H₁).tor p D t * (cellLevel H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (flr p D (q.1 + q.2) - flr p D q.1 - flr p D q.2)
  have hψ : IsSimp ψ := (IsSimp.of_int ((((measurable_meshFloor p D).comp measurable_add).sub
    ((measurable_meshFloor p D).comp measurable_fst)).sub ((measurable_meshFloor p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, Per p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, meshFloor_add_inv_pow hq, meshFloor_add_inv_pow hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, Per p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, meshFloor_add_inv_pow hq, meshFloor_add_inv_pow hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => shifts_biperiodic H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : IsSimp fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.meas.prodMk H₂.meas)
  have tor : IsSimp fun a => (t : K) ^ flr p D a := (isSimp_meshFloor p D).map ((t : K) ^ ·)
  set T := (cellLevel H₁).tor p D t * (cellLevel H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (cellLevel (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = cfn C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [Lvl.tor_val]
    rw [cellLevel_fn _ tor, cellLevel_fn _ tor, cellLevel_fn _ tor, ← cellCalculus_mul (tor.comp H₁.meas) (tor.comp H₂.meas),
      ← cellCalculus_mul (by exact (tor.comp H₁.meas).map₂ (tor.comp H₂.meas) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine Near.smul _ (near_unit_iff.2 ?_)
  rw [units_inv_eq_cfn_inv hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem fp_of_mul (hp : p ≠ 0) (e : ℕ) (F : (cellLevel (H₁.mul ((p : ℝ) ^ e))).IsFinePeriodic p D c y) :
    (cellLevel H₁).IsFinePeriodic p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : IsSimp (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [cellLevel_fn _ hg, e₁] at h
  rw [cellLevel_fn _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem fp_of_binom (p : ℕ) [Fact p.Prime] [CharP K p] {N : Lvl M} {y : M.F}
    (h : ∀ j i : ℕ, Shifts (N.fn fun a => binomFn K (-1) (-1) i (flr p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.IsFinePeriodic p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), IsSimp (g ∘ flr p j) := fun j g => (isSimp_meshFloor p j).map g
  rw [show f = f ∘ red p D from funext fun a => (hper.apply_red a).symm]
  refine shifts_of_span (S := digitFunctions K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (digitFunctions_mul (by omega) D) ?_ ?_
    (measurable_red_digitFunctions hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = binomFn K (-1) (-1) i ∘ flr p (D + k)}
  refine (shifts_of_mem_span (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, hco⟩ := exists_binom_sum p k hg
    have e : g ∘ flr p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • binomFn K (-1) (-1) i ∘ flr p (D + k) :=
      funext fun a => by simp [hco]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def FamilyLevelFixedProperty (N : Lvl M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.IsFinePeriodic p D c (y D i)
namespace FamilyLevelFixedProperty
variable {N N' : Lvl M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem of_keeps (h : ∀ D i, N.Keeps (y D i)) : FamilyLevelFixedProperty N p y :=
  ⟨0, .of_forall fun D i => .of_keeps (h D i)⟩
theorem neg (h : FamilyLevelFixedProperty N p y) : FamilyLevelFixedProperty N.neg p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).neg
theorem box (h : FamilyLevelFixedProperty N p y) (h' : FamilyLevelFixedProperty N p y') : FamilyLevelFixedProperty N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem sim (h : FamilyLevelFixedProperty N p y) (h' : Sim p y y') : FamilyLevelFixedProperty N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).near (hD.2 i)⟩
theorem unit (h : FamilyLevelFixedProperty N p y) {u : ℕ → ι → (End M)ˣ} (hu : ∀ D i, N.CommutesWithLevel₂ (u D i).1) :
    FamilyLevelFixedProperty N p fun D i => ofUnit (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).unit (hu D i)
theorem comp (h : FamilyLevelFixedProperty N p y) (f : ℕ → ι' → ι) : FamilyLevelFixedProperty N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_cases {J : Type} [Finite J] (f : ι → J) (h : ∀ j, FamilyLevelFixedProperty N p fun D (i : {i // f i = j}) => y D i) :
    FamilyLevelFixedProperty N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end FamilyLevelFixedProperty

end AbcFoundations.WittJets
