module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.LovaszExtension
variable {L : Type*} [RkLat L]

theorem iInf_sup_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (hv : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [RkLat.sup_iInf_of_directed hv.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, RkLat.sup_iInf_of_directed hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (hv (le_max_left c d)) (hu (le_max_right c d))

theorem iInf_finsetSup_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (iInf_sup_of_antitone (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure Levels (x : Fil L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_levels {x : Fil L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), Levels x β := by
  obtain ⟨n, β, strict, top, step⟩ := exists_chain_of_finite hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem Levels.bot {x : Fil L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : Levels x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem Levels.iSup_inf {x : Fil L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : Levels x β) (y : Fil L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem iInf_step_sub (y : Fil L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem sum_step_of_finite {x : Fil L} (hx : (range x.step).Finite) (y : Fil L) (c : ℝ) :
    (sum x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_levels hx
  rw [sum_step]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.iSup_inf]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (iInf_finsetSup_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iInf_step_sub y c (β i))

theorem sum_step_mem {S : Sublattice L} {x y : Fil L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sum x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_levels hx
  obtain ⟨a, ha⟩ := h.bot
  rw [sum_step_of_finite hx, h.iSup_inf]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem sum_comm (x y : Fil L) : sum x y = sum y x := by
  have half : ∀ (x y : Fil L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [sum_step, (half x y _).antisymm (half y x _)]

end AbcFoundations.Fil.LovaszExtension
