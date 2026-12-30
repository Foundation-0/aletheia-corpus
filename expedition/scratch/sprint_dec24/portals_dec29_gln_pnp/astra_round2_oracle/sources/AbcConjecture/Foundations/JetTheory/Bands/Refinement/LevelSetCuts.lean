module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Tiles
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I : Type} [Fintype I]

namespace Tiles
variable (F : Tiles M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def part (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def gr (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.part f Z n
def Kept (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ el Z, F.p {k | h k = m} w ∈ el Z

variable {F}
theorem Rep.step {c : HarderNarasimhan.Cells M} (hc : F.Rep c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem Rep.step' {c : HarderNarasimhan.Cells M} (hc : F.Rep c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem Rep.grSub {c : HarderNarasimhan.Cells M} (hc : F.Rep c f) (Z : M.Sub Unit) : c.grSub Unit Z = F.gr f Z := by
  refine iSup_congr fun n => ?_
  rw [tensorDirectSum_unit, tensorDirectSum_unit, tensorDirectSum_unit, hc.step, hc.step', ← Int.cast_one, ← Int.cast_add, hc.step]
  rfl
theorem Rep.eq {c c' : HarderNarasimhan.Cells M} (hc : F.Rep c f) (hc' : F.Rep c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨Fil.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), Fil.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem gr_mono (f : I → ℤ) : Monotone (F.gr f) := by
  obtain ⟨c, hc⟩ := F.exists_rep' f
  simpa only [← funext hc.grSub] using c.grSub_mono Unit
theorem val_gr (f : I → ℤ) (Z : M.Sub Unit) : val (F.gr f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_rep' f
  exact hc.grSub Z ▸ c.length_grSub Unit Z
theorem d1_gr_le (f : I → ℤ) (Y Z : M.Sub Unit) : ValLat.d1 (F.gr f Y) (F.gr f Z) ≤ ValLat.d1 Y Z :=
  ValLat.d1_map_le (F.gr_mono f) (F.val_gr f) Y Z

theorem d1_gradedFiber_le_of_agree_off {c c' : HarderNarasimhan.Cells M} (hc : F.Rep c f) (hc' : F.Rep c' g) (hB : ∀ k ∉ B, f k = g k) (X : Subbundle₂ M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : ValLat.d1 (X.subbundleGradedFiber γ c) (X.subbundleGradedFiber γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, Splits (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.splits_E Bᶜ C
  refine Subbundle₂.dist_subbundleGradedFiber_le hγ X c c' (F.isCompl_E B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← E_inter]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem d1_gr_near (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ValLat.d1 (F.gr f Z) (F.gr g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_rep' f
  obtain ⟨c', hc'⟩ := F.exists_rep' g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [Subbundle₂.subbundleGradedFiber_const one, hc.grSub, hc'.grSub] using F.d1_gradedFiber_le_of_agree_off hc hc' hB (Subbundle₂.const Z) one

variable {F}
theorem mem_part {n : ℤ} {y : M.W} :
    y ∈ el (F.part f Z n) ↔ ∃ z ∈ el Z, z ∈ el (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, hv, e⟩ := mem_elements_sup.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.mem_E.1 hy'
    rw [← h₁, ← e, map_add, p_eq_zero hv (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact p_congr hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨mem_elements_sup.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (p_mem_of hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, p_mem_of hz' fun k _ h => le_of_eq h⟩
    have := F.p_add_compl Set.univ {k | f k = n} z
    rw [Set.univ_inter, p_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem mem_gr {n : ℤ} {z : M.W} (hz : z ∈ el Z) (hz' : z ∈ el (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ el (F.gr f Z) := elements_mono₂ (le_iSup (F.part f Z) n) (mem_part.2 ⟨z, hz, hz', rfl⟩)
theorem gr_eq_sup {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.gr f Z = s.sup (F.part f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.part f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine le_of_elements fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := mem_part.1 hy
    rw [p_eq_zero hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem el_gr_le_of_leading_terms_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ el Z, z ∈ el (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : el (F.gr f Z) ≤ T := by
  rw [gr_eq_sup (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine el_finsetSup_le_of_forall_le fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := mem_part.1 hy
  exact H n z hz hz'
theorem gr_le {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ el Z, z ∈ el (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ el T) : F.gr f Z ≤ T :=
  le_of_elements fun _ hw => el_gr_le_of_leading_terms_mem H hw
theorem gr_le_of_pieces {T : M.Sub Unit} (hZ : F.Kept h Z) (H : ∀ k₀, ∀ z ∈ el Z,
    z ∈ el (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ el T) : F.gr f Z ≤ T := by
  refine gr_le fun n z hz hz' => ?_
  rw [← F.sum_p_fiber h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← p_p]
    exact H k₀ _ (hZ _ z hz) (p_mem_of hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [p_eq_zero hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem kept_gr_neg (F : Tiles M I) (f : I → ℤ) (Z : M.Sub Unit) : F.Kept f (F.gr (-f) Z) := by
  intro m w hw
  refine el_gr_le_of_leading_terms_mem (T := (el (F.gr (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [p_eq_self (F.p_mem _ z) (B := {k | f k = m}) (by tiles)]
    exact mem_gr hz hz'
  · rw [p_eq_zero (F.p_mem _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem gr_E (F : Tiles M I) (f : I → ℤ) (A : Set I) : F.gr f (F.E A) = F.E A :=
  ValLat.eq_of_le_of_val_le (gr_le fun _ _ hz _ => p_mem_of hz fun _ hk _ => hk) (F.val_gr f _).ge
theorem val_gr_inf (F : Tiles M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.gr f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_gr f (Z ⊓ _)]
  congr 1
  refine le_antisymm (le_of_elements fun w hw => ?_)
    (le_inf (F.gr_mono f inf_le_left) ((F.gr_mono f inf_le_right).trans (F.gr_E f _).le))
  rw [← F.mem_E.1 hw.2]
  refine el_gr_le_of_leading_terms_mem (T := (el (F.gr f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [p_eq_self (F.p_mem _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact mem_gr ⟨hz, elements_mono₂ (E_mono fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [p_eq_zero (F.p_mem _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem gr_congr (hZ : F.Kept h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.gr f Z = F.gr g Z := by
  refine ValLat.eq_of_le_of_val_le (gr_le_of_pieces hZ fun k₀ z hz hz' => ?_) (by rw [val_gr, val_gr])
  rw [p_congr hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact mem_gr hz (elements_mono₂ (E_mono fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem gr_gr (hY : F.Kept h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.gr g (F.gr f Y) = F.gr g Y := by
  refine (ValLat.eq_of_le_of_val_le (gr_le_of_pieces hY fun k₀ z hz hz' => ?_) (by rw [val_gr, val_gr, val_gr])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ el (F.gr f Y) :=
    mem_gr hz (elements_mono₂ (E_mono fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := mem_gr (f := g) (n := g k₀) h₁ (p_mem_of hz' fun k hk _ => hk.1)
  rwa [p_p, p_congr hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem d1_gr_gr (hY : F.Kept h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ValLat.d1 (F.gr g (F.gr f Y)) (F.gr g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← gr_gr hY ref]
  refine (F.d1_gr_le g _ _).trans (F.d1_gr_near (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end Tiles

def rise (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem rise_le (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : rise x s Z ≤ s.card * M.mass := by
  rw [rise]
  simpa using Finset.sum_le_card_nsmul s _ M.mass fun n _ => ValLat.val_mono (le_top (a := Z ⊓ x n))
theorem rise_sub_le (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    rise x s Y - rise x s Z ≤ s.card * ValLat.d1 Y Z := by
  rw [rise, rise, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (ValLat.d1 Y Z) fun n _ =>
    ((le_abs_self _).trans (ValLat.abs_val_sub_le _ _)).trans (ValLat.d1_inf_le Y Z (x n))

namespace Tiles
variable (F : Tiles M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem gr_inf_le (A : Set I) : F.gr g (Z ⊓ F.E A) ≤ F.gr g Z ⊓ F.E A :=
  le_inf (F.gr_mono g inf_le_left) ((F.gr_mono g inf_le_right).trans (F.gr_E g A).le)
theorem rise_le_gr (A : ℤ → Set I) : rise (fun n => F.E (A n)) s Z ≤ rise (fun n => F.E (A n)) s (F.gr g Z) :=
  Finset.sum_le_sum fun n _ => (F.val_gr g _).ge.trans (ValLat.val_mono (F.gr_inf_le g Z (A n)))
theorem rise_gr : rise (fun n => F.E {k | n ≤ f k}) s (F.gr f Z) = rise (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.val_gr_inf f Z n
theorem part_gr_le (n : ℤ) : (F.gr g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.gr g (F.part f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.isCompl_E {k | n < f k}
  have hU : F.gr g (S ⊓ Q) ≤ Q := (F.gr_inf_le g S _).trans inf_le_right
  have hPS : P ≤ F.gr g S := (F.gr_E g _).ge.trans (F.gr_mono g le_sup_right)
  have val_sup : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := ValLat.modular U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, RkLat.val_bot, add_zero] at this
  have e : F.gr g (S ⊓ Q) ⊔ P = F.gr g S := by
    refine ValLat.eq_of_le_of_val_le (sup_le (F.gr_mono g inf_le_left) hPS) (le_of_eq ?_)
    rw [val_sup _ hU, val_gr, val_gr, ← val_sup _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.gr g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.gr_mono g le_sup_left) hPS)
    _ = F.gr g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem d1_gr_comm (hs : ∀ k, f k ∈ s) : ValLat.d1 (F.gr f (F.gr g Z)) (F.gr g (F.gr f Z)) ≤
    2 * (rise (fun n => F.E {k | n ≤ f k}) s (F.gr g Z) - rise (fun n => F.E {k | n ≤ f k}) s Z) := by
  have hv : val (F.gr f (F.gr g Z)) = val (F.gr g (F.gr f Z)) := by simp only [val_gr]
  have h₁ := ValLat.val_sub_val (F.gr f (F.gr g Z)) (F.gr g (F.gr f Z))
  rw [ValLat.d1_eq, show ValLat.rel (F.gr g (F.gr f Z)) _ = ValLat.rel _ (F.gr g (F.gr f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [gr_eq_sup (f := f) (Z := F.gr g Z) hs, rise, rise, ← Finset.sum_sub_distrib]
  refine (ValLat.rel_finsetSup_le _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (ValLat.rel_anti_right _ ((F.part_gr_le f g Z n).trans (F.gr_mono g (le_iSup (F.part f Z) n)))).trans ?_
  refine ((ValLat.rel_inf_le _ _ _).trans (ValLat.rel_sup_le _ _ _)).trans (le_of_eq ?_)
  rw [ValLat.rel, inf_eq_right.2 (F.gr_inf_le g Z _), val_gr]
end Tiles
end AbcFoundations.JetTheory.Refine
