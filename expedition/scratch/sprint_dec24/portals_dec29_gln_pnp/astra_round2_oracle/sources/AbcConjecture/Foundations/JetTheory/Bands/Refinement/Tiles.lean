module

public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I : Type} [Fintype I]

def el (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_elements₂ {S : M.Sub Unit} {w : M.W} : w ∈ el S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem le_of_elements {S T : M.Sub Unit} (h : ∀ w ∈ el S, w ∈ el T) : S ≤ T := fun x hx => h (x ()) hx
theorem elements_mono₂ {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ el S) : w ∈ el T := h hw
theorem mem_elements_top (w : M.W) : w ∈ el (⊤ : M.Sub Unit) := trivial
theorem mem_elements_bot {w : M.W} : w ∈ el (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (PP.Sub.mem_bot.1 h) (), fun h => PP.Sub.mem_bot.2 (funext fun _ => h)⟩
theorem mem_elements_inf {S T : M.Sub Unit} {w : M.W} : w ∈ el (S ⊓ T) ↔ w ∈ el S ∧ w ∈ el T := Iff.rfl
theorem mem_elements_sup {S T : M.Sub Unit} {w : M.W} : w ∈ el (S ⊔ T) ↔ ∃ u ∈ el S, ∃ v ∈ el T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, hv, e⟩ => PP.Sub.mem_sup.2 ⟨_, hu, _, hv, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, hv, e⟩ := PP.Sub.mem_sup.1 h
  exact ⟨u (), hu, v (), hv, congrFun e ()⟩
theorem el_finsetSup_le_of_forall_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, el (A j) ≤ T) : el (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => el S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [mem_elements_bot.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_elements_sup.1 hw
    exact T.add_mem (hS hu) (hS' hv)
theorem tensorDirectSum_unit (S : M.Sub Unit) : directSumSub (fun _ : Unit => S) = S :=
  PP.Sub.ext fun x => (mem_directSumSub _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_elements_mapEnd_top {u : M.toPP.defEnd} (hu : u * u = u) {w : M.W} :
    w ∈ el (PP.Sub.mapEnd u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure Tiles (M : FiniteLengthSystem.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toPP.defEnd
  idem : ∀ k, pr k * pr k = pr k
  orth : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace Tiles
variable (F : Tiles M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toPP.defEnd := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := PP.Sub.mapEnd (F.P A) ⊤

theorem P_mul (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.orth k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem P_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem P_empty : F.P ∅ = 0 := by simp [P]
theorem P_add_compl (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sum_P_fiber {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem p_p (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.P_mul A B)) w
theorem p_univ (w : M.W) : F.p Set.univ w = w := by rw [p, P_univ]; rfl
theorem p_empty (w : M.W) : F.p ∅ w = 0 := by rw [p, P_empty]; rfl
theorem p_add_compl (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.P_add_compl A B)) w
theorem sum_p_fiber {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sum_P_fiber h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem mem_E : w ∈ el (F.E A) ↔ F.p A w = w := mem_elements_mapEnd_top (by rw [P_mul, Set.inter_self])
theorem p_mem (A : Set I) (w : M.W) : F.p A w ∈ el (F.E A) := by rw [mem_E, p_p, Set.inter_self]
variable {F}
theorem p_congr (hw : w ∈ el (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.mem_E.1 hw, p_p, p_p]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem p_eq_zero (hw : w ∈ el (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (p_congr hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.p_empty w)
theorem p_eq_self (hw : w ∈ el (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (p_congr hw fun k hk => iff_of_true (h k hk) hk).trans (F.mem_E.1 hw)
theorem E_mono (h : A ⊆ B) : F.E A ≤ F.E B := le_of_elements fun _ hw => F.mem_E.2 (p_eq_self hw h)
theorem p_mem_of (hw : w ∈ el (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ el (F.E C) := by
  rw [← F.mem_E.1 hw, p_p]
  exact elements_mono₂ (E_mono fun _ hl => h _ hl.2 hl.1) (F.p_mem _ w)
theorem mem_E_of_p_eq_zero (hw : w ∈ el (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ el (F.E C) := by
  have e := F.p_add_compl Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, p_univ] at e
  exact e ▸ p_mem_of hw h
variable (F)
theorem E_univ : F.E Set.univ = ⊤ := top_unique (le_of_elements fun w _ => F.mem_E.2 (F.p_univ w))
theorem E_empty : F.E ∅ = ⊥ := bot_unique (le_of_elements fun w hw => mem_elements_bot.2 ((F.mem_E.1 hw).symm.trans (F.p_empty w)))
theorem E_inter (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (E_mono Set.inter_subset_left) (E_mono Set.inter_subset_right))
    (le_of_elements fun w hw => by rw [mem_E, ← p_p, F.mem_E.1 hw.2, F.mem_E.1 hw.1])
theorem E_union (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_elements fun w hw => ?_)
    (sup_le (E_mono Set.subset_union_left) (E_mono Set.subset_union_right))
  refine mem_elements_sup.2 ⟨_, p_mem_of hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, p_mem_of hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [p_add_compl, p_univ]
theorem E_eq_top (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, E_univ]
theorem E_eq_bot (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, E_empty]
theorem isCompl_E (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← E_inter, Set.inter_compl_self, E_empty]),
    codisjoint_iff.2 (by rw [← E_union, Set.union_compl_self, E_univ])⟩
theorem splits_E (A B : Set I) : Splits (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [Splits, ← E_inter, ← E_inter, ← E_union, Set.inter_union_compl]
theorem val_E_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [E_union]
  linarith [ValLat.modular (F.E A) (F.E B), RkLat.val_nonneg (F.E A ⊓ F.E B)]
theorem val_E_inter_compl (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := ValLat.modular (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← E_union, ← E_inter, F.E_eq_bot (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), RkLat.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem E_le {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le_of_elements fun w hw => ?_
  rw [← F.mem_E.1 hw, ← F.sum_p_fiber id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact elements_mono₂ ((E_mono fun l hl => hl.2).trans (h k hk)) (F.p_mem _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), p_empty]
    exact Submodule.zero_mem _

def Rep (c : HarderNarasimhan.Cells M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem isFil_level {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsFil fun a : ℝ => F.E {k | a ≤ f k} := by
  refine IsFil.of_bounded (fun a b h => E_mono fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.E_eq_top fun k => ?_⟩
    ⟨R + 1, F.E_eq_bot fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem intLab_level {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsIntegerLabel (F.isFil_level hf).fil R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.E_eq_top fun k => ?_, F.E_eq_bot fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem exists_rep {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : HarderNarasimhan.Cells M, c.R = R ∧ F.Rep c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.isFil_level hf').fil, R, ?_, F.intLab_level hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine Fil.ext (funext fun a => ?_)
  rw [((F.intLab_level hf).box (F.intLab_level hf')).1, (F.intLab_level hf).box_step (F.intLab_level hf'),
    Fil.zero_step]
  simp only [IsFil.fil_step, ← E_inter]
  split_ifs with ha
  · refine top_unique (F.E_univ ▸ F.E_le fun k _ => le_iSup_of_le (f k) (E_mono ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.E_eq_bot fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem exists_bound (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem exists_rep' (f : I → ℤ) : ∃ c : HarderNarasimhan.Cells M, F.Rep c f :=
  (exists_bound f).elim fun _ h => (F.exists_rep h).imp fun _ => And.right
end Tiles
end AbcFoundations.JetTheory.Refine
