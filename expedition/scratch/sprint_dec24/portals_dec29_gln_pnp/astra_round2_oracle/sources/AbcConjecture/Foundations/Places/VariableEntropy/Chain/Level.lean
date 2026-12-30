module

public import AbcConjecture.Foundations.Places.VariableEntropy.Chain.EntropyProfile
public import AbcConjecture.Foundations.Places.VariableEntropy.Chain.Reading

@[expose] public section

open Set
noncomputable section
namespace AbcFoundations.LeveledPartitionPartyLevels
open LeveledPartitionParty
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : LeveledPartitionParty N} {Y Y' : Var N}

def entropyProfile (I : Finset N) (x : LeveledPartitionParty N) (t : ℝ) : ℝ := ent I (x.read I t)

theorem level_eq_profileQuantile (x : LeveledPartitionParty N) (I : Finset N) : x.level I = profileQuantile (entropyProfile I x) := rfl

theorem profile (h : x.IsOn I) : Profile (ent I (fine I)) (entropyProfile I x) where
  anti _ _ st := ent_anti I (read_mono h st)
  left t := (h.left t).imp fun _ near => ⟨near.1, fun s hs => by rw [entropyProfile, entropyProfile, LeveledPartitionParty.read, near.2 s hs, LeveledPartitionParty.read]⟩
  low := h.low.imp fun a ha t ht => by
    rw [entropyProfile, LeveledPartitionParty.read, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [entropyProfile, LeveledPartitionParty.read, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, ent_top]

theorem integral_congr {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (ent I (fine I)), u r = v r) :
    ∫ r in (0 : ℝ)..ent I (fine I), u r = ∫ r in (0 : ℝ)..ent I (fine I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (ent_nonneg _ _)] at hr))

section Levels
variable {r : ℝ}

theorem level_scale (x : LeveledPartitionParty N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scale ξ).level I r = ξ * x.level I r := by
  rw [LeveledPartitionParty.level, LeveledPartitionParty.level, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem level_lift (h : x.IsOn I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (ent I (fine I))) :
    (x.lift ϱ I).level I r = ϱ + x.level I r :=
  profileQuantile_eq (e := entropyProfile I (x.lift ϱ I)) fun t => by
    rw [entropyProfile, read_lift, ← sub_le_iff_le_add', level_eq_profileQuantile, (profile h).le_profileQuantile_iff hr, entropyProfile]

theorem level_of_drop {a : ℝ} (h : ∀ t, x.read I t = if t ≤ a then fine I else ⊤)
    (hr : r ∈ Ioc 0 (ent I (fine I))) : x.level I r = a :=
  profileQuantile_eq (e := entropyProfile I x) fun t => by
    rw [entropyProfile, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [ent_top]; exact hr.1.not_ge) ht

theorem level_F (h : Y.IsVariableOn I) (hr : r ∈ Ioc 0 (ent I (fine I))) :
    (F Y).level I r = if r ≤ ent I Y then 1 else 0 :=
  profileQuantile_eq (e := entropyProfile I (F Y)) fun t => by
    rw [entropyProfile, read_F h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [ent_top]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [ent_top]; exact hr.1.not_ge) ‹_›

theorem level_move {g : Equiv.Perm (Omega N)} (hg : Renaming g I) : (x.move g).level I = x.level I := by
  funext r
  simp only [LeveledPartitionParty.level, read_move hg, (hg.ent_move (read_on x I _)).2]

end Levels

theorem entropyInner_zero_right (x : LeveledPartitionParty N) : entropyInner I x zero = 0 := by
  rw [entropyInner, integral_congr (v := fun _ => 0) fun r hr => by rw [level_of_drop read_zero hr, mul_zero],
    intervalIntegral.integral_zero]

theorem entropyInner_F (h : Y.IsVariableOn I) (le : Y ≤ Y') : entropyInner I (F Y) (F Y') = ent I Y' := by
  have h' : Y'.IsVariableOn I := h.trans le
  have val : ∀ r ∈ Ioc 0 (ent I (fine I)), (F Y).level I r * (F Y').level I r =
      indicator {r | r ≤ ent I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [level_F h hr, level_F h' hr, indicator_apply]
    by_cases hr' : r ≤ ent I Y'
    · simp [hr', hr'.trans (ent_anti I le)]
    · simp [hr']
  rw [entropyInner, integral_congr val, intervalIntegral.integral_indicator ⟨ent_nonneg _ _, ent_anti I h'⟩]
  simp

theorem prof_add_of_disjoint (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') (t : ℝ) :
    entropyProfile (I ∪ I') (x.add x') t = entropyProfile I x t + entropyProfile I' x' t := by
  rw [entropyProfile, read_add h h' hd, ent_inf_of_disjoint hd (read_on _ _ _) (read_on _ _ _), entropyProfile, entropyProfile]

theorem entropyInner_add_self (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    entropyInner (I ∪ I') (x.add x') (x.add x') = entropyInner I x x + entropyInner I' x' x' :=
  (profile h).integral_sq_add (profile h') (profile (h.add h' hd)) (prof_add_of_disjoint h h' hd)

theorem read_le_of_oneChain (h : x.IsOn I) (h' : x'.IsOn I) (hd : Disjoint I D) (hc : OneChain (I ∪ D) x x')
    (hD : ent D (fine D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.read I s ≤ x'.read I t := by
  have comp := hc.2.2 s t
  rw [read_union h hd, read_union h' hd, read_zero, read_zero, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact le_of_inf_fine_le (read_on _ _ _) (read_on _ _ _) hd le
  · have top : ⊤ ≤ fine D := le_of_inf_fine_le le_top le_rfl hd.symm
      (inf_le_right.trans ((read_on x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, ent_top]) hD

theorem oneChain_symm (h : OneChain I x x') : OneChain I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem entropyInner_union (h : x.IsOn I) (h' : x'.IsOn I) (hd : Disjoint I D) (hc : OneChain (I ∪ D) x x') :
    entropyInner (I ∪ D) x x' = entropyInner I x x' := by
  have zero_on : (zero : LeveledPartitionParty N).IsOn D := isOn_zero
  have more : ∀ {y : LeveledPartitionParty N}, y.IsOn I → ∀ t, entropyProfile (I ∪ D) y t = entropyProfile I y t + entropyProfile D zero t := fun hy t => by
    rw [← prof_add_of_disjoint hy zero_on hd, add_zero']
  have drop : ∀ t, entropyProfile D (zero : LeveledPartitionParty N) t = if t ≤ 0 then ent D (fine D) else 0 := fun t => by
    rw [entropyProfile, read_zero, apply_ite (ent D), ent_top]
  rw [← add_zero (entropyInner I x x'), ← entropyInner_zero_right (I := D) zero]
  refine (Profile.integral_add (profile h) (profile h') (profile zero_on) (profile zero_on) (profile hc.1)
    (profile hc.2.1) fun s t => ?_ :)
  have pos := ent_nonneg D (fine D)
  rw [more h, more h', drop, drop]
  by_cases hD : ent D (fine D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : entropyProfile I x' t ≤ entropyProfile I x s := ent_anti I (read_le_of_oneChain h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : entropyProfile I x s ≤ entropyProfile I x' t := ent_anti I (read_le_of_oneChain h' h hd (oneChain_symm hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem entropyInner_of_subset (h : x.IsOn I) (h' : x'.IsOn I) (le : I ⊆ I') (hc : OneChain I' x x') :
    entropyInner I' x x' = entropyInner I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact entropyInner_union h h' Finset.disjoint_sdiff hc

theorem oneChain_self (h : x.IsOn I) : OneChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => read_mono h st) fun ts => read_mono h ts⟩

theorem eq_zero_of_entropyInner_self (h : x.IsOn I) (h₀ : entropyInner I x x = 0) : x = zero := by
  obtain ⟨above, below⟩ := (profile h).eq_of_integral_sq_eq_zero h₀
  funext t
  rw [Supp.zero_apply]
  split_ifs with ht
  · rw [h.neg t ht, ← ent_eq_imp (Y := fine I) le_rfl (read_on x I t) (below t ht).ge, fine_inf_off]
  · rw [← read_pos h (not_le.1 ht)]
    exact ent_eq_imp (read_on x I t) le_top ((above t (not_le.1 ht)).trans (ent_top I).symm).le

end AbcFoundations.LeveledPartitionPartyLevels
