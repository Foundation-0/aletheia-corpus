import Mathlib
import LubellRigidity.Main

/-! Derives the statement `Arxiv.«2612.37543».strong_lubell`, as written in
google-deepmind/formal-conjectures pull request 12705, from the Init-only development. -/

namespace Arxiv.«2612.37543»

def Legal {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∅ ∉ F ∧ Finset.univ ∉ F ∧
    ¬ ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ⊂ B ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B

open LubellRigidity (Sub Frac)

variable {n : ℕ}

def toSub (A : Finset (Fin n)) : Sub n := fun i => decide (i ∈ A)
def ofSub (X : Sub n) : Finset (Fin n) := Finset.univ.filter fun i => X i = true

theorem to_of (X : Sub n) : toSub (ofSub X) = X := by
  funext i; simp [toSub, ofSub]
theorem of_to (A : Finset (Fin n)) : ofSub (toSub A) = A := by
  ext i; simp [toSub, ofSub]
theorem toSub_inj : Function.Injective (toSub (n := n)) := fun A B h => by
  rw [← of_to A, h, of_to]
theorem le_iff (A B : Finset (Fin n)) : LubellRigidity.Le (toSub A) (toSub B) ↔ A ⊆ B := by
  simp [LubellRigidity.Le, toSub, Finset.subset_iff]
theorem lt_iff (A B : Finset (Fin n)) : LubellRigidity.Lt (toSub A) (toSub B) ↔ A ⊂ B := by
  simp only [LubellRigidity.Lt, le_iff]; exact Iff.rfl
theorem card_toSub (A : Finset (Fin n)) : LubellRigidity.card (toSub A) = A.card := by
  rw [LubellRigidity.card, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp [toSub]
theorem choose_eq : ∀ a b, LubellRigidity.choose a b = a.choose b
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | a + 1, b + 1 => by
    rw [LubellRigidity.choose, choose_eq a b, choose_eq a (b + 1), Nat.choose_succ_succ]

noncomputable def fam (F : Finset (Finset (Fin n))) : List (Sub n) := F.toList.map toSub

theorem mem_fam {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} : toSub A ∈ fam F ↔ A ∈ F := by
  simp [fam, toSub_inj.eq_iff]
theorem nodup_fam (F : Finset (Finset (Fin n))) : (fam F).Nodup :=
  F.nodup_toList.map toSub_inj

theorem legal_iff (F : Finset (Finset (Fin n))) : LubellRigidity.Legal (fam F) ↔ Legal F := by
  have he : LubellRigidity.empty n = toSub ∅ := by funext i; simp [toSub, LubellRigidity.empty]
  have hf : LubellRigidity.full n = toSub Finset.univ := by funext i; simp [toSub, LubellRigidity.full]
  have hx : ∀ X, X ∈ fam F → ∃ A ∈ F, X = toSub A := by
    intro X h; simp only [fam, List.mem_map, Finset.mem_toList] at h
    obtain ⟨A, hA, e⟩ := h; exact ⟨A, hA, e.symm⟩
  unfold LubellRigidity.Legal Legal
  rw [he, hf, mem_fam, mem_fam]
  refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨A, hA, B, hB, C, hC, h⟩
    obtain ⟨A, hA, rfl⟩ := hx A hA
    obtain ⟨B, hB, rfl⟩ := hx B hB
    obtain ⟨C, hC, rfl⟩ := hx C hC
    simp only [le_iff, lt_iff] at h
    exact ⟨A, mem_fam.1 (by assumption), B, mem_fam.1 (by assumption), C, mem_fam.1 (by assumption), h⟩
  · rintro ⟨A, hA, B, hB, C, hC, h⟩
    refine ⟨_, mem_fam.2 hA, _, mem_fam.2 hB, _, mem_fam.2 hC, ?_⟩
    simpa only [le_iff, lt_iff] using h

def val (x : Frac) : ℚ := x.num / x.den

theorem val_add {x y : Frac} (hx : 0 < x.den) (hy : 0 < y.den) : val (x + y) = val x + val y := by
  have h1 : (x.den : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (y.den : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  change ((x.num * y.den + y.num * x.den : ℕ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) = _
  unfold val; push_cast; field_simp

theorem val_le {x y : Frac} (hx : 0 < x.den) (hy : 0 < y.den) : x ≤ y ↔ val x ≤ val y := by
  have h1 : (0 : ℚ) < x.den := by exact_mod_cast hx
  have h2 : (0 : ℚ) < y.den := by exact_mod_cast hy
  unfold val; rw [div_le_div_iff₀ h1 h2]
  change x.num * y.den ≤ y.num * x.den ↔ _
  exact_mod_cast Iff.rfl

theorem val_eq {x y : Frac} (hx : 0 < x.den) (hy : 0 < y.den) : x ≈ y ↔ val x = val y := by
  have h1 : (x.den : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (y.den : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold val; rw [div_eq_div_iff h1 h2]
  change x.num * y.den = y.num * x.den ↔ _
  exact_mod_cast Iff.rfl

theorem val_lubell : ∀ F : List (Sub n),
    val (LubellRigidity.lubell F) = (F.map fun X => ((n.choose (LubellRigidity.card X) : ℚ))⁻¹).sum
  | [] => by
    change ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 0
    simp
  | X :: F => by
    have h := LubellRigidity.lubell_rep F
    have h1 := (LubellRigidity.Frac.rep_inv (LubellRigidity.fact_pos n) (LubellRigidity.wt_mul_choose X)).1
    rw [LubellRigidity.lubell, val_add h1 h.1, val_lubell F, List.map_cons, List.sum_cons]
    congr 1
    simp [val, LubellRigidity.Frac.inv, choose_eq]

theorem val_fam (F : Finset (Finset (Fin n))) :
    val (LubellRigidity.lubell (fam F)) = ∑ A ∈ F, (n.choose A.card : ℚ)⁻¹ := by
  rw [val_lubell, fam, List.map_map]
  simp only [Function.comp_def, card_toSub]
  exact Finset.sum_map_toList F _

/-- The statement of Conjecture 1.5 exactly as posed in the pull request. -/
theorem strong_lubell (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {w : ℚ | ∃ F : Finset (Finset (Fin n)), Legal F ∧
      w = ∑ A ∈ F, (n.choose A.card : ℚ)⁻¹} (1 + (n.choose 2 : ℚ)⁻¹) := by
  obtain ⟨⟨G, hG, hL, he⟩, hub⟩ := LubellRigidity.strong_lubell n hn
  have hden := (LubellRigidity.rep_max hn).1
  have hval : val (1 + LubellRigidity.Frac.inv (LubellRigidity.choose n 2)) = 1 + (n.choose 2 : ℚ)⁻¹ := by
    have h1 := (LubellRigidity.rep_choose (n := n) (k := 2) (by omega)).1
    have h2 : val (1 : Frac) = 1 := by
      change ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1
      simp
    rw [val_add Nat.one_pos h1, h2]
    simp [val, LubellRigidity.Frac.inv, choose_eq]
  constructor
  · let F : Finset (Finset (Fin n)) := (G.map ofSub).toFinset
    have hmem : ∀ X, X ∈ fam F ↔ X ∈ G := by
      intro X
      rw [← to_of X, mem_fam]
      simp only [F, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨Y, hY, e⟩
        rw [← e, to_of]; exact hY
      · intro h; exact ⟨_, h, by rw [of_to]⟩
    refine ⟨F, (legal_iff F).1 ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := hL
      refine ⟨fun h => a ((hmem _).1 h), fun h => b ((hmem _).1 h), ?_⟩
      rintro ⟨A, hA, B, hB, C, hC, h⟩
      exact c ⟨A, (hmem _).1 hA, B, (hmem _).1 hB, C, (hmem _).1 hC, h⟩
    · have ht := LubellRigidity.tot_same (nodup_fam F) hG hmem
      have e2 : LubellRigidity.lubell (fam F) ≈ LubellRigidity.lubell G :=
        (LubellRigidity.Frac.rep_equiv (LubellRigidity.fact_pos n) (LubellRigidity.lubell_rep _)
          (LubellRigidity.lubell_rep _)).2 ht
      rw [← val_fam, (val_eq (LubellRigidity.lubell_rep _).1 (LubellRigidity.lubell_rep _).1).1 e2,
        (val_eq (LubellRigidity.lubell_rep _).1 hden).1 he, hval]
  · rintro w ⟨F, hF, rfl⟩
    have := hub (fam F) (nodup_fam F) ((legal_iff F).2 hF)
    rwa [val_le (LubellRigidity.lubell_rep _).1 hden, val_fam, hval] at this

#print axioms strong_lubell
end Arxiv.«2612.37543»
