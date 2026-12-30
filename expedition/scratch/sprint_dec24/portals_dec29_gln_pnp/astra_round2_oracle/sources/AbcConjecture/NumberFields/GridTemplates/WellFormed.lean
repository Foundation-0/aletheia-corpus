import AbcConjecture.NumberFields.GridTemplates.Stages

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

variable [Size]

namespace TemplateWellFormed

theorem wordSize_inf₂ {α : Type} (a b : LatticeWord α) : wordSize₂ (a ⊓ b) = wordSize₂ a + wordSize₂ b := rfl
theorem wordSize_atom₂ {α : Type} (a : α) : wordSize₂ (LatticeWord.atom a) = 1 := rfl
theorem all_inf {α : Type} (q : α → Prop) (a b : LatticeWord α) : (a ⊓ b).All q ↔ a.All q ∧ b.All q := Iff.rfl

theorem wordSize_sups₃ {α : Type} (x₀ : LatticeWord α) : ∀ l : List (LatticeWord α), wordSize₂ (LatticeWord.sups x₀ l) = wordSize₂ x₀ + (l.map wordSize₂).sum
  | [] => by simp [LatticeWord.sups]
  | a :: l => by
    have ih := wordSize_sups₃ x₀ l
    simp only [LatticeWord.sups] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, wordSize₂, ih]
    omega

theorem all_sups {α : Type} {q : α → Prop} (x₀ : LatticeWord α) (h₀ : x₀.All q) :
    ∀ l : List (LatticeWord α), (∀ w ∈ l, w.All q) → (LatticeWord.sups x₀ l).All q
  | [], _ => by simpa [LatticeWord.sups] using h₀
  | a :: l, h => by
    have ih := all_sups x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [LatticeWord.sups] at ih ⊢
    simp only [List.foldr_cons, LatticeWord.All]
    exact ⟨h a (by simp), ih⟩

theorem wordSize_K_le {ι V : Type} (o : V) (r : Rule ι V) (c : ℕ) (h : ∀ f ∈ r.pl, wordSize₂ f.P ≤ c) :
    wordSize₂ (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (RulePlace ι V), (∀ f ∈ L, wordSize₂ f.P ≤ c) →
      ((L.map fun f => f.P ⊓ LatticeWord.atom (Letter.t o {f.ϖ} (f.g + r.θ))).map wordSize₂).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, wordSize_inf₂, wordSize_atom₂]
      nlinarith
  unfold Rule.K
  rw [wordSize_sups₃, wordSize_atom₂]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem all_K {ι V : Type} (o : V) (r : Rule ι V) (q : Letter ι V → Prop) (hc : q (Letter.c r.ω r.γ))
    (hpl : ∀ f ∈ r.pl, f.P.All q ∧ q (Letter.t o {f.ϖ} (f.g + r.θ))) : (r.K o).All q := by
  unfold Rule.K
  refine all_sups (q := q) (LatticeWord.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (all_inf q _ _).2 ⟨(hpl f hf).1, (hpl f hf).2⟩

section consts
variable {k s : ℕ}

private theorem stageConstant_pos_of_one_le (hk : 1 ≤ k) : 0 < eC k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eC; positivity

theorem stageConstant_le_one (hk : 1 ≤ k) : eC k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eC
  rw [div_le_one (by positivity)]
  nlinarith

private theorem cC_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ cC k s j := by
  have he := stageConstant_pos_of_one_le hk
  unfold cC qC
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem cC_le_one (hk : 1 ≤ k) (j : ℕ) : cC k s j ≤ 1 := by
  have he0 := stageConstant_pos_of_one_le hk
  have he1 := stageConstant_le_one hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold cC qC
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eC k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eC k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eC k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem thC_nonneg (hk : 1 ≤ k) : 0 ≤ thC k s := by
  unfold thC
  exact div_nonneg (mul_nonneg (cC_nonneg hk 1) (stageConstant_pos_of_one_le hk).le) (by positivity)

theorem thC_le_one (hk : 1 ≤ k) : thC k s ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold thC
  rw [div_le_one (by positivity)]
  have := mul_le_mul (cC_le_one (s := s) hk 1) (stageConstant_le_one hk) (stageConstant_pos_of_one_le hk).le zero_le_one
  nlinarith

theorem muC_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ muC k s j :=
  mul_nonneg (by positivity) (thC_nonneg hk)

theorem muC_le_one_add_two_mul (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : muC k s j ≤ 1 + 2 * k := by
  unfold muC
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := thC_nonneg (s := s) hk
  have h3 := thC_le_one (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - thC k s)]

theorem gPl_le (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : placeExponent k s j G ≤ k := by
  unfold placeExponent gC
  have hc := cC_le_one (s := s) hk j
  have hc' := cC_nonneg (s := s) hk (j - 1)
  have hθ := thC_nonneg (s := s) hk
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hGk : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0 (by linarith : (0 : ℝ) ≤ 2 * cC k s (j - 1) + 4 * thC k s),
    mul_le_mul_of_nonneg_left hc hG0]

theorem cutLetterExponent_nonneg₂ (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ cutLetterExponent k s j γ' := by
  unfold cutLetterExponent
  have := mul_nonneg (cC_nonneg (s := s) hk j) hγ
  have := muC_nonneg (s := s) hk j
  have := thC_nonneg (s := s) hk
  linarith

theorem cutLetterExponent_le₂ (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    cutLetterExponent k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold cutLetterExponent
  have := mul_le_mul (cC_le_one (s := s) hk j) hγ' hγ zero_le_one
  have := muC_le_one_add_two_mul hk hs j
  have := thC_le_one (s := s) hk
  linarith

theorem step_arith (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end consts


section letters
variable {ι V : Type}
theorem grid_indexLetter_admissible_iff (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (Letter.t z T θ : Letter ι V).IsBoundedAdmissibleLetter R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem grid_cutLetter_admissible_iff (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (Letter.c ω γ : Letter ι V).IsBoundedAdmissibleLetter R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem in_t (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (Letter.t z T θ : Letter ι V).IsCutOrAtPointIn A ↔ z ∈ A := Iff.rfl
theorem in_c (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (Letter.c ω γ : Letter ι V).IsCutOrAtPointIn A := trivial
end letters

section tpl
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def smallS (ι : Type) (s B : ℕ) : Set (TemplatePoint ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def Gd (ι κ φ : Type) (s B k : ℕ) (a : Letter (TemplateTower ι κ φ s) (TemplatePoint ι s B)) : Prop :=
  a.IsBoundedAdmissibleLetter (Size.sz k) ∧ a.IsCutOrAtPointIn (smallS ι s B)

theorem inl_mem_smallS (B : ℕ) : (Sum.inl () : TemplatePoint ι s B) ∈ smallS ι s B := by simp [smallS]
theorem grid_mem_smallS (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : TemplatePoint ι s B) ∈ smallS ι s B := by simp [smallS]

theorem lastTower_mem_stageTowers₂ (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : TemplateTower ι κ φ s) ∈ StageTowers κ i := by
  simp [StageTowers]
theorem lastTower_mem_relationTowers₂ : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : TemplateTower ι κ φ s) ∈ RelationTowers κ := by
  simp [RelationTowers]

theorem mainTowerWeight_bounds₂ (hR : 3 ≤ Size.sz k) (x : Idx ι φ s k) (l : ι) :
    2 / (Size.sz k : ℝ) ≤ (mainTowerWeight₂ x l : ℝ) ∧ (mainTowerWeight₂ x l : ℝ) ≤ 1 - 1 / (Size.sz k : ℝ) := by
  have hv : (x.1 l : ℕ) < Size.sz k := (x.1 l).isLt
  have hm2 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ Size.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ Size.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (mainTowerWeight₂ x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (Size.sz k : ℝ) := by
    rw [mainTowerWeight₂, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0 : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by omega)
  have hm2r : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2
  have hmr : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ Size.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hm2r hR0.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0]
  exact hmr

theorem templateWeight_eq_mainTowerWeight_or_eq_one (x : Idx ι φ s k) (l : TemplateTower ι κ φ s) : (∃ l', templateWeight₂ x l = mainTowerWeight₂ x l') ∨ templateWeight₂ x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem templateWeight_bounds₂ (hR : 3 ≤ Size.sz k) (x : Idx ι φ s k) (l : TemplateTower ι κ φ s) :
    2 / (Size.sz k : ℝ) ≤ (templateWeight₂ x l : ℝ) ∧ (templateWeight₂ x l : ℝ) ≤ 1 := by
  have hR0 : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by omega)
  have hR3 : (3 : ℝ) ≤ Size.sz k := by exact_mod_cast hR
  rcases templateWeight_eq_mainTowerWeight_or_eq_one x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := mainTowerWeight_bounds₂ hR x l'
    have hp : 0 ≤ 1 / (Size.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0]; linarith, le_rfl⟩

private theorem templateWeight_le_one₂ (hR : 3 ≤ Size.sz k) (x : Idx ι φ s k) (l : TemplateTower ι κ φ s) : templateWeight₂ x l ≤ 1 := by
  have := (templateWeight_bounds₂ hR x l).2
  exact_mod_cast this

theorem stageExponent_bounds (hk : 1 ≤ k) (x : Idx ι φ s k) (i : Fin s) : 0 ≤ stageExponent₂ x i ∧ stageExponent₂ x i ≤ (k : ℝ) ^ 2 := by
  have hR0 : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
  have hv : (x.2.1 i : ℕ) ≤ k * k * Size.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hvr : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * Size.sz k := by
    rw [sq]; exact_mod_cast hv
  unfold stageExponent₂
  exact ⟨by positivity, by rw [div_le_iff₀ hR0]; exact hvr⟩


theorem wordSize_Gamma (i : Fin s) :
    wordSize₂ (Gam κ n i : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) = 1 + (side ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))),
      (∀ b, wordSize₂ (f b) = 1) → ((L.map f).map wordSize₂).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold Gam
  rw [wordSize_sups₃, wordSize_atom₂, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem eq_of_mem_ruleAt_places (x : Idx ι φ s k) (i : Fin s) (P : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))))
    {f : RulePlace (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))} (hf : f ∈ (ruleAt κ n x i P).pl) :
    f.P = P ⊓ Gam κ n i ⊓ RelationTowerWord κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = placeExponent k s j (x.2.2.1 i f') := by
  simp only [ruleAt, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem length_ruleAt_places_le₂ (hφ : Fintype.card φ ≤ k) (x : Idx ι φ s k) (i : Fin s)
    (P : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) : (ruleAt κ n x i P).pl.length ≤ k := by
  simp only [ruleAt, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem wordSize_ruleAt_le (hφ : Fintype.card φ ≤ k) (x : Idx ι φ s k) (i : Fin s)
    (P : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) :
    wordSize₂ ((ruleAt κ n x i P).K (.inl ())) ≤ 1 + k * (wordSize₂ P + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := wordSize_K_le (Sum.inl ()) (ruleAt κ n x i P) (wordSize₂ P + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(eq_of_mem_ruleAt_places x i P hf).1, wordSize_inf₂, wordSize_inf₂, wordSize_Gamma]; exact le_rfl)
  have hl := length_ruleAt_places_le₂ (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem prefixMeetWord_succ (x : Idx ι φ s k) (j : ℕ) : prefixMeetWord κ n x (j + 1) =
    if h : j < s then prefixMeetWord κ n x j ⊓ Kw κ n x ⟨j, h⟩ else prefixMeetWord κ n x j := rfl

theorem wordSize_prefixMeetWord_le (hφ : Fintype.card φ ≤ k) (x : Idx ι φ s k) : ∀ j : ℕ,
    wordSize₂ (prefixMeetWord κ n x j) + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (side ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := wordSize_prefixMeetWord_le hφ x j
    rw [prefixMeetWord_succ]
    split_ifs with h
    · rw [wordSize_inf₂]
      have hK : wordSize₂ (Kw κ n x ⟨j, h⟩) ≤
          1 + k * (wordSize₂ (prefixMeetWord κ n x j) + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 2) :=
        wordSize_ruleAt_le hφ x ⟨j, h⟩ (prefixMeetWord κ n x j)
      calc wordSize₂ (prefixMeetWord κ n x j) + wordSize₂ (Kw κ n x ⟨j, h⟩) + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (wordSize₂ (prefixMeetWord κ n x j) + (1 + (side ι n s k + 1) ^ Fintype.card ι) + 3) := step_arith _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (side ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (side ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem wordSize_prefixMeetWord_eq (x : Idx ι φ s k) : ∀ j : ℕ, wordSize₂ (prefixMeetWord κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then wordSize₂ (Kw κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, prefixMeetWord_succ]
    split_ifs with h
    · rw [wordSize_inf₂, wordSize_prefixMeetWord_eq x j]; omega
    · rw [wordSize_prefixMeetWord_eq x j]; omega

theorem size_le (hL : Large ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : Idx ι φ s k) : ((List.finRange s).map fun i => wordSize₂ (Kw κ n x i)).sum ≤ Size.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, wordSize₂ (Kw κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then wordSize₂ (Kw κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then wordSize₂ (Kw κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := wordSize_prefixMeetWord_eq (κ := κ) (n := n) x s
  have h3 := wordSize_prefixMeetWord_le (κ := κ) (n := n) hφ x s
  have hB := hL.words
  omega

section gd
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Size.sz k) (hR3 : 3 ≤ Size.sz k)
include hk hR

theorem all_gd_relationTowerWord : (RelationTowerWord κ n : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))).All (Gd ι κ φ s (bT ι n s k) k) :=
  ⟨(grid_indexLetter_admissible_iff _ _ _ _).2 ⟨⟨_, lastTower_mem_relationTowers₂⟩, thC_nonneg hk, by nlinarith [thC_le_one (s := s) hk]⟩, inl_mem_smallS _⟩

theorem all_gd_gridWord (i : Fin s) :
    (Gam κ n i : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))).All (Gd ι κ φ s (bT ι n s k) k) := by
  have h0 := thC_nonneg (s := s) hk
  have h1 := thC_le_one (s := s) hk
  unfold Gam
  refine all_sups (q := Gd ι κ φ s (bT ι n s k) k) _ ?_ _ ?_
  · exact ⟨(grid_indexLetter_admissible_iff _ _ _ _).2 ⟨⟨_, lastTower_mem_stageTowers₂ i⟩, by linarith, by nlinarith⟩, grid_mem_smallS _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(grid_indexLetter_admissible_iff _ _ _ _).2 ⟨⟨_, lastTower_mem_stageTowers₂ i⟩, by linarith, by nlinarith⟩, grid_mem_smallS _ i _⟩

include hs hR3 in
theorem all_gd_ruleAt (x : Idx ι φ s k) (i : Fin s) (P : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))))
    (hP : P.All (Gd ι κ φ s (bT ι n s k) k)) :
    ((ruleAt κ n x i P).K (.inl ())).All (Gd ι κ φ s (bT ι n s k) k) := by
  have h0 := thC_nonneg (s := s) hk
  have h1 := thC_le_one (s := s) hk
  have hg := stageExponent_bounds hk x i
  apply all_K
  · refine ⟨(grid_cutLetter_admissible_iff _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, in_c _ _ _⟩
    · show omT κ x i l ≤ 1
      unfold omT
      split_ifs
      exacts [templateWeight_le_one₂ hR3 x l, zero_le_one]
    · show 1 / 2 ≤ omT κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold omT
      rw [if_pos (lastTower_mem_stageTowers₂ i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact cutLetterExponent_nonneg₂ hk _ hg.1
    · exact (cutLetterExponent_le₂ hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := eq_of_mem_ruleAt_places x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, all_gd_gridWord hk hR i⟩, all_gd_relationTowerWord hk hR⟩
    · have hG := gPl_le (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(grid_indexLetter_admissible_iff _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inl_mem_smallS _⟩
      · show 0 ≤ f.g + thC k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + thC k s ≤ _
        rw [hgf]
        nlinarith

include hs hR3 in
theorem all_gd_prefixMeetWord (x : Idx ι φ s k) : ∀ j : ℕ, (prefixMeetWord κ n x j).All (Gd ι κ φ s (bT ι n s k) k)
  | 0 => all_gd_relationTowerWord hk hR
  | j + 1 => by
    rw [prefixMeetWord_succ]
    split_ifs with h
    · exact (all_inf _ _ _).2 ⟨all_gd_prefixMeetWord x j, all_gd_ruleAt hk hs hR hR3 x ⟨j, h⟩ _ (all_gd_prefixMeetWord x j)⟩
    · exact all_gd_prefixMeetWord x j
end gd

end tpl

end TemplateWellFormed

theorem c8a : GridTemplatesWellFormed := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size.sz k := by
    have := Size.big k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ Size.sz k := by nlinarith
  have hR3 : 3 ≤ Size.sz k := by nlinarith
  have hRr : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Size.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ Size.sz k by omega), (show 0 < Size.sz k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (TemplateTower ι κ φ s) ≤ Size.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < templateDepth ι κ φ n s l ∧ templateDepth ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((Size.sz k : ℕ) : ℝ) ≤ (templateWeight₂ x l : ℝ) ∧ (templateWeight₂ x l : ℝ) ≤ 2 - 1 / ((Size.sz k : ℕ) : ℝ)
    have h := TemplateWellFormed.templateWeight_bounds₂ hR3 x l
    have hR0 : (1 : ℝ) ≤ Size.sz k := by exact_mod_cast (show 1 ≤ Size.sz k by omega)
    have : 1 / ((Size.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0
    exact ⟨h.1, by linarith [h.2]⟩
  · exact TemplateWellFormed.inl_mem_smallS _
  · show (((List.finRange s).map fun i => ruleAt κ n x i (prefixMeetWord κ n x i)).map
      fun r => wordSize₂ (r.K (Sum.inl ()))).sum ≤ Size.sz k
    rw [List.map_map]
    exact TemplateWellFormed.size_le hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, TemplateWellFormed.all_gd_ruleAt hk hs hRr hR3 x i _ (TemplateWellFormed.all_gd_prefixMeetWord hk hs hRr hR3 x i), ?_⟩
    · show Letter.IsBoundedAdmissibleLetter (Size.sz k) (Letter.t (Sum.inr (Sum.inl i) : TemplatePoint ι s (bT ι n s k)) (StageTowers κ i) (thC k s))
      exact (TemplateWellFormed.grid_indexLetter_admissible_iff _ _ _ _).2 ⟨⟨_, TemplateWellFormed.lastTower_mem_stageTowers₂ i⟩, TemplateWellFormed.thC_nonneg hk,
        by nlinarith [TemplateWellFormed.thC_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := TemplateWellFormed.eq_of_mem_ruleAt_places x i _ hf
      refine ⟨?_, ?_⟩
      · show templateDepth ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end AbcNumberFields.BlockC.Gridded
