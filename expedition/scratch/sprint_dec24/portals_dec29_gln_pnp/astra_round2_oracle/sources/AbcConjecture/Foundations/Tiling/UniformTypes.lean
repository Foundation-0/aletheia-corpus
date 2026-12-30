module

public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support
import AbcConjecture.Foundations.Tiling.UniformWords.TypeClassSizes
import AbcConjecture.Foundations.Tiling.UniformWords.InvariantLabelings
import AbcConjecture.Foundations.Tiling.UniformWords.StepFunctionIntegral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling

abbrev Cube (I : Finset Bit) : Type := (n : I) → Fin (Alphabet.size (n : Bit))

def Words (I : Finset Bit) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → Cube I // ∀ a, #{i | ω i = a} * Fintype.card (Cube I) = 2 ^ j}

instance (I : Finset Bit) (j : ℕ) : Fintype (Words I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset Bit) (j : ℕ) : DecidableEq (Words I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev Labels (I : Finset Bit) (j : ℕ) : Type := Fin (2 ^ j) → Finset (Cube I)

variable {I J : Finset Bit} {j : ℕ}

open Classical in
def cls (Y : Var Bit) (a : Cube I) : Finset (Cube I) := univ.filter fun b => Y (extend I a) (extend I b)

def Words.lab (Y : Var Bit) (ω : Words I j) : Labels I j := fun i => cls Y (ω.1 i)

def logLabelCount (Y : Var Bit) (I : Finset Bit) (j : ℕ) : ℝ :=
  Real.log #(univ.image (Words.lab Y : Words I j → Labels I j))

def Lam (I : Finset Bit) (j : ℕ) : ℝ := Real.log (Fintype.card (Words I j))

def wd (j : ℕ) : ℝ := √(2 / 2 ^ j)

def latWt (x : LeveledPartitionParty Bit) (I : Finset Bit) (j : ℕ) : ℝ := wd j / 2 * ∫ t in Set.Ioi (0 : ℝ), logLabelCount (x t) I j

def BreaksIn (x : LeveledPartitionParty Bit) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem Words.smul_mem (g : Equiv.Perm (Fin (2 ^ j))) (ω : Words I j) (a : Cube I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (Cube I) = 2 ^ j := UniformWords.IsUniform.comp_perm ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (Words I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.smul_mem g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem Words.smul_val (g : Equiv.Perm (Fin (2 ^ j))) (ω : Words I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem Words.label_smul₂ (Y : Var Bit) (g : Equiv.Perm (Fin (2 ^ j))) (ω : Words I j) :
    (g • ω).lab Y = fun i => ω.lab Y (g⁻¹ i) := rfl

theorem Words.res_mem (h : I ⊆ J) (ω : Words J j) (a : Cube I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (Cube I) = 2 ^ j :=
  UniformWords.IsUniform.map ω.2 (UniformWords.isUniform_res h fun n : Bit => Fin (Alphabet.size n)) a

def Words.res (h : I ⊆ J) (ω : Words J j) : Words I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.res_mem h⟩

private theorem card_cube : Fintype.card (Cube I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_positions (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (Cube I) := by
  rw [Fintype.card_fin, card_cube, ← pow_add, Nat.sub_add_cancel h]

private theorem extend_apply (a : Cube I) (n : I) : extend I a n = a n := dite_eq_left n.2

private theorem extend_injective : Function.Injective (extend I : Cube I → Omega Bit) := fun a b e =>
  funext fun n => by rw [← extend_apply a, e, extend_apply]

private theorem cls_eq_iff {Y : Var Bit} {a b : Cube I} : cls Y a = cls Y b ↔ Y (extend I a) (extend I b) := by
  simp only [cls, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem Words.label_eq_iff {Y : Var Bit} {ω ω' : Words I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extend I (ω.1 i)) (extend I (ω'.1 i)) := by
  simp only [funext_iff, Words.lab, cls_eq_iff]

theorem Words.nonempty (h : #I ≤ j) : Nonempty (Words I j) := by
  obtain ⟨ω, hω⟩ := UniformWords.exists_isUniform (card_positions h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (Words I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := UniformWords.IsUniform.exists_perm ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_breaksIn {x : LeveledPartitionParty Bit} (hx : x.Plus) : ∃ E, BreaksIn x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : Var Bit) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra hne
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have hub : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => hne <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, hub⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ hub
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem BreaksIn.mono {x : LeveledPartitionParty Bit} {E E' : Finset ℝ} (h : BreaksIn x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    BreaksIn x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem Words.label_bot_injective : Function.Injective (Words.lab ⊥ : Words I j → Labels I j) :=
  fun _ _ e => Subtype.ext (funext fun i => extend_injective (Words.label_eq_iff.1 e i))

theorem Words.label_eq_of_le {Y Y' : Var Bit} (h : Y ≤ Y') {ω ω' : Words I j} (e : ω.lab Y = ω'.lab Y) :
    ω.lab Y' = ω'.lab Y' :=
  Words.label_eq_iff.2 fun i => h (Words.label_eq_iff.1 e i)

theorem Words.label_eq_iff_label_res_eq (h : I ⊆ J) {Y : Var Bit} (hY : Y.IsVariableOn I) (ω ω' : Words J j) :
    ω.lab Y = ω'.lab Y ↔ (ω.res h).lab Y = (ω'.res h).lab Y := by
  have hres (η : Words J j) (i) : Y (extend J (η.1 i)) (extend I ((η.res h).1 i)) :=
    hY (Supp.fine_iff.2 fun n hn => (extend_apply _ ⟨n, h hn⟩).trans (extend_apply ((η.res h).1 i) ⟨n, hn⟩).symm)
  simp only [Words.label_eq_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem logLabelCount_top : logLabelCount ⊤ I j = 0 := by
  have h : #(univ.image (Words.lab ⊤ : Words I j → Labels I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact Words.label_eq_iff.2 fun _ => trivial
  rw [logLabelCount]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem logLabelCount_approx (I : Finset Bit) : ∃ C : ℝ, ∀ (Y : Var Bit) (j : ℕ), #I ≤ j →
    |logLabelCount Y I j - 2 ^ j * ent I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (Cube I), fun Y j hj => ?_⟩
  have h := UniformWords.abs_log_card_labels (by positivity) (card_positions hj) (cls Y : Cube I → Finset (Cube I))
  have hlab : (UniformWords.words (Fin (2 ^ j)) (Cube I) (2 ^ j)).image (cls Y ∘ ·) =
      univ.image (Words.lab Y : Words I j → Labels I j) := by
    ext z
    simp only [mem_image, UniformWords.mem_words, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have hcls (a : Cube I) : ({b | cls Y b = cls Y a} : Finset (Cube I)) = cls Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, cls_eq_iff]
    simp only [cls, mem_filter, mem_univ, true_and]
  have hlog : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, hlab] at h
  simp only [hcls, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem latWt_eq_sum {x : LeveledPartitionParty Bit} (hx : x.Plus) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : BreaksIn x (univ.image fun α : Fin n => e α.succ)) (I : Finset Bit) (j : ℕ) :
    latWt x I j = wd j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logLabelCount (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have hstep (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [latWt, ← h0, (UniformWords.integral_Ioi_steps e he.monotone (fun α => logLabelCount (x (e α.succ)) I j)
    (fun α t ht => by rw [hstep α t ht]) fun t ht => by rw [htop t ht, logLabelCount_top]).2]

theorem exists_frame (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → Var Bit) (hY : Monotone Y) (h0 : Y 0 ≤ fine I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : Words I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logLabelCount (Y i.castSucc) I j - logLabelCount (Y i.succ) I j) ∧
      ∀ m ω ω', ω.lab (Y m) = ω'.lab (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := Words.nonempty hj
  have hinv (m) : UniformWords.Invariant (Equiv.Perm (Fin (2 ^ j))) (Words.lab (Y m) : Words I j → Labels I j) :=
    fun g ω ω' => by
      simp only [Words.label_eq_iff, Words.smul_val]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (Words.lab (Y 0) : Words I j → Labels I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (extend_apply _ n).symm.trans <|
      (Supp.fine_iff.1 (h0 (Words.label_eq_iff.1 e i)) n n.2).trans (extend_apply _ n)
  obtain ⟨n, e, hn, he⟩ := UniformWords.exists_frame (fun m => (Words.lab (Y m) : Words I j → Labels I j)) hinv
    (fun i _ _ => Words.label_eq_of_le (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => Words.label_eq_iff.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (Words.lab (Y m) : Words I j → Labels I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have hn0 : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logLabelCount, logLabelCount, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hn0) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem exists_perm_cube {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (Cube I), ∀ a, extend I (τ a) = g (extend I a) := by
  let f (a : Cube I) : Cube I := fun n => g (extend I a) n
  have hf (a) : extend I (f a) = g (extend I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact extend_apply (f a) ⟨n, hn⟩
    · rw [Supp.off_iff.1 (hg.1 _) n hn, extend, extend, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => extend_injective (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem exists_rename {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : Words I j ≃ Words I j, ∀ (Y : Var Bit) ω ω',
      (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y := by
  obtain ⟨τ, hτ⟩ := exists_perm_cube hg
  let act (σ : Equiv.Perm (Cube I)) (ω : Words I j) : Words I j := ⟨fun i => σ (ω.1 i), UniformWords.IsUniform.perm_comp ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [Words.label_eq_iff, Words.label_eq_iff]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extend I (τ (ω.1 i))) (extend I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, Supp.move_iff, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming_mono {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  Supp.renaming_mono hg h

end AbcFoundations.Tiling
