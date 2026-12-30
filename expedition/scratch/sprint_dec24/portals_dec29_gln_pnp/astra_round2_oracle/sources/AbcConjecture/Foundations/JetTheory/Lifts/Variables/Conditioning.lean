module

public import AbcConjecture.Foundations.JetTheory.Variables

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Vars

variable {Γ Δ Θ : Type}

theorem prob_nonneg₄ (A : NameSampleSpace → Prop) : 0 ≤ pr A := measureReal_nonneg
theorem prob_le_one₂ (A : NameSampleSpace → Prop) : pr A ≤ 1 := measureReal_le_one
theorem prob_mono₄ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : pr A ≤ pr B := measureReal_mono h
theorem prob_congr₅ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : pr A = pr B := congrArg pr (funext fun ω => propext (h ω))
theorem prob_eq_zero_of_forall_not₄ {A : NameSampleSpace → Prop} (h : ∀ ω, ¬A ω) : pr A = 0 := by
  rw [pr, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prob_true : pr (fun _ => True) = 1 := by simp [pr]
theorem prob_not_le_of_imp {A B : NameSampleSpace → Prop} {τ : ℝ} (hB : pr (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    pr (fun ω => ¬A ω) ≤ τ := (prob_mono₄ fun ω => mt (h ω)).trans hB
theorem prob_le_add₃ {A B C : NameSampleSpace → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : pr A ≤ pr B + pr C :=
  calc pr A ≤ pr fun ω => B ω ∨ C ω := prob_mono₄ fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ pr B + pr C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem prob_le_add_prob_ne (Z Z' : NameSampleSpace → Γ) (P : Γ → Prop) :
    pr (fun ω => P (Z ω)) ≤ pr (fun ω => P (Z' ω)) + pr fun ω => Z ω ≠ Z' ω :=
  prob_le_add₃ fun _ h h' => not_not.1 h' ▸ h
theorem abs_prob_sub_le_prob_ne (Z Z' : NameSampleSpace → Γ) (P : Γ → Prop) :
    |pr (fun ω => P (Z ω)) - pr fun ω => P (Z' ω)| ≤ pr fun ω => Z ω ≠ Z' ω := by
  have h := prob_le_add_prob_ne Z' Z P
  rw [prob_congr₅ (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [prob_le_add_prob_ne Z Z' P], by linarith⟩

theorem loc₂ {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.pair h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : NameSampleSpace => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSet_of_loc {A : NameSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem prob_eq_and_add_and_not (A : NameSampleSpace → Prop) {B : NameSampleSpace → Prop} (hB : Loc B) :
    pr A = pr (fun ω => A ω ∧ B ω) + pr fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSet_of_loc hB)).symm
theorem prob_eq_sum_values {A : NameSampleSpace → Prop} {W : NameSampleSpace → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    pr A = ∑ w ∈ s, pr fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [pr, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ hne => Set.disjoint_left.2 fun ω h h' => hne (h.2.symm.trans h'.2)
  · exact fun w _ => measurableSet_of_loc (loc₂ hA hW fun a b => a ∧ b = w)
theorem exists_common {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset Name, DependsOn Z (I : Set Name) ∧ DependsOn Z' (I : Set Name) :=
  let ⟨I, hI⟩ := h.pair h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem indep_const {Z : NameSampleSpace → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, loc_const _, fun _ _ => by simp [pr]⟩
theorem indep_left {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Y : NameSampleSpace → Θ} (h : Indep Z Z') (hY : FunOf Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indep_right {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Y : NameSampleSpace → Θ} (h : Indep Z Z') (hY : FunOf Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem prob_and_eq_mul_of_indep {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    pr (fun ω => P (Z ω) ∧ Z' ω = z) = pr (fun ω => P (Z ω)) * pr fun ω => Z' ω = z := by
  simpa using (indep_left h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem prob_eq_expect_of_unif [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    pr (fun ω => P (Z ω) (E ω)) = 𝔼 c, pr fun ω => P (Z ω) c := by
  rw [prob_eq_sum_values (loc₂ h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prob_congr₅ (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    prob_and_eq_mul_of_indep h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem prob_eq_expect_ite [Fintype Γ] {E : NameSampleSpace → Γ} (hE : Unif E) (P : Γ → Prop) :
    pr (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [prob_eq_expect_of_unif hE (indep_const hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [pr, hc]
open Classical in
theorem prob_le_div_card_of_card_le [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    pr (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.finite_range.toFinset := fun ω => by simp
  have hone := prob_eq_sum_values (loc_const True) h.2.1 hs
  rw [prob_true] at hone
  rw [prob_eq_sum_values (loc₂ h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), hone, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨ω₀, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [prob_congr₅ (B := fun ω => P (Z ω₀) (E ω) ∧ Z ω = Z ω₀) fun ω => and_congr_left fun e => by rw [e],
    prob_and_eq_mul_of_indep h, prob_eq_expect_ite hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact prob_nonneg₄ _
  · exact hm ω₀

open Classical in
theorem conj_near_keep {Z : NameSampleSpace → Δ} {V V' : NameSampleSpace → Γ} (hZ : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), pr (fun ω => (Z ω, V ω) ∈ A) - pr (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : Ren, variableMap₂ k Z = Z ∧ pr (fun ω => variableMap₂ k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := exists_common (hZ.pair hV) (hZ.pair hV')
  obtain ⟨g, -, hg⟩ := conj_near hI hI' h
  obtain ⟨good, hgood⟩ : ∃ good : NameSampleSpace → Prop, good = fun ω => variableMap₂ g (pair Z V) ω = pair Z V' ω := ⟨_, rfl⟩
  have lgood : Loc good := hgood ▸ loc₂ ((hZ.pair hV).variableMap₅ g) (hZ.pair hV') Eq
  set good₀ : NameSampleSpace → Prop := variableMap₂ g⁻¹ good
  have lgood₀ : Loc good₀ := lgood.variableMap₅ g⁻¹
  have move : ∀ P : Δ × Γ → Prop, pr (fun ω => P (Z ω, V' ω) ∧ good ω) = pr fun ω => P (Z ω, V ω) ∧ good₀ ω := by
    intro P
    rw [← prob_renameVar g⁻¹ (loc₂ (hZ.pair hV') lgood fun c b => P c ∧ b)]
    refine prob_congr₅ fun ω => and_congr_left fun e => ?_
    have e' : pair Z V (g.1.symm (g.1 ω)) = pair Z V' (g.1 ω) := by
      rw [hgood] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : SameLaw (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if good₀ ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := prob_eq_and_add_and_not (fun ω => Z ω = z) lgood
      have h₂ := prob_eq_and_add_and_not (fun ω => Z ω = z) lgood₀
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (loc₂ (hZ.pair hV') lgood fun c b => (c.1, if b then some c.2 else none))
    (loc₂ (hZ.pair hV) lgood₀ fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have hbad : pr (fun ω => ¬good₀ ω) ≤ τ := (prob_renameVar g⁻¹ (lgood.comp Not)).trans_le (hgood ▸ hg)
  refine prob_not_le_of_imp hbad fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show good₀ ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem exists_coupling [Fintype Γ] [Nonempty Γ] {Z : NameSampleSpace → Δ} {V : NameSampleSpace → Γ} (hZ : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), pr (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, pr fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : NameSampleSpace → Γ, Unif E ∧ Indep E Z ∧ pr (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := exists_indep Γ hZ
  obtain ⟨k, hk, hτ⟩ := conj_near_keep hZ hV hE.1 (τ := τ) fun A => by
    rw [prob_eq_expect_of_unif hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨variableMap₂ k E, hE.variableMap₃ k, hk ▸ hi.variableMap₄ k, hτ⟩

theorem exists_indep_near [Fintype Γ] [Nonempty Γ] {L L' : NameSampleSpace → Δ} {V E : NameSampleSpace → Γ} (hL : Loc L) (hV : Loc V)
    (hE : Unif E) (hi : Indep E L') : ∃ E' : NameSampleSpace → Γ, Unif E' ∧ Indep E' L ∧
      pr (fun ω => E' ω ≠ V ω) ≤ pr (fun ω => E ω ≠ V ω) + 2 * pr fun ω => L ω ≠ L' ω := by
  refine exists_coupling hL hV fun A => ?_
  have h₁ : pr (fun ω => (L ω, V ω) ∈ A) ≤ pr (fun ω => (L' ω, V ω) ∈ A) + pr fun ω => L ω ≠ L' ω :=
    prob_le_add₃ fun _ h h' => not_not.1 h' ▸ h
  have h₂ : pr (fun ω => (L' ω, V ω) ∈ A) ≤ pr (fun ω => (L' ω, E ω) ∈ A) + pr fun ω => E ω ≠ V ω :=
    prob_le_add₃ fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, pr fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((pr fun ω => (L ω, c) ∈ A) + pr fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => prob_le_add₃ fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [prob_eq_expect_of_unif hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem hat_fresh [Fintype Γ] {Z : NameSampleSpace → Δ} {V E₀ : NameSampleSpace → Γ} (hV : Loc V) (h₀ : Unif E₀) (hi : Indep E₀ Z)
    (I : Finset Name) : ∃ (E : NameSampleSpace → Γ) (U : Finset Name), Disjoint I U ∧ Unif E ∧ Indep E Z ∧
      pr (fun ω => E ω ≠ V ω) ≤ pr (fun ω => E₀ ω ≠ V ω) ∧ FunOf E (pair (pair Z V) (CoordinateRestriction₂ U)) := by
  have hW := hi.2.1.pair hV
  have hc : CondIndep (pair Z V) E₀ (pair Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | hne
    · rw [prob_congr₅ (B := fun ω => E₀ ω = z ∧ pair Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [prob_eq_zero_of_forall_not₄ fun ω h => hne (h.1.symm.trans h.2.2),
        prob_eq_zero_of_forall_not₄ (A := fun ω => pair Z V ω = c ∧ pair Z V ω = e) fun ω h => hne (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.exists_conj (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have hZ : variableMap₂ g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hVg : variableMap₂ g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨variableMap₂ g E₀, U, hU.mono_left Finset.subset_union_left, h₀.variableMap₃ g, hZ ▸ hi.variableMap₄ g, ?_, hf⟩
  rw [← prob_renameVar g (loc₂ h₀.1 hV Ne)]
  exact prob_mono₄ fun ω h e => h (e.trans (congrFun hVg ω))

end AbcFoundations.JetTheory.Vars
