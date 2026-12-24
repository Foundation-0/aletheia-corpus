/- Reading edition
Develops step tensors selecting labels from finite sets, their reachability equivalences,
a logarithm characterisation of multiplicative monotone functions, and formulas for graded
valuations of labelled step tensors.
-/

module

public import P.Auxiliary.T.TrivialGradingValuationAdditivity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : GradedValuation P B G)

theorem ite_eq_of_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem ite_one_zero_and_eq_mul {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem ite_eq_mul_indicator_of_iff {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem LocallyRestricts.weighted_reindex_pullback [Fintype V'] {S : StructuralData B Z' W' V' X'} {T : StructuralData B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : IsLocalMap y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    LocallyRestricts S y' T y := by
  classical
  refine LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.abelianProd (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [applyKernel_weighted_subst, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem LocallyRestricts.of_injOn_grades [Nonempty Z'] {S : StructuralData B Z' W' V' X'} {T : StructuralData B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then applyKernel K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    LocallyRestricts S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← weightedGradeMap_applyGradedKernel]
  funext z' w' x
  simp only [weightedGradeMap, applyGradedKernel, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def component2 (node : A → B) (choices : B → Finset M) : StructuralData B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ choices b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem labelCopy_ne_zero (node : A → B) {choices : B → Finset M} (h : ∀ b, (choices b).Nonempty) :
    component2 node choices ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [component2, hm] at this

theorem attachLabels_le_outerProduct (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) (y : V ⊕ A → P) :
    LocallyRestricts (T.attachLabels node choices) y (gradedOuterProduct T (component2 node choices)) y := by
  exact LocallyRestricts.reindex_pullback (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    ite_eq_mul_indicator_of_iff Iff.rfl

theorem outerProduct_le_attachLabels (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) (y : V ⊕ A → P) :
    LocallyRestricts (gradedOuterProduct T (component2 node choices)) y (T.attachLabels node choices) y := by
  exact LocallyRestricts.reindex_pullback (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (ite_eq_mul_indicator_of_iff Iff.rfl).symm

theorem labelCopy_le_of_card_le {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {choices : B → Finset M} {extraChoices : B → Finset M'} (h : ∀ b, (choices b).card ≤ (extraChoices b).card) :
    LocallyRestricts (component2 node choices) pos (component2 node extraChoices) pos := by
  classical
  choose j hjm hji using fun b => (choices b).finite_toSet.exists_injOn_of_encard_le
    (t := (extraChoices b : Set M')) (by simpa using h b)
  refine LocallyRestricts.of_injOn_grades j (choices ·) hji id
    ((Loc.abelianProd (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ choices (node a) then (1 : ℚ) else 0)
      univ fun a _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ choices (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [applyKernel_weighted_subst]
  simp only [component2, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ choices b
  · rw [if_pos hz]
    exact ite_one_zero_and_eq_mul ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem labelCopy_prod_tensor_equiv {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (choices : B → Finset M)
    (extraChoices : B → Finset M') :
    LocallyRestricts (component2 node fun b => choices b ×ˢ extraChoices b) pos ((component2 node choices).tensor2 (component2 node extraChoices)) pos ∧
      LocallyRestricts ((component2 node choices).tensor2 (component2 node extraChoices)) pos (component2 node fun b => choices b ×ˢ extraChoices b) pos := by
  have h : ∀ z w x, component2 node (fun b => choices b ×ˢ extraChoices b) z w x =
      (component2 node choices).tensor2 (component2 node extraChoices) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [StructuralData.tensor2, AuxiliaryTheory.tensor2, component2]
    exact ite_one_zero_and_eq_mul (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨LocallyRestricts.reindex_pullback (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    LocallyRestricts.reindex_pullback (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def binaryLabelSet (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_binaryLabelSet_iff {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ binaryLabelSet b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [binaryLabelSet, h]

theorem binaryCopy_le_labelCopy (node : A → B) (pos : A → P) (b : B) :
    LocallyRestricts (StructuralData.binaryCopy b {a // node a = b}) (fun a => pos a) (component2 node (binaryLabelSet b)) pos := by
  classical
  refine LocallyRestricts.reindex_pullback (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [StructuralData.binaryCopy, component2, Equiv.refl_apply, id, mem_binaryLabelSet_iff]
  refine ite_eq_of_iff ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem labelCopy_le_binaryCopy (node : A → B) (pos : A → P) (b : B) :
    LocallyRestricts (component2 node (binaryLabelSet b)) pos (StructuralData.binaryCopy b {a // node a = b}) fun a => pos a := by
  classical
  refine LocallyRestricts.weighted_reindex_pullback (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [component2, StructuralData.binaryCopy, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    mem_binaryLabelSet_iff]
  refine ite_one_zero_and_eq_mul ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem le_of_nat_mul_le_add_const {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem monotone_mul_add_eq_log (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (le_of_nat_mul_le_add_const (C := μ 2 * Real.log 2) fun n => ?_)
    (le_of_nat_mul_le_add_const (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have hPowPos := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 hPowPos.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ hPowPos hhi
    have hLogLo := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have hLogHi := Real.log_le_log (by exact_mod_cast hPowPos) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 hLogLo hLogHi
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left hLogLo h2, mul_le_mul_of_nonneg_left hLogHi h2]

def canonicalLabelSet (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_canonicalLabelSet (m : B → ℕ) (b : B) : (canonicalLabelSet m b).card = m b := by
  simp [canonicalLabelSet]

theorem val_labelCopy_eq_of_card_eq {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {choices : B → Finset M} {extraChoices : B → Finset M'} (h : ∀ b, (choices b).card = (extraChoices b).card) :
    ψ.val (component2 node choices) pos = ψ.val (component2 node extraChoices) pos := by
  exact val_eq_of_mutual_local_restrictions ψ (labelCopy_le_of_card_le node pos fun b => (h b).le) (labelCopy_le_of_card_le node pos fun b => (h b).ge)

theorem val_labelCopy_eq_sum (node : A → B) (pos : A → P) {choices : B → Finset M} (hM : ∀ b, (choices b).Nonempty) :
    ψ.val (component2 node choices) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (choices b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show component2 node choices = singleEntry default 1 by ext; simp [component2, singleEntry]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((val_mono2 ψ (single_entry_restricts_scalar _ 1 pos Empty.elim)).trans_eq (val_scalarFamily ψ 1 _))
      (nonneg2 ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (component2 node (canonicalLabelSet m)) pos
  have hGeneral : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (extraChoices : B → Finset M'),
      ψ.val (component2 node extraChoices) pos = lam fun b => (extraChoices b).card := fun extraChoices =>
    val_labelCopy_eq_of_card_eq ψ node pos fun b => (card_canonicalLabelSet (fun b => (extraChoices b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    val_mono2 ψ (labelCopy_le_of_card_le node pos fun b => by rw [card_canonicalLabelSet, card_canonicalLabelSet]; exact h b)
  have hNonzero : ∀ m : B → ℕ, (∀ b, 0 < m b) → component2 node (canonicalLabelSet m) ≠ 0 := fun m hm =>
    labelCopy_ne_zero node fun b => card_pos.1 (by rw [card_canonicalLabelSet]; exact hm b)
  have hRatio : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (component2 node fun b => canonicalLabelSet m b ×ˢ canonicalLabelSet m' b) pos = lam (m * m') := by
      rw [hGeneral (fun b => canonicalLabelSet m b ×ˢ canonicalLabelSet m' b)]
      congr 1; funext b; simp [card_product, card_canonicalLabelSet]
    rw [← e1, val_eq_of_mutual_local_restrictions ψ (labelCopy_prod_tensor_equiv node pos _ _).1 (labelCopy_prod_tensor_equiv node pos _ _).2,
      ψ.mul pos (hNonzero m hm) (hNonzero m' hm')]
  have h1 : lam 1 = 0 := by simpa using hRatio 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have hLamSingle : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (component2 node (binaryLabelSet b)) pos := by
      rw [hGeneral (binaryLabelSet b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [binaryLabelSet, h, Pi.mulSingle_apply]
    rw [monotone_mul_add_eq_log (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← hRatio _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      val_eq_of_mutual_local_restrictions ψ (labelCopy_le_binaryCopy node pos b) (binaryCopy_le_labelCopy node pos b), GradedValuation.I]
  have hLamProd : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, hRatio _ _ (hms a _ (hm a)) ?_, hLamSingle a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [hGeneral choices, ← hLamProd _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem val_attach_eq_add_sum {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (choices : B → Finset M) (hM : ∀ b, (choices b).Nonempty) :
    ψ.val (T.attachLabels node choices) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (choices b).card := by
  rw [val_eq_of_mutual_local_restrictions ψ (attachLabels_le_outerProduct T node choices _) (outerProduct_le_attachLabels T node choices _),
    val_gradedOuterProduct ψ h0 (labelCopy_ne_zero node hM) y pos, val_labelCopy_eq_sum ψ node pos hM]

theorem nodeCost_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (val_mono2 ψ (LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.abelianProd (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, applyKernel, StructuralData.binaryCopy]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact ite_one_zero_and_eq_mul (by tauto)

theorem nodeCost_comp_surjective {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (nodeCost_comp_le ψ b pos f) ?_
  have := nodeCost_comp_le ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem g_le_nodeCost {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [TensorValuation.g, GradedValuation.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.preservesRelation2 (diagonalIndicator (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact nonneg2 ψ _ _
  have he : diagonalIndicator (A := Bool) (univ : Finset A) =
      (StructuralData.binaryCopy b A).weightedContraction (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [StructuralData.weightedContraction, prod_const_one, one_mul, StructuralData.binaryCopy]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [diagonalIndicator, mem_univ, true_implies, forall_const, Function.update_self]
      exact ite_eq_of_iff ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact height_le_pow_mul_sum ψ _ pos _ _)

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
