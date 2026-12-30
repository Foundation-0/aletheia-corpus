module

public import AbcConjecture.Foundations.Tiling.NodeObjects.Restriction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : NodeObjectPoint P B G)

theorem ite_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem ite_iff_and {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem ite_iff_mul {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem Img.reads_mul [Fintype V'] {S : Fam B Z' W' V' X'} {T : Fam B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : Reads y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : Img S y' T y := by
  classical
  refine Img.of_labelEquiv_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.prod univ (L := fun v x _ => a v (x v))
    fun v _ => LocAt.loc (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, kernelMap_substitution_apply]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem Img.of_injOn [Nonempty Z'] {S : Fam B Z' W' V' X'} {T : Fam B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then kernelImage K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    Img S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← stepBy_fmap]
  funext z w x
  simp only [h, stepBy, fmap, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def lab (node : A → B) (Mb : B → Finset M) : Fam B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ Mb b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem listFamily_ne_zero (node : A → B) {Mb : B → Finset M} (h : ∀ b, (Mb b).Nonempty) : lab node Mb ≠ 0 := by
  choose z hz using h
  exact fam_ne_zero.2 ⟨z, default, fun a => z (node a), by simp [lab, hz]⟩

theorem img_withList (T : Fam B Z W V X) (node : A → B) (Mb : B → Finset M) (y : V ⊕ A → P) :
    Img (T.withList node Mb) y (familyTensor T (lab node Mb)) y :=
  Img.reads (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => ite_iff_mul Iff.rfl

theorem img_of_withList (T : Fam B Z W V X) (node : A → B) (Mb : B → Finset M) (y : V ⊕ A → P) :
    Img (familyTensor T (lab node Mb)) y (T.withList node Mb) y :=
  Img.reads (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (ite_iff_mul Iff.rfl).symm

theorem img_listFamily_of_card_le {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {Mb : B → Finset M} {Mb' : B → Finset M'} (h : ∀ b, (Mb b).card ≤ (Mb' b).card) :
    Img (lab node Mb) pos (lab node Mb') pos := by
  classical
  choose j hm hj using fun b => (Mb b).finite_toSet.exists_injOn_of_encard_le (t := (Mb' b : Set M'))
    (by simpa using h b)
  refine Img.of_injOn j (fun b => Mb b) hj id ((Loc.prod univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ Mb (node a) then (1 : ℚ) else 0) fun a _ =>
    LocAt.loc (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (Reads.of_map (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [kernelMap_substitution_apply]
  simp only [lab, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ Mb b
  · have hz' : ∀ b, j b (z b) ∈ Mb' b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine ite_iff ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem image_label_prod {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (Mb : B → Finset M)
    (Mb' : B → Finset M') :
    Img (lab node fun b => Mb b ×ˢ Mb' b) pos ((lab node Mb).kr (lab node Mb')) pos ∧
      Img ((lab node Mb).kr (lab node Mb')) pos (lab node fun b => Mb b ×ˢ Mb' b) pos := by
  have key : ∀ z w w' x, (lab node fun b => Mb b ×ˢ Mb' b) z w x = (lab node Mb).kr (lab node Mb') z w' x := by
    intro z w w' x
    refine ite_iff_and ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨Img.reads (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    Img.reads (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def bitList (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_bitList {b : B} {z : B → Bool} : (∀ b', z b' ∈ bitList b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [bitList, h]

theorem img_bitAt (node : A → B) (pos : A → P) (b : B) :
    Img (Fam.bitAt b {a // node a = b}) (fun a => pos a) (lab node (bitList b)) pos := by
  refine Img.reads (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [Fam.bitAt, lab, mem_bitList, Equiv.refl_apply]
    refine ite_iff (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem img_listFamily_bitList_bitAt (node : A → B) (pos : A → P) (b : B) :
    Img (lab node (bitList b)) pos (Fam.bitAt b {a // node a = b}) fun a => pos a := by
  classical
  refine Img.reads_mul (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (Reads.of_map (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [Fam.bitAt, lab, mem_bitList, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine ite_iff_and ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem le_of_const {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem eq_log_of_mul (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have pw : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) l2.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ l2.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have b1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have b2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [pw _ _ two_pos, pw _ _ hk] at a1 a2
    push_cast at a2 b1 b2
    rw [Real.log_pow, Real.log_pow] at b1 b2
    push_cast at b2
    exact ⟨j, a1, a2, b1, b2⟩
  refine le_antisymm (le_of_const (C := μ 2) fun n => ?_) (le_of_const (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, b1, -⟩ := key n
    have := mul_le_mul_of_nonneg_left b1 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, b2⟩ := key n
    have := mul_le_mul_of_nonneg_left b2 hc
    rw [e2] at a1 ⊢; linarith

def stdList (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_stdList (m : B → ℕ) (b : B) : (stdList m b).card = m b := by simp [stdList]

theorem val_listFamily_congr_card {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {Mb : B → Finset M} {Mb' : B → Finset M'} (h : ∀ b, (Mb b).card = (Mb' b).card) :
    ψ.val (lab node Mb) pos = ψ.val (lab node Mb') pos :=
  img_eq ψ (img_listFamily_of_card_le node pos fun b => (h b).le) (img_listFamily_of_card_le node pos fun b => (h b).ge)

theorem val_listFamily_eq_sum_mul_log_card (node : A → B) (pos : A → P) {Mb : B → Finset M} (hM : ∀ b, (Mb b).Nonempty) :
    ψ.val (lab node Mb) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (Mb b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((img_le ψ ?_).trans (val_scal ψ 1 Empty.elim).le) (nonneg ..)
    refine Img.of_labelEquiv_kernel (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.one fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [lab, kernelImage, scal, Fam.ofTen]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (lab node (stdList m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → lab node (stdList m) ≠ 0 := fun h =>
    listFamily_ne_zero node fun b => card_pos.1 (by rw [card_stdList]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← img_eq ψ (image_label_prod ..).1 (image_label_prod ..).2]
    exact val_listFamily_congr_card ψ node pos fun b => by simp [card_stdList]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    img_le ψ (img_listFamily_of_card_le node pos fun b => by simpa only [card_stdList] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := eq_log_of_mul (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, NodeObjectPoint.I, img_eq ψ (img_bitAt node pos b) (img_listFamily_bitList_bitAt node pos b)]
    congr 2
    refine val_listFamily_congr_card ψ node pos fun b' => ?_
    rw [card_stdList, Pi.mulSingle_apply, bitList]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (Mb b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [val_listFamily_congr_card ψ node pos fun b => (card_stdList (fun b => (Mb b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem val_withList {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (Mb : B → Finset M) (hM : ∀ b, (Mb b).Nonempty) :
    ψ.val (T.withList node Mb) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (Mb b).card := by
  rw [img_eq ψ (img_withList ..) (img_of_withList ..), val_familyTensor ψ h0 (listFamily_ne_zero node hM), val_listFamily_eq_sum_mul_log_card ψ node pos hM]

theorem I_nonneg (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (nonneg ..) (Real.log_pos one_lt_two).le

theorem I_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (img_le ψ ?_) (Real.log_pos one_lt_two).le
  refine Img.of_labelEquiv_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.prod univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    LocAt.loc (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [kernelImage, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [Fam.bitAt, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact ite_iff and_comm
  · rw [Fam.bitAt, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem I_comp_eq {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (I_comp_le ψ b pos f) ?_
  have := I_comp_le ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem g_le_I {F : PFun P} (hF : ψ.Extends F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [PFun.g, F.onePlace _ _ fun u => isEmptyElim u, zero_div]
    exact I_nonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : unitOn (A := Bool) (univ : Finset A) = (Fam.bitAt b A).close (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [Fam.close, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [unitOn, Fam.bitAt, mem_univ, forall_const, Pi.single_eq_same]
      exact ite_iff ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact close_le ..

end AbcFoundations.Tiling.NodeObjects
