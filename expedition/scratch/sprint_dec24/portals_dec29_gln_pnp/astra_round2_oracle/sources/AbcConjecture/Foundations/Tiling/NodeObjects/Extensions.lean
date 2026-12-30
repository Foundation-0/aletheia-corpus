module

public import AbcConjecture.Foundations.Tiling.NodeObjects.BoundedExtension

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem img_familyTensor_power_add (T : Fam B Z W V X) (y : V → P) (n m : ℕ) :
    Img (familyTensor (T.pw n) (T.pw m)) (Sum.elim y y) (T.pw (n + m)) y :=
  (img_familyTensor_product ..).trans <| Img.reads (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (Reads.of_map (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [Fam.kr, kr, Fam.pw, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem img_power_one (T : Fam B Z W V X) (y : V → P) : Img T y (T.pw 1) y :=
  Img.reads (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (Reads.of_map (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [Fam.pw]

theorem family_power_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.pw n ≠ 0 :=
  prodF_ne_zero (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : PFun P₀} (hG0 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hG0 hG

theorem exists_ext_new {J : Type} [Fintype J] (p₀ : P₀) {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → LocalAtNew y φ → evalNew y φ ((T.pw n).close u θ) ≠ 0 →
      F.val (at' (evalNew y φ ((T.pw n).close u θ)) (old p₀ y)) ≤ n * s) :
    ∃ ψ : NodeObjectPoint (P₀ ⊕ J) B G, ψ.Extends F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → Obj (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.pw n, y⟩, n * s)
  have b : Bounds F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, family_power_ne_zero h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, img_familyTensor_power_add T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : Img (T.pw 0) y (scal B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          Img.reads (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [Fam.pw, scal, Fam.ofTen]
        obtain ⟨u, θ, φ, -, -, hle⟩ := img_normal F p₀ (Img.trans H e) hR
        rw [F.onePlace (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, hne, hle⟩ := img_normal F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ hne)
  obtain ⟨ψ, hψ, hb⟩ := exists_ext p₀ hG0 hG b
  exact ⟨ψ, hψ, (img_le ψ (img_power_one T y)).trans ((hb _ ⟨1, rfl⟩ (family_power_ne_zero h0 1)).trans_eq (by simp [o]))⟩

omit hG0 hG in
theorem evalNew_empty (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    evalNew (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [evalNew, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit hG0 hG in
theorem img_withList_mul {M' : Type} [Fintype M] [Fintype M'] (T : Fam B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (Mb : B → Finset M) (Mb' : B → Finset M') :
    Img (familyTensor ((T.pw n).withList node Mb) ((T.pw m).withList node Mb')) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.pw (n + m)).withList node fun b => Mb b ×ˢ Mb' b) (Sum.elim y pos) := by
  refine ((img_withList ..).familyTensor_right.trans (img_withList ..).familyTensor_left).trans (Img.trans ?_ (img_of_withList ..))
  refine Img.trans ?_ ((img_familyTensor_power_add T y n m).familyTensor_right.trans
    ((img_familyTensor_product ..).trans (image_label_prod node pos Mb Mb').2).familyTensor_left)
  refine Img.reads (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => glue (glue (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (glue (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem exists_ext_list [Nonempty V] {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, ListBound F (T.pw n) y node pos (n * s) r) :
    ∃ ψ : NodeObjectPoint P₀ B G, ψ.Extends F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (Mb : B → Finset M), Obj (P₀ ⊕ Empty) B × ℝ := fun n M _ Mb =>
    (⟨_, _, _, _, (T.pw n).withList node Mb, y'⟩, n * s + ∑ b, r b * Real.log (Mb b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {Mb : B → Finset M}, (∀ b, (Mb b).Nonempty) →
      (T.pw n).withList node Mb ≠ 0 := fun n M _ Mb hM =>
    (img_of_withList _ node Mb y').ne_zero (familyTensor_ne_zero (family_power_ne_zero h0 n) (listFamily_ne_zero node hM))
  have b : Bounds F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (Mb : B → Finset M),
      (∀ b, (Mb b).Nonempty) ∧ w = o n M Mb} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, Mb, hM, rfl⟩ _ ⟨m, M', _, Mb', hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => Mb b ×ˢ Mb' b,
        fun b => (hM b).product (hM' b), rfl⟩,
        img_withList_mul T _ node _ n m Mb Mb', le_of_eq ?_⟩
      have e : ∀ b, Real.log (Mb b ×ˢ Mb' b).card = Real.log (Mb b).card + Real.log (Mb' b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, Mb, hM, rfl⟩ R hR H
      have H' : Img (Fam.ofTen B R.T) (Sum.inl ∘ R.y) ((T.pw n).withList node Mb) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, hne, hle⟩ := img_normal F p₀ H' hR
      rw [evalNew_empty] at hne hle
      exact hle.trans (h n M Mb u θ hne)
  obtain ⟨ψ, hψ, hb⟩ := exists_ext p₀ hG0 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {Mb : B → Finset M}, (∀ b, (Mb b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (lab node Mb) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (Mb b).card := fun n M _ Mb hM => by
    rw [← pow, ← val_familyTensor ψ (family_power_ne_zero h0 n) (listFamily_ne_zero node hM)]
    exact (img_le ψ (img_of_withList ..)).trans (hb _ ⟨n, M, _, Mb, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.comap Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (Mb := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := nonneg ψ (lab node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (Mb := bitList b) fun b' => ⟨false, by unfold bitList; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [bitList, hb]) (by simp)] at this
    rw [NodeObjectPoint.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (img_le ψ (img_bitAt node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [bitList]))

end AbcFoundations.Tiling.NodeObjects
