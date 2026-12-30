module

public import AbcConjecture.Foundations.Tiling.AdditiveLaws.SystemMonoid
public import AbcConjecture.Foundations.Tiling.AdditiveLaws.GrothendieckGroup
public import AbcConjecture.Foundations.Preliminaries.Tiling.Local

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.AdditiveLaws

variable {ρ κ ρ' κ' : Type} {I : Finset Bit} {E : Finset ℝ} {q J : SysFun Bit} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : Sys Bit ρ κ}
  {s' : Sys Bit ρ' κ'}

theorem rel_cls (hq : LawMono I E q) (hs : s.Valid (Local I E)) (hs' : s'.Valid (Local I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Sys Bit ρ₁ κ₁), t.Valid (Local I E) →
      q (s.sum t) ≤ q (s'.sum t) + c) : Rel (onCls q) (cls hs) (cls hs') c := fun u =>
  u.ind fun ht => by
    rw [cls_add, cls_add, onCls_cls hq, onCls_cls hq]
    exact h _ ht

theorem exists_diag (hs : s.Valid (Local I E)) : ∃ (x : ρ → LeveledPartitionParty Bit) (β : ρ → ℝ) (hx : ∀ j, Local I E (x j)),
    ∀ q : SysFun Bit, LawMono I E q → Rel (onCls q) (cls (valid_diag hx β)) (cls hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => rel_cls hq _ _ fun t ht => ?_⟩
  have h : Along (Sys.diag (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact Along.le hq (valid_sum (valid_diag (fun j => hs.1 _) _) ht) (valid_sum hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.sum (Along.refl t))

theorem rel_mono (hq : LawMono I E q) (hs : s.Valid (Local I E)) (hs' : s'.Valid (Local I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (hv : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : Rel (onCls q) (cls hs') (cls hs) 0 := by
  classical
  refine rel_cls hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.sum t) (s'.sum t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (valid_sum hs ht) (valid_sum hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [Sys.sum, Sys.block, Matrix.fromBlocks_multiply, hv]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra hne
        exact hi (Matrix.one_apply_ne hne)
      exact ⟨rfl, le_rfl⟩

theorem rel_tri (hq : LawMono I E q) (htri : LawTri I E q) (hs : s.Valid (Local I E)) (hs' : s'.Valid (Local I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.block u s').Valid (Local I E)) :
    Rel (onCls q) (cls (valid_sum hs hs')) (cls hu) 0 := by
  refine rel_cls hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : Along ((s.block u s').sum t) (s.block (Matrix.fromCols u 0) (s'.sum t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have hv : (s.block (Matrix.fromCols u 0) (s'.sum t)).Valid (Local I E) := by
    refine ⟨(valid_sum hs (valid_sum hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (valid_sum hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (iso_assoc s s' t).eq hq (valid_sum (valid_sum hs hs') ht) (valid_sum hs (valid_sum hs' ht)),
    Iso.eq hq (valid_sum hu ht) hv ⟨_, _, hiso⟩]
  exact htri _ _ _ hs (valid_sum hs' ht) hv

theorem prime_sum [DecidableEq κ] (hprime : LawPrime I E q ℓ) (hs : s.Valid (Local I E))
    (hs' : s'.Valid (Local I E)) {i : κ} (hi : (s.mulCol i ℓ 1).Valid (Local I E)) :
    q ((s.mulCol i ℓ 1).sum s') = q (s.sum s') := by
  classical
  have e : (s.mulCol i ℓ 1).sum s' = (s.sum s').mulCol (.inl i) ℓ 1 := by
    simp only [Sys.sum, Sys.block, Sys.mulCol]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (valid_sum hs hs') (e ▸ valid_sum hi hs')

end rel

variable {Δ : Cls I E →+ ℝ} (hΔ : ∀ a b c, Rel (onCls q) a b c → Δ a ≤ Δ b + c)

theorem lawAdd_ofCls (Δ : Cls I E →+ ℝ) : LawAdd I E (ofCls Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [ofCls_eq _ (valid_sum hs hs'), ofCls_eq _ hs, ofCls_eq _ hs', ← cls_add, map_add]

include hΔ

theorem eq_of_sum_eq (hq : LawMono I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : Sys Bit ρ κ}
    (h₁ : s₁.Valid (Local I E)) (h₂ : s₂.Valid (Local I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Sys Bit ρ₁ κ₁), t.Valid (Local I E) →
      q (s₁.sum t) = q (s₂.sum t) + c) : ofCls Δ s₁ = ofCls Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (rel_cls hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (rel_cls hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [ofCls_eq _ h₁, ofCls_eq _ h₂]
  linarith

theorem sum_eq_of_sum_eq (hq : LawMono I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (h₁ : s₁.Valid (Local I E)) (h₂ : s₂.Valid (Local I E))
    (hs' : s'.Valid (Local I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Sys Bit ρ₁ κ₁), t.Valid (Local I E) →
      q (s₁.sum t) = q (s₂.sum t) + c) : ofCls Δ (s₁.sum s') = ofCls Δ (s₂.sum s') + c := by
  have e₁ : ofCls Δ (s₁.sum s') = ofCls Δ s₁ + ofCls Δ s' := lawAdd_ofCls Δ _ _ h₁ hs'
  have e₂ : ofCls Δ (s₂.sum s') = ofCls Δ s₂ + ofCls Δ s' := lawAdd_ofCls Δ _ _ h₂ hs'
  rw [e₁, e₂, eq_of_sum_eq hΔ hq h₁ h₂ h, add_right_comm]

theorem ofCls_le (hq : LawMono I E q) (hsub : LawSub I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) : ofCls Δ s ≤ q s := by
  have h : Rel (onCls q) (cls hs) 0 (q s) := fun u => u.ind fun ht => by
    rw [zero_add, cls_add, onCls_cls hq, onCls_cls hq, add_comm]
    exact hsub _ _ hs ht
  rw [ofCls_eq _ hs]
  simpa using hΔ _ _ _ h

theorem shared_ofCls (hq : Shared I E q J ℓ) (hsub : LawSub I E q) : Shared I E (ofCls Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ hv hm := by
    beta_reduce
    rw [ofCls_eq _ hs, ofCls_eq _ hs']
    simpa using hΔ _ _ _ (rel_mono hq.mono hs hs' h₁ h₂ hv hm)
  tri s u s' hs hs' hu := by
    beta_reduce
    rw [ofCls_eq _ (valid_sum hs hs'), ofCls_eq _ hu]
    simpa using hΔ _ _ _ (rel_tri hq.mono hq.tri hs hs' hu)
  prime s i hs hi := by
    simpa using eq_of_sum_eq hΔ hq.mono hi hs (c := 0) fun t ht => by rw [prime_sum hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have hv : (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).Valid (Local I E) := ⟨fun i => local_move (hs.1 i) hg, hs.2⟩
    simpa using sum_eq_of_sum_eq hΔ hq.mono hv hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have hv : (s.mapLeveledPartitionParty fun x => x.add x').Valid (Local I E) := ⟨fun i => local_add (hs.1 i) hx, hs.2⟩
    simpa using sum_eq_of_sum_eq hΔ hq.mono hv hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    sum_eq_of_sum_eq hΔ hq.mono (s₁ := s.withβ fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (ofCls_le hΔ hq.mono hsub hs).trans (hq.le s hs)

end AbcFoundations.Tiling.AdditiveLaws
