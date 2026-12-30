module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.MarkedEntries
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem weightedValue_le_of_projection_substitution (φ : IntegralFunctional V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.letterWeightedValue S ws ≤ φ.letterWeightedValue T wt := by
  have h : IsWeightMonotoneDegeneration S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (IsWeightMonotoneDegeneration.refl _ _).comap f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.letterWeightedValue_le_of_forall_parts h0 fun n τ hp => φ.val_add_le_weightedValue_of_degeneration (IsWeightMonotoneDegeneration.part (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.pw n

structure Net (V : Type) : Type 1 where
  U : Type
  X : Type
  [finU : Fintype U]
  [finX : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] Net.finU Net.finX

namespace Net
variable (N : Net V)

def netTensor (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem ten_l_eq_c (u : N.U) : N.netTensor (N.l u) = N.c u := by
  rw [netTensor, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem exists_pureTripleTensor {z : V → N.X} (h : N.netTensor z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, of_ite_ne hu⟩

variable {N} in
theorem netTensor_ne_zero (h : ∃ u, N.c u ≠ 0) : N.netTensor ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.ten_l_eq_c u ▸ hu⟩

def val (φ : IntegralFunctional V) (o : V) (w : N.X → ℝ) : ℝ := φ.letterWeightedValue N.netTensor fun v a => if v = o then w a else 0

variable {N} {N' : Net V} (φ : IntegralFunctional V) (o : V)

private theorem sum_wt {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem val_le_add (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.weightedValue_le_add_of_support (netTensor_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := exists_pureTripleTensor hx
  rw [sum_wt, sum_wt]
  exact h u

theorem val_le (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have hkey (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have hprod (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (hkey x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, hv⟩ := not_forall.1 (mt (hkey x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 hv, Int.cast_zero])
  refine φ.weightedValue_mono_integer_table A (fun x => ?_) (netTensor_ne_zero h0) fun x z hz hx => ?_
  · have h1 : tensorImage (fun v a b => (A v a b : ℚ)) N.netTensor x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [tensorImage, netTensor, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, netTensor]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [hprod, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [hprod, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := exists_pureTripleTensor hz
    obtain ⟨u', rfl, rfl⟩ := (hkey x u).1 hx
    rw [sum_wt, sum_wt]
    exact hw u'

theorem val_eq (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (val_le φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (val_le φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem val_eq_of_supp (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : Net V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have hten : N₀.netTensor = N.netTensor := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (val_eq (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.letterWeightedValue · _) hten)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem cat_inj : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : Net V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.cat_inj b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem marked_l (p : (N.cat b ho m₀).U) :
    marked (fun _ => b) o S m₀ N.netTensor ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.netTensor (N.l u) * (if b (N.l u o) then unitOn S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [ten_l_eq_c]
  split_ifs with h1 h2
  · rw [unitOn, ite_eq_left fun u hu v hv => by simp [hu, hv], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem cat_ten_eq_marked (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).netTensor x = marked (fun _ => b) o S m₀ N.netTensor x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [marked_l, ten_l_eq_c]
    rfl
  have h1 : (N.cat b ho m₀).netTensor x = 0 := by_contra fun h' => h (exists_pureTripleTensor h')
  refine h1.trans (Eq.symm (by_contra fun hne => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hne
  obtain ⟨u, hu⟩ := exists_pureTripleTensor h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with hv
    · exact of_ite_ne h3 v hv o ho
    · exact hx v hv (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((of_ite_ne h3 v).trans (ite_self _).symm)⟩

include hb in
theorem val_cat (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.netTensor x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := exists_pureTripleTensor hx
    exact hb u v
  have h1 := weightedValue_marked_eq (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (netTensor_ne_zero h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine weightedValue_le_of_projection_substitution φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_ten_eq_marked ho m₀ hb x hx) (fun x hx => by_contra fun hne => hx ?_)
      (netTensor_ne_zero ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := exists_pureTripleTensor hne
    exact fun v hv _ => ite_eq_right hv
  · refine φ.weightedValue_comap_le (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (marked_ne_zero (netTensor_ne_zero h0)) fun _ _ => le_rfl
    rw [cat_ten_eq_marked ho m₀ hb _ fun v hv hm => ite_eq_left ⟨hv, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hne => ?_)
    have h2 := hb' _ hne
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact ite_iff (forall₂_congr fun u hu => forall₂_congr fun v hv => by simp [hu, hv])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact ite_iff (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases hv : v = o <;> simp [hv]

end cat
end Net
end AbcFoundations.Tiling.TileContexts
