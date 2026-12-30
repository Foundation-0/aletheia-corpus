module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace TaggedWires
variable {D X Λ C Lg W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option Lg)) (op : X → C → (Λ → W) → WeightRing)

def edgeAtEndpoint (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma ow_pe_cancel (k : D) (b : Bool) (o : X) : edgeAtEndpoint π k b (pe π k b o) = o := by cases b <;> simp [edgeAtEndpoint, pe]
lemma pe_ow_cancel (k : D) (b : Bool) (v : X) : pe π k b (edgeAtEndpoint π k b v) = v := by cases b <;> simp [edgeAtEndpoint, pe]

def tagSt (Lg : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (Lg ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, edgeAtEndpoint π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def tagOp (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → WeightRing :=
  if i.2.2 < t then fun w => ind (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def newSt (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (Lg ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => tagSt π Lg v i (m i.1 (edgeAtEndpoint π i.1 i.2.1 v))
def newOp (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → WeightRing :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => tagOp cl W i (m i.1 (edgeAtEndpoint π i.1 i.2.1 v))

lemma tag_iff (v i) (t : D × X × Fin z) (b : Bool) : newSt π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (pe π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [newSt, tagSt, ow_pe_cancel, h]⟩
  rcases i with i | i
  · simp [newSt] at h
  · simp only [newSt, tagSt, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [pe_ow_cancel]⟩

lemma no_tag_iff (t : D × X × Fin z) :
    (∀ b v i, newSt π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((tag_iff ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((tag_iff ..).1 e).1⟩

lemma tag_ends (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), newSt π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, newSt π m st v i ≠ some (some (.inr (t, b))) := by
  rw [no_tag_iff]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (tag_iff ..).2 ⟨h, rfl⟩, fun p hp => ((tag_iff ..).1 hp).2⟩

lemma input_unique {o : Lg} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), newSt π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [newSt] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [newSt] using hq)
    rfl
  · simp [newSt, tagSt] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma sum_live_cells_le : ∑ v, nb (fun i : D × Bool × Fin z => i.2.2 < m i.1 (edgeAtEndpoint π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [predicateCount_prod]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (edgeAtEndpoint π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [predicateCount_eq_card_filter, Fin.card_filter_val_lt]; exact min_le_right ..

lemma count_le : nb (fun p : X × _ => newSt (z := z) π m st p.1 p.2 ≠ none) +
    nb (fun p : X × _ => newOp π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (nb (st v · ≠ none) + nb (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := sum_live_cells_le (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (nb (st v · ≠ none) + nb (op v · ≠ 1)))).trans (by omega))
  simp only [predicateCount_prod (α := X), predicateCount_sumType, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (predicateCount_mono (by simp [newSt]))
    (predicateCount_mono fun j => mt fun e => ?_)) (add_le_add (predicateCount_mono (by simp [newSt, tagSt])) (predicateCount_mono fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [newOp, Sum.elim_inl, e]
  rfl

lemma count_tag_le : nb (fun p : X × _ => ∃ t, newSt (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (sum_live_cells_le (z := z) π m)
  simp only [predicateCount_prod (α := X), predicateCount_sumType]
  exact sum_le_sum fun v _ => (add_le_add ((predicateCount_mono (by simp [newSt])).trans_eq count_false_eq_zero) le_rfl).trans
    ((zero_add _).trans_le (predicateCount_mono (by simp +contextual [newSt, tagSt])))

variable [Fintype W] [Zero W]
lemma piece (x : Lg → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, ind (∀ i, Sat (Sum.elim x fun t => y t.1) (newSt π m st v i) (w i)) * ∏ c, newOp π cl m op v c w =
      ∑ w, ind (∀ i, Sat x (st v i) (w i)) * (∏ c, op v c w) *
        ind (∀ k b (j : Fin z), j < m k (edgeAtEndpoint π k b v) → w (cl k b j) = y (k, edgeAtEndpoint π k b v, j)) := by
  have e1 : ∀ s w, Sat (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ Sat x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, Sat (Sum.elim x fun t : _ × Bool => y t.1) (tagSt π Lg v i t) w ↔
      w = if i.2.2 < t then y (i.1, edgeAtEndpoint π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold tagSt
    split_ifs <;> rfl
  rw [sum_sum_pi]
  refine sum_congr rfl fun w _ => ?_
  have e3 : ∀ (g : D × Bool × Fin z → W) (f : _ → WeightRing), ∑ u : _ → W, ind (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_ind']
  simp only [Sum.forall, newSt, newOp, Sum.elim_inl, Sum.elim_inr, e1, e2, ← ind_mul, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, e3]
  refine congrArg _ (congrArg _ ?_)
  rw [ind_congr (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (edgeAtEndpoint π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, edgeAtEndpoint π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_ind]
  refine prod_congr rfl fun i _ => ?_
  unfold tagOp
  split_ifs with e <;> simp [e]

lemma sum_tags (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (ind ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (edgeAtEndpoint π k b v) → a v (cl k b j) = y (k, edgeAtEndpoint π k b v, j)) : WeightRing) =
      ind (∀ k o (j : Fin z), j < m k o → a (pe π k false o) (cl k false j) = a (pe π k true o) (cl k true j)) := by
  refine sum_ind_uniq (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (pe π k b o) k b j (by rwa [ow_pe_cancel])
    rw [k, k, ow_pe_cancel, ow_pe_cancel]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [pe_ow_cancel] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value (x : Lg → W) :
    ∑ a : X → Λ → W, (∏ v, ind (∀ i, Sat x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      ind (∀ k o (j : Fin z), j < m k o → a (pe π k false o) (cl k false j) = a (pe π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, ind (∀ t, (∀ b v i, newSt π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, ind (∀ i, Sat (Sum.elim x fun t => y t.1) (newSt π m st v i) (w i)) *
        ∏ c, newOp π cl m op v c w := by
  simp only [piece, no_tag_iff, ← sum_pi_prod, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_tags, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => ind _), prod_ind, mul_left_comm, ind_mul]

end TaggedWires

lemma links_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have k1 : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at k1
  exact_mod_cast k1

lemma O.obs {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : O m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    IsDecodedObservable e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @isPlainNet_mono Val.nil _ _ _ _ c h2⟩

end
end AbcFoundations.Diagonal.Splitting
