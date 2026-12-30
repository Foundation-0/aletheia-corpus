module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.ClosStages
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {ι κ A G Q J J' Kt Kt' Kv : Type} {T s : ℕ}

lemma pairCheckIndicator_eq_of_embedding {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ Kt) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ Kt') ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : PairCheckIndicator y' = PairCheckIndicator y := by
  refine (pairCheckIndicator_eq_prod_of_cover (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def padInstance (e : J → J') (e' : Kt → Kt') (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) : J' × ((Bool ⊕ Kt') ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : Kt → Kt'} {y y' : J × ((Bool ⊕ Kt) ⊕ Kv) → F}
lemma padInstance_apply (he : e.Injective) (he' : e'.Injective) (j t) :
    padInstance e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap he').sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_eq_of_padInstance_active {j} (h : padInstance e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [padInstance, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma padInstance_tag_eq_iff (he : e.Injective) (he' : e'.Injective) (i j) :
    (∀ k, padInstance e e' y (e i, .inl (.inr k)) = padInstance e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (padInstance_apply he he' i (.inl (.inr k))).symm.trans ((h _).trans (padInstance_apply he he' j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (padInstance_apply he he' i (.inl (.inr t))).trans ((h _).trans (padInstance_apply he he' j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) i, padInstance e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma cred_lit {f : (Bits T → ι → F) → WeightRing} {g : (Bits T → κ → F) → WeightRing} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, Lit (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : CRed 1 0 1 f g := by
  have z : Lit fun x : ι ⊕ Unit → F => x (.inr ()) := .var _
  refine ⟨Unit, inferInstance, _, r, by simp, HasAdviceCoverNet.loc (isPlainNet_one_ind z z z fun a _ _ => a = 0),
    fun x => IsSignOrZero.prod fun _ => IsSignOrZero.ind _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_ind' (0 : Bits T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_ind]
  exact congrArg (· * _) (ind_congr (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype Kt] [Fintype Kt']

lemma cred_prT_of_card_le (hJ : card J ≤ card J') (hK : card Kt ≤ card Kt') :
    CRed 1 0 1 (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Q) (J := J') (Kt := Kt') (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJ
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine cred_lit (fun x p => padInstance e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => lit_extend₂ _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (pairCheckIndicator_eq_of_embedding (y' := padInstance e e' fun o => x g (q, o)) e.injective (fun j => exists_eq_of_padInstance_active) ?_ ?_ ?_).symm
  · exact fun j b => padInstance_apply e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => padInstance_apply e.injective e'.injective j (.inr k)
  · exact padInstance_tag_eq_iff e.injective e'.injective

lemma cred_prX_of_card_le (hJ : card J ≤ card J') :
    CRed 1 0 1 (PrX (T := T) (J := J) (Kt := Kt) (Kv := Kv)) (PrX (J := J') (Kt := Kt) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJ
  have he := e.injective
  have hi : Function.Injective (id : Kt → Kt) := Function.injective_id
  refine cred_lit (fun x => padInstance e id fun o => x (.inl o)) (fun p => lit_extend₂ _ _ _) fun x => ?_
  refine (pairCheckIndicator_eq_of_embedding (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := exists_eq_of_padInstance_active a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => padInstance_apply he hi j.2 (.inl (.inl b))
  · exact fun j k => padInstance_apply he hi j.2 (.inr k)
  · exact fun i j => padInstance_tag_eq_iff (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma cred_batch [Fintype A] [Fintype G] {f : (ι → F) → WeightRing} {g : (κ → F) → WeightRing} {L : (ι ⊕ A → F) → WeightRing}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : IsPlainNet s L) (sg : ∀ x, IsSignOrZero (L x)) (hr : ∀ n k, Lit (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    CRed (card Q * s) 0 (card Q * card A) (fun x : Bits T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : Bits T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    HasAdviceCoverNet.loc (isPlainNet_prod fun q => plainNet_rename hL (res q)), fun x => IsSignOrZero.prod fun _ => IsSignOrZero.prod fun _ => sg _,
    fun p => (hr _ _).ren _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : Bits T → Q → (A → F) → WeightRing := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_pi_prod fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_pi_prod (Ψ h)).symm.trans (sum_curry fun u => ∏ q, Ψ h q (u q)).symm

end
end AbcFoundations.Diagonal.ClosStages
