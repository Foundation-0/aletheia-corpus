module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Star
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BlockIndexBit := Bool ⊕ Unit → F

def code (b : BlockIndexBit) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : BlockIndexBit) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def allowed (act : Prop) (b : BlockIndexBit) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_F {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma sum_blockIndexBit {K : Type} [AddCommMonoid K] (f : BlockIndexBit → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → WeightRing) (act : Prop)
def xt (s : UseState) : WeightRing :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else ind (s = none)
def xb (b : BlockIndexBit) : WeightRing := ind (allowed act b) * if act then ψ (code b) else 1

variable {ψ act}
lemma tri_xt {D i : ℕ} {p : UseSizes} {I : Prop}
    (h : Tri D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    Tri D i p (act → I) (xt ψ act) := by
  unfold xt
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using Tri.idle p

lemma crossingTerm_eq_sum_blockIndexBit (s : UseState) :
    xt ψ act s = ∑ b : BlockIndexBit, ind (∀ c, b (.inl c) = ind (s = some c)) * xb ψ act b := by
  rw [sum_blockIndexBit]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_F, xt, xb, allowed, valid, code, ha, funext_iff]

lemma xb_eq_zero_of_both_one {b : BlockIndexBit} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : xb ψ act b = 0 := by
  have : ¬ allowed act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [xb, this]

lemma flag_of_code {b : BlockIndexBit} (h : (code b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold code at h; split_ifs at h <;> simp_all

end
end AbcFoundations.Diagonal.Splitting.Star
