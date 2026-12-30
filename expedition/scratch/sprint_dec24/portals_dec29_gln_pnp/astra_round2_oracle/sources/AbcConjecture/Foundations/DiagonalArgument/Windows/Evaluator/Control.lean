module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.ComputedFunctions

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil
variable {ι : Type} {l kb : ℕ}

lemma fn_shift (sh : Fin l → ι) (u : Bits l → ι) :
    Fn (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have look := plainNet_table_lookup (ι := ι ⊕ Bits l) (σ := l + 1) (J := Bits l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (Lit.var (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => Lit.var (.inr p)) fun p _ => Lit.var (.inl (u p))
  refine look.mono (by simp) fun x => ind_congr ?_
  simp only [funext_iff, forall_const]
  rfl

lemma fn_ind_eq_code (oh : Fin kb → ι) (c : Fin kb → F) :
    Fn (5 * kb + 1) fun x (_ : Unit) => ind ((fun i => x (oh i)) = c) := by
  have cmp := Diagonal.NetAux.cmp_aux kb (ι := ι ⊕ Unit) (a := fun x i => x (.inl (oh i)) - c i) (b := fun _ => 0)
    (fun i => (Lit.var (Sum.inl (oh i))).map (· - c i)) (fun _ => Lit.const _) (Lit.const 1) (Lit.var (.inr ()))
  refine plainNet_congr cmp fun x => ind_congr ?_
  have zero : nv (0 : Fin kb → F) = 0 := by simp [binaryValue_eq_sum]
  have gate : nv (fun i => x (.inl (oh i)) - c i) = nv (0 : Fin kb → F) ↔ (fun i => x (.inl (oh i))) = c := by
    simp only [binaryValue_injective.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, eq_ind, Unique.forall_iff]

end
end AbcFoundations.Diagonal
