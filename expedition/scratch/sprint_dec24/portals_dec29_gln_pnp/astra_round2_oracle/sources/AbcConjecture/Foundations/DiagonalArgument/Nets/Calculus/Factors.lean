module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Defs

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open W (F)
noncomputable section

def Fac.sub [V : Val] (f : Fac) (φ : Ar → F → F) : Fac :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma Fac.ev_sub [V : Val] (f : Fac) (φ : Ar → F → F) (v : Ar → F) :
    (f.sub φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma Fac.exists_lift {V V' : Val} (h : V.ValuesSubset V') (f : @Fac V) :
    ∃ (f' : @Fac V') (r : @Ar V' → @Ar V), ∀ v, @Fac.ev V' f' (fun t => v (r t)) = @Fac.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, hvar, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [Fac.ev, Sum.elim_inl, Sum.elim_inr, hvar, hφ, e.injective.extend_apply]

lemma Val.nil_le (V : Val) : Val.nil.ValuesSubset V := fun t => t.elim

end
end AbcFoundations.Diagonal
