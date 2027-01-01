import V3Reflection.Enhance
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open CanonicalContinuum.Arithmetic

theorem Ideal.iff_join (_m : ModelsZF M) (a : I ∈ M) (s : I ⊆ reals M)
    (n : I.Nonempty) (d : ∀ ⦃x y⦄, x ∈ I → Computes x y → y ∈ I) :
    Ideal M I ↔ ∀ p q : Stream, playZ p ∈ I → playZ q ∈ I → playZ (zipped p q) ∈ I := by
  constructor
  · exact fun h _ _ b c => h.zip b c
  intro j
  refine ⟨a,s,n,d,?_⟩
  intro x y b c
  obtain ⟨p,_,rfl⟩ := as_play (s b)
  obtain ⟨q,_,rfl⟩ := as_play (s c)
  exact ⟨_,j _ _ b c,zip_both p q⟩

theorem Ideal.lowerBound (m : ModelsZF M) (h : Ideal M I)
    (a : α.toZFSet ∈ M) (s : EqualSize M α.toZFSet I) : Ω₀ ≤ α := by
  obtain ⟨_,f,⟨u,c⟩,_⟩ := s
  have q : Lists M α.toZFSet I := ⟨_,f,isFunc_unique u,c⟩
  exact le_of_not_gt ((q.chain (list_nats m h) m a h.mem m.omega_mem).contra m (Branches.omega_card m))

theorem Ideal.size (m : ModelsZFC M) (h : Ideal M I) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ Ω₀ ≤ α ∧ EqualSize M α.toZFSet I := by
  obtain ⟨α,k⟩ := Collapse.size_exists m h.mem h.nonempty
  have v := k.bijection m h.mem h.nonempty
  exact ⟨_,k.mem,h.lowerBound m.1 k.mem v,v⟩

theorem ideal_bound (m : ModelsZFC M) (g : DeterminedOD M W₀) :
    ∃ t ∈ reals M, ∀ I, Ideal M I → t ∈ I →
      WinningIdeal M I ∧ ∃ α β : UniversalDet.Ord, α.toZFSet ∈ M ∧ Ω₀ ≤ α ∧
        EqualSize M α.toZFSet I ∧ Next M α β ∧ Lists M β.toZFSet (traceFamily M I) := by
  obtain ⟨t,b,p⟩ := ideal_base m.1 g
  refine ⟨_,b,fun I h j => ⟨p I h j,?_⟩⟩
  obtain ⟨α,a,e,s⟩ := h.size m
  obtain ⟨β,n⟩ := next_exists m.1 a
  exact ⟨_,_,a,e,s,n,traces m h (p I h j) a e n s⟩

end
end V3Reflection
