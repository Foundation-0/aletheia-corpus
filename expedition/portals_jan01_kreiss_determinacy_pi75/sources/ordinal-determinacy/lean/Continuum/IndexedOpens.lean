import Continuum.OrdinalKeys
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

def Extends (M A i j : Z) :=
  ∃ x ∈ A, ∃ y ∈ A, Numbered M x i ∧ Numbered M y j ∧ ∀ z ∈ x, z ∈ y

def order (M A I : Z) := filterPairs (prod I I) (Extends M A)

theorem extends_code (a i j : ι) :
    Expressible (fun M v => Extends M (v a) (v i) (v j)) := by
  unfold Extends
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (numbered_code _ _)
  apply Expressible.conj (numbered_code _ _)
  firstOrder

theorem order_hod (m : ModelsZF M) (o : OD M A) (t : Index M A I) :
    order M A I ∈ HOD M := by
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), v none = pair i j ∧ Extends M (v (some 1)) i j) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply extends_code
  have k := (hod_zf m).product t.set t.set
  have s : order M A I ⊆ prod I I := by unfold order filterPairs; exact sep_subset
  apply join_hod m _ (fun _ h => (hod_zf m).trans _ k (s h))
  apply od_iff.mpr
  apply Class.capture m _ (HOD.od k).1 s
  apply ((Pred.of_code m e).constants (f := ![I,A]) (by
    intro i; fin_cases i; exact od_iff.mp (HOD.od t.set); exact od_iff.mp o)).change
  intro v _
  change (∃ i ∈ I, ∃ j ∈ I, v () = pair i j ∧ Extends M A i j) ↔ v () ∈ order M A I
  constructor
  · rintro ⟨_,u,_,w,l,p⟩
    rw [l]
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,w⟩,p⟩
  intro l
  obtain ⟨_,u,_,w,r⟩ := mem_prod.mp (s l)
  rw [r] at l
  exact ⟨_,u,_,w,r,(pair_filterPairs.mp l).2⟩

theorem order_iff (t : Index M A I) :
    relates (order M A I) i j ↔ ∃ x ∈ A, ∃ y ∈ A, Numbered M x i ∧ Numbered M y j ∧ x ⊆ y := by
  rw [relates,order,pair_filterPairs,pair_mem_prod]
  exact ⟨fun ⟨_,_,a,_,b,c,d,h⟩ => ⟨_,a,_,b,c,d,fun {_} => h _⟩,
    fun ⟨_,a,_,b,c,d,h⟩ => ⟨⟨(t.entries _).mpr ⟨_,a,c⟩,(t.entries _).mpr ⟨_,b,d⟩⟩,
      _,a,_,b,c,d,fun _ i => h i⟩⟩

theorem present (m : ModelsZF M) (o : OD M A) (t : Index M A I) :
    Base (HOD M) I (order M A I) := by
  refine ⟨hod_zf m,t.set,order_hod m o t,by unfold order filterPairs; exact sep_subset,?_,?_⟩
  · intro i k
    obtain ⟨_,x,y⟩ := (t.entries i).mp k
    exact (order_iff t).mpr ⟨_,x,_,x,y,y,fun _ h => h⟩
  intro i j k a b
  obtain ⟨_,x,_,_,c,d,f⟩ := (order_iff t).mp a
  obtain ⟨_,_,_,z,e,g,q⟩ := (order_iff t).mp b
  obtain rfl := identifies m d e
  exact (order_iff t).mpr ⟨_,x,_,z,c,g,fun _ h => q (f h)⟩

end
end CanonicalContinuum.Parameters
