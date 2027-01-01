import Continuum.StandardFilter

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code

theorem list_power (m : ModelsZF M) (a : I ∈ M) (b : X ∈ M) (l : Lists M I X) :
    Lists M (space M I) (space M X) := by
  obtain ⟨F,f,u,c⟩ := l
  let P := fun (A B : Z) => ∀ x ∈ X, x ∈ B ↔ ∃ i ∈ A, pair i x ∈ F
  let Q := filterPairs (prod (space M I) (space M X)) P
  have q : Q ∈ M := by
    have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
        ∀ x ∈ v (some (some (some 0))), x ∈ v none ↔
          ∃ i ∈ v (some none), pair i x ∈ v (some (some (some 1)))) := by firstOrder
    exact Long.filter_in m (m.product (m.power _ a) (m.power _ b)) e
      (i := ![X,F]) (by intro i; fin_cases i; exact b; exact f) (fun _ _ _ => Iff.rfl)
  refine ⟨Q,q,?_,?_⟩
  · intro A B C i j
    obtain ⟨p,u⟩ := pair_filterPairs.mp i
    obtain ⟨r,v⟩ := pair_filterPairs.mp j
    ext x
    exact ⟨fun k => (v x ((in_space.mp (pair_mem_prod.mp p).2).1 k)).mpr
      ((u x ((in_space.mp (pair_mem_prod.mp p).2).1 k)).mp k),
      fun k => (u x ((in_space.mp (pair_mem_prod.mp r).2).1 k)).mpr
      ((v x ((in_space.mp (pair_mem_prod.mp r).2).1 k)).mp k)⟩
  intro Y y
  obtain ⟨s,k⟩ := in_space.mp y
  have v : Recovery.encoded I Y F ∈ space M I :=
    in_space.mpr ⟨sep_subset,Recovery.encoded_mem m a k f⟩
  refine ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v,y⟩,?_⟩⟩
  intro x _
  constructor
  · intro t
    obtain ⟨i,w,h⟩ := c x (s t)
    exact ⟨i,mem_sep.mpr ⟨w,x,t,h⟩,h⟩
  rintro ⟨i,w,h⟩
  obtain ⟨_,z,r,e⟩ := mem_sep.mp w
  exact u e h ▸ r

def Diagram (I T F A : Z) :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ T, ∀ y ∈ T, pair i x ∈ F → pair j y ∈ F →
    (pair i j ∈ A ↔ x ∈ y)

theorem diagram (m : ModelsZF M) (k : I ∈ M) (a : T ∈ M) (f : F ∈ M)
    (u : UniqueValues F) :
    ∃ A ∈ space M (prod I I), Diagram I T F A := by
  let P := fun i j => ∃ x ∈ T, ∃ y ∈ T, pair i x ∈ F ∧ pair j y ∈ F ∧ x ∈ y
  let A := filterPairs (prod I I) P
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      ∃ x ∈ v (some (some (some 0))), ∃ y ∈ v (some (some (some 0))),
        pair (v (some none)) x ∈ v (some (some (some 1))) ∧
        pair (v none) y ∈ v (some (some (some 1))) ∧ x ∈ y) := by firstOrder
  have h : A ∈ M := Long.filter_in m (m.product k k) e (i := ![T,F])
    (by intro i; fin_cases i; exact a; exact f) (fun _ _ _ => Iff.rfl)
  refine ⟨A,in_space.mpr ⟨sep_subset,h⟩,?_⟩
  intro i b j c x s y t g r
  rw [pair_filterPairs]
  constructor
  · rintro ⟨_,v,_,w,_,p,q,o⟩
    exact u p g ▸ u q r ▸ o
  exact fun o => ⟨pair_mem_prod.mpr ⟨b,c⟩,x,s,y,t,g,r,o⟩

end
end CanonicalContinuum.Star
