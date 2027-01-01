import Continuum.IdealPath

namespace CanonicalContinuum.Star.Iterate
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
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}
variable {S : Z}

theorem labels (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ) : Long.LabelSet M Κ := by
  have e := Limit.Packing.sub a
  exact ⟨m,k,Limit.Packing.square m k a,_,e (natZ_in_omega 1),_,e (natZ_in_omega 0),
    fun h => Nat.one_ne_zero (natZ_inj.mp h)⟩

theorem add_point (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ)
    (t : T ∈ M) (s : T.IsTransitive) (l : Lists M Κ T)
    (v : x ∈ M) (h : x ⊆ T) : x ∈ hereditary M Κ := by
  refine (member m).mpr ⟨insert x T,m.adjoin v t,?_,mem_insert_iff.mpr (.inl rfl),
    (labels m k a).adjoin t v l⟩
  intro y i z j
  apply mem_insert_iff.mpr
  apply Or.inr
  rcases mem_insert_iff.mp i with rfl|u
  · exact h j
  exact s _ u j

theorem subset_mem (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ)
    (v : x ∈ M) (h : x ⊆ Κ) : x ∈ hereditary M Κ :=
  add_point m k a k (isOrdinal_toZFSet ρ).isTransitive (Lists.idle m k) v h

theorem transitive_iff (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ)
    (s : T.IsTransitive) : T ∈ hereditary M Κ ↔ T ∈ M ∧ Lists M Κ T := by
  constructor
  · intro h
    obtain ⟨U,v,t,i,l⟩ := (member m).mp h
    exact ⟨m.trans _ v i,l.adjust (fun _ j => j) (t _ i)⟩
  exact fun h => add_point m k a h.1 s h.2 h.1 (fun _ j => j)

def Avoid (W L X : Z) :=
  ∃ C ∈ W, Omega.Closed L C ∧ ∀ x ∈ C, x ∉ X

theorem avoid_iff : Avoid M Λ X ↔ ¬ Reflection.Stationary M α X := by
  constructor
  · rintro ⟨C,c,k,p⟩ s
    obtain ⟨x,h,l⟩ := s C ((Omega.closed_iff c).mp k)
    exact p x h l
  intro h
  by_contra e
  apply h
  intro C c
  by_contra r
  exact e ⟨C,c.mem,(Omega.closed_iff c.mem).mpr c,fun x i j => r ⟨x,i,j⟩⟩

theorem avoid_absolute (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ) :
    Avoid (hereditary M Κ) Κ X ↔ Avoid M Κ X := by
  constructor
  · rintro ⟨C,c,q⟩
    exact ⟨C,(mem_sep.mp c).1,q⟩
  rintro ⟨C,c,q,h⟩
  exact ⟨C,subset_mem m k a c (fun _ j => q.1 _ j),q,h⟩

end
end CanonicalContinuum.Star.Iterate
