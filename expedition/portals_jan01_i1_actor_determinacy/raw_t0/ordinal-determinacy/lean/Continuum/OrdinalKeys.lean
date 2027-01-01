import Continuum.ParameterChoice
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

/-- The codes themselves are pairs of ordinals. We need the code of an OD
open to belong to HOD even when the open has non-OD elements. -/
def Key (M x y : Z) :=
  ∃ K ∈ M, ∃ i ∈ K, Referee.Names M K i x ∧ y = pair K i

theorem key_code (x y : ι) : Expressible (fun M v => Key M (v x) (v y)) := by
  unfold Key
  apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.conj (Referee.names_code _ _ _)
  firstOrder

def Numbered (M x y : Z) := Referee.Chosen Key M x y

theorem numbered_code (x y : ι) : Expressible (fun M v => Numbered M (v x) (v y)) :=
  Referee.chosen_code Key (@key_code) x y

theorem ordinal_hod (m : ModelsZF M) (i : x ∈ M) (h : x.IsOrdinal) : x ∈ HOD M := by
  rw [← hod m]
  exact ord_mem m i h

theorem key_hod (m : ModelsZF M) (q : Key M x y) : y ∈ HOD M := by
  obtain ⟨_,k,_,i,p,rfl⟩ := q
  have o := Listing.ordinal_iff.mp p.1
  exact (hod_zf m).ordered (ordinal_hod m k o) (ordinal_hod m (m.trans _ k i) (o.mem i))

theorem numbered_hod (m : ModelsZF M) (h : Numbered M x i) : i ∈ HOD M :=
  key_hod m h.1

theorem numbered_unique (m : ModelsZF M) (h : Numbered M x i) (w : Numbered M x j) :
    i = j :=
  Referee.chosen_unique Key m (HOD.od (numbered_hod m h)).1 (HOD.od (numbered_hod m w)).1 h w

theorem identifies (m : ModelsZF M) (h : Numbered M x i) (w : Numbered M y i) : x = y := by
  obtain ⟨K,k,_,_,a,rfl⟩ := h.1
  obtain ⟨L,_,_,_,b,g⟩ := w.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  exact Referee.names_unique m k a b

theorem number_od (m : ModelsZF M) (x₀ : OD M x) : ∃! i, i ∈ M ∧ Numbered M x i := by
  obtain ⟨K,k,i,l,q⟩ := Referee.names m x₀
  have e : Key M x (pair K i) := ⟨_,k,_,l,q,rfl⟩
  obtain ⟨j,g,r⟩ := Referee.chosen_exists Key m ⟨_,HOD.od (key_hod m e),e⟩
  exact ⟨_,⟨g,r⟩,fun _ v => numbered_unique m v.2 r⟩

structure Index (M A I : Z) : Prop where
  set : I ∈ HOD M
  entries : ∀ i, i ∈ I ↔ ∃ x ∈ A, Numbered M x i

theorem numbers (m : ModelsZF M) (a : OD M A) (o : ∀ x ∈ A, OD M x) :
    ∃ I, Index M A I := by
  obtain ⟨I,d,e⟩ := image m (od_iff.mp a) (S := Numbered M)
    (Pred.of_code m (numbered_code _ _)) (fun x i => number_od m (o x i))
  have u (i) : i ∈ I ↔ ∃ x ∈ A, Numbered M x i :=
    (e i).trans (and_iff_right_of_imp fun ⟨_,_,v⟩ => (HOD.od (numbered_hod m v)).1)
  exact ⟨I,join_hod m (od_iff.mpr d) (fun i j => by
    obtain ⟨_,_,v⟩ := (u i).mp j
    exact numbered_hod m v),u⟩

end
end CanonicalContinuum.Parameters
