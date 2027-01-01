import Continuum.IndexedOpens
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

def Lower (P R X : Z) :=
  (∀ p ∈ X, p ∈ P) ∧ ∀ p ∈ X, ∀ q ∈ P, pair q p ∈ R → q ∈ X

def opens (M P R : Z) := (space M P).sep (fun X =>
  (∃ p ∈ X, p = p) ∧ Lower P R X ∧ Generated M X)

theorem open_iff (m : ModelsZF M) :
    X ∈ opens M P R ↔ X.Nonempty ∧ Lower P R X ∧ OD M X := by
  rw [opens,mem_sep,in_space,Referee.gen_iff m]
  exact ⟨fun ⟨_,⟨_,h,_⟩,u⟩ => ⟨⟨_,h⟩,u⟩,fun ⟨⟨_,h⟩,u,o⟩ =>
    ⟨⟨fun {_} => u.1 _,o.1⟩,⟨_,h,rfl⟩,u,o⟩⟩

theorem opens_od (m : ModelsZF M) (p : OD M P) (r : OD M R) : OD M (opens M P R) := by
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      (∃ z ∈ v none, z = z) ∧ Lower (v (some 0)) (v (some 1)) (v none) ∧ Generated M (v none)) := by
    unfold Lower
    apply Expressible.conj
    · firstOrder
    apply Expressible.conj
    · firstOrder
    apply generated_code
  have d := od_iff.mp p
  have h := ((Pred.of_code (T := IsOrdinal) m e).constants (f := ![P,R]) (by
    intro i; fin_cases i; exact d; exact od_iff.mp r))
  apply od_iff.mpr
  apply Class.capture m _ (m.power _ p.1) (by unfold opens; exact sep_subset)
  exact (Pred.conj (d.power m).members h).change (fun _ _ => by rw [opens,mem_sep]; rfl)

theorem all_open (m : ModelsZF M) (p : OD M P) (a : P.Nonempty) : P ∈ opens M P R :=
  (open_iff m).mpr ⟨a,⟨fun _ i => i,fun _ _ _ h _ => h⟩,p⟩

theorem meet_open (m : ModelsZF M) (a : X ∈ opens M P R) (b : Y ∈ opens M P R)
    (i : p ∈ X) (j : p ∈ Y) : X ∩ Y ∈ opens M P R := by
  obtain ⟨_,u,d⟩ := (open_iff m).mp a
  obtain ⟨_,v,e⟩ := (open_iff m).mp b
  apply (open_iff m).mpr
  refine ⟨⟨p,mem_inter.mpr ⟨i,j⟩⟩,⟨fun _ l => u.1 _ (mem_inter.mp l).1,?_⟩,?_⟩
  · intro x h y k r
    exact mem_inter.mpr ⟨u.2 _ (mem_inter.mp h).1 _ k r,v.2 _ (mem_inter.mp h).2 _ k r⟩
  apply od_iff.mpr
  have s : Class M IsOrdinal (X ∩ Y) :=
    (Pred.conj (od_iff.mp d).members (od_iff.mp e).members).change (fun _ _ => mem_inter.symm)
  exact s.define m (m.intersection d.1 e.1)

def away (P R D : Z) := P.sep (fun p => ∀ q ∈ P, pair q p ∈ R → q ∉ D)

theorem away_iff : p ∈ away P R D ↔ p ∈ P ∧ ∀ q ∈ P, relates R q p → q ∉ D := mem_sep

theorem away_open (m : ModelsZF M) (b : Base N P R) (o : OD M P) (r : OD M R)
    (d : OD M D) (h : (away P R D).Nonempty) : away P R D ∈ opens M P R := by
  apply (open_iff m).mpr
  refine ⟨h,⟨fun _ i => (away_iff.mp i).1,?_⟩,?_⟩
  · exact fun _ i _ j k => away_iff.mpr ⟨j,fun _ v w => (away_iff.mp i).2 _ v (b.chain w k)⟩
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∀ q ∈ v (some 0), pair q (v none) ∈ v (some 1) → q ∉ v (some 2)) := by firstOrder
  have a := ((Pred.of_code (T := IsOrdinal) m e).constants (f := ![P,R,D]) (by
    intro i; fin_cases i; exact od_iff.mp o; exact od_iff.mp r; exact od_iff.mp d))
  apply od_iff.mpr
  apply Class.capture m _ o.1 (by unfold away; exact sep_subset)
  exact (Pred.conj (od_iff.mp o).members a).change (fun _ _ => by rw [away,mem_sep]; rfl)

end
end CanonicalContinuum.Parameters
