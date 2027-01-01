import Continuum.OwnResult
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

def Link (w D F v t : Z) :=
  ∃ i ∈ w, ∃ x ∈ D, v = pair i x ∧ ∃ j ∈ w, Succ i j ∧ ∃ y ∈ D, t = pair j y ∧
    x ∈ y ∧ ∃ z ∈ D, pair i z ∈ F ∧ z ∈ y

def ladder (D C F : Z) := filterPairs (prod (prod omegaZ (D ∩ C)) (prod omegaZ (D ∩ C)))
  (Link omegaZ D F)

theorem ladder_in (m : ModelsZF M) (a : D ∈ M) (b : C ∈ M) (r : F ∈ M) :
    ladder D C F ∈ M := by
  have s := m.product m.omega_mem (m.intersection a b)
  let f := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      Link (v (f 0)) (v (f 1)) (v (f 2)) (v (some none)) (v none)) := by
    unfold Link Succ; firstOrder
  exact Long.filter_in m (m.product s s) e (i := ![omegaZ,D,F])
    (by intro i; fin_cases i; exact m.omega_mem; exact a; exact r) (fun _ _ _ => Iff.rfl)

theorem total (o : D.IsOrdinal) (l : Limit.NoLast D) (b : Omega.Unbounded D C)
    (r : IsFunc omegaZ D F) (p : t ∈ prod omegaZ (D ∩ C)) :
    ∃ y ∈ prod omegaZ (D ∩ C), pair t y ∈ ladder D C F := by
  obtain ⟨_,i,x,t₀,rfl⟩ := mem_prod.mp p
  obtain ⟨n,rfl⟩ := omegaZ_cases i
  have a := (mem_inter.mp t₀).1
  obtain ⟨z,h,v⟩ := (isFunc_iff.mp r).2.2 _ i
  obtain ⟨_,w,q⟩ := finite_top o l (f := ![x,z]) (by intro j; fin_cases j; exact a; exact h)
  obtain ⟨y,g,e,c⟩ := b _ w
  have j := natZ_in_omega (n+1)
  have d := pair_mem_prod.mpr ⟨j,mem_inter.mpr ⟨g,c⟩⟩
  exact ⟨_,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,d⟩,_,i,_,a,rfl,_,j,
    (succ_iff n _).mpr rfl,_,g,rfl,(o.mem g).mem_trans (q 0) e,_,h,v,(o.mem g).mem_trans (q 1) e⟩⟩

theorem read_link :
    Link w₀ D F (pair (natZ n) x) (pair i y) →
      i = natZ (n+1) ∧ x ∈ y ∧ ∃ z ∈ D, pair (natZ n) z ∈ F ∧ z ∈ y := by
  rintro ⟨_,_,_,_,e,_,_,v,_,_,d,p,t⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp d
  exact ⟨((succ_iff n _).mp v).symm,p,t⟩

end
end CanonicalContinuum.Branches
