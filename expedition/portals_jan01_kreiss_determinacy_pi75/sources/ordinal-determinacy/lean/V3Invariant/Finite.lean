import V3Invariant.Definition
import V3Main.ForceBound
import Continuum.StationaryClub
import Continuum.LowBounds
import Continuum.RegularPreserved
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing CanonicalContinuum.ChainCondition
open CanonicalContinuum.Referee CanonicalContinuum.Low
variable {r g Q E₀ : Z}
local notation "P₀" => levy κ
local notation "R₁" => reverse P₀
local notation "Ω₀" => Ordinal.omega0

namespace FiniteSupport

theorem lists_levy (m : ModelsZFC M) (l : Ω₀ ≤ κ) (e : Λ ∈ M) : Lists M Λ P₀ := by
  have w := m.1.omega_mem
  have k : Lists M Λ omegaZ := (Lists.idle m.1 e).adjust (fun _ t => t) (Limit.Packing.sub l)
  have c := Referee.list_product m.1 e l w e k (Lists.idle m.1 e)
  have d := m.1.product w e
  have b := m.1.product d e
  have h := Referee.list_product m.1 e l d e c (Lists.idle m.1 e)
  have p := levy_in m.1 e
  have v := V3Main.Bits.pos_cover m.1 b p (by
    intro x hx
    have t := levy_mem.mp hx
    obtain ⟨i,u,r,g,f,o⟩ := (UniversalDet.Search.Code.Collapse.finite_iff m.1 (m.1.trans _ p hx)).mpr t.1
    obtain ⟨n,rfl⟩ := omegaZ_cases u
    exact ⟨levy_bound t,n,Ordinal.natCast_lt_omega0 n,r,g,isFunc_unique f,o⟩)
  have a := Limit.Packing.sub l (natZ_in_omega 0)
  have n : (ambient Λ).Nonempty :=
    ⟨_,pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega 0,a⟩,a⟩⟩
  exact (Referee.positions_list m e l b h n).chain v m.1 e (positions_in m.1 b) p

def Below (L q : Z) := ∀ z ∈ q, ∃ n ∈ omegaZ, ∃ i ∈ L, ∃ y ∈ i, z = pair (pair n i) y

theorem below (g : q ∈ levy δ) : Below Δ q := (levy_mem.mp g).2.2

theorem shrink (g : q ∈ P₀) (h : Below Δ q) : q ∈ levy δ :=
  levy_mem.mpr ⟨(levy_mem.mp g).1,(levy_mem.mp g).2.1,h⟩

theorem below_some (k : Omega.Big M κ) (m : ModelsZF M) (t : q ∈ P₀) :
    ∃ δ < κ, Below δ.toZFSet q := by
  have lim := k.limit m
  have j := condition_rank lim k.uncountable t
  exact ⟨_,lim.succ_lt j,below (restrict_rank t (Order.lt_succ q.rank))⟩

def Hit (P F p L : Z) := ∃ i ∈ L, ∃ q ∈ P, pair i q ∈ F ∧
  (∀ z ∈ p, z ∈ q) ∧ Below L q

def picks (K P F : Z) := filterPairs (prod P K) fun p y =>
  Hit P F p y ∧ ∀ x ∈ y, ¬ Hit P F p x

theorem triple (z n i y : ι) :
    Expressible (fun _ v=>v z = pair (pair (v n) (v i)) (v y)) := by
  have e : Expressible (fun D (v : ι → Z) =>
      ∃ l ∈ D, l = pair (v n) (v i) ∧ v z = pair l (v y)) := by firstOrder
  obtain ⟨p,g⟩ := e
  refine ⟨p,fun D t S v h=>(g D t S v h).trans ?_⟩
  refine ⟨?_,fun a=>⟨_,fst_in t (show pair (pair (v n) (v i)) (v y) ∈ D from a ▸ h z),rfl,a⟩⟩
  rintro ⟨_,_,rfl,u⟩
  exact u

theorem picks_mem (m : ModelsZF M) (k : K ∈ M) (b : P ∈ M) (f : F ∈ M) :
    picks K P F ∈ M := by
  let h := fun i : Fin 3 => some (some (some i))
  let D := fun w P F p L : Z => ∃ i ∈ L, ∃ q ∈ P, pair i q ∈ F ∧
    (∀ z ∈ p, z ∈ q) ∧ ∀ z ∈ q, ∃ n ∈ w, ∃ i ∈ L, ∃ y ∈ i, z = pair (pair n i) y
  have r : Expressible (fun _ (v : Forcing.Three (Fin 3) → Z) =>
    D (v (h 0)) (v (h 1)) (v (h 2)) (v (some none)) (v none) ∧
      ∀ x ∈ v none, ¬ D (v (h 0)) (v (h 1)) (v (h 2)) (v (some none)) x) := by
    unfold D; firstOrder <;> apply triple
  exact Long.filter_in m (m.product b k) r (i:=![omegaZ,P,F])
    (by intro i; fin_cases i; exact m.omega_mem; exact b; exact f) (fun _ _ _=>Iff.rfl)

theorem picks_unique (k : K.IsOrdinal) : UniqueValues (picks K P F) := by
  intro p x y t s
  obtain ⟨a,e,g⟩ := pair_filterPairs.mp t
  obtain ⟨b,d,h⟩ := pair_filterPairs.mp s
  exact ((k.mem (pair_mem_prod.mp a).2).mem_trichotomous
    (k.mem (pair_mem_prod.mp b).2)).resolve_left (fun i=>h _ i e)
    |>.resolve_right (fun i=>g _ i d)

theorem picks_hit (m : ModelsZF M) (k : Omega.Big M κ)
    (h : p ∈ P₀) (t : Hit P₀ F p Λ) :
    ∃ y ∈ Λ, pair p y ∈ picks Λ P₀ F := by
  have e : ∃ y ∈ Λ, Hit P₀ F p y := by
    obtain ⟨i,a,q,b,l,r,_⟩ := t
    obtain ⟨δ,u,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
    obtain ⟨γ,v,z⟩ := below_some k m b
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (max_lt ((k.limit m).succ_lt u) v),_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((Order.lt_succ _).trans_le (le_max_left _ _)),_,b,l,r,
      below (levy_mono (le_max_right _ _) (shrink b z))⟩
  obtain ⟨y,j,r,g⟩ := Limit.Packing.minimal (isOrdinal_toZFSet κ) _ e
  refine ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,j⟩,r,?_⟩⟩
  intro x hx f
  rcases g x ((isOrdinal_toZFSet κ).mem_trans hx j) f with u|u
  · exact mem_irrefl y (((isOrdinal_toZFSet κ).mem j).isTransitive _ hx u)
  exact mem_irrefl x (u ▸ hx)

end FiniteSupport
end
end V3Invariant
