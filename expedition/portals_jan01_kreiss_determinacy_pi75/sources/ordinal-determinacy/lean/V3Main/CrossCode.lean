import V3Main.Example
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

namespace Across
variable {f₁ f₂ : Z → Z}
local notation "A₀" => α.toZFSet

theorem thin_def (v : ModelsZF V) (b : Λ ∈ V) (m : μ.toZFSet ∈ V) :
    Def V IsOrdinal (Thin V μ.toZFSet Λ Λ) := by
  have c := parameter b (isOrdinal_toZFSet κ)
  have a := (c.product c v).power v
  have h : Expressible (fun M (x : Option (Fin 3) → Z) =>
     x none ∈ x (some 0) ∧ ∀ i ∈ x (some 1), ∃ f ∈ M, RowList (x (some 2)) (x (some 1)) (x none) i f) := by
    unfold RowList; firstOrder
  apply Def.subsets v a sep_subset h ![space V (prod Λ Λ),Λ,μ.toZFSet]
  · intro i; fin_cases i; exact a; exact c; exact parameter m (isOrdinal_toZFSet _)
  exact fun _ _ => by rw [mem_sep]; rfl

def Derived (K H C : Z) := (∀ z ∈ C, z ∈ K) ∧ ∀ z ∈ K, z ∈ C ↔
    Limit.NoLast z ∧ ∀ x ∈ z, ∃ y ∈ z, ∃ t ∈ z, x ∈ y ∧
      y ∈ K ∧ t ∈ K ∧ y ∈ t ∧ ∀ i ∈ K, pair y i ∈ H → i ∈ t

theorem derived : Derived K H C ↔ C = cluster K (above K H) := by
  have t (z : Z) (i : z ∈ K) : z ∈ cluster K (above K H) ↔
      Limit.NoLast z ∧ ∀ x ∈ z, ∃ y ∈ z, ∃ t ∈ z, x ∈ y ∧
      y ∈ K ∧ t ∈ K ∧ y ∈ t ∧ ∀ i ∈ K, pair y i ∈ H → i ∈ t := by
    simp only [cluster,mem_sep,i,true_and,CanonicalContinuum.Stationary.Hits,above,pair_filterPairs,pair_mem_prod,and_assoc]
  constructor
  · rintro ⟨p,q⟩
    exact ZFSet.ext fun z =>
      ⟨fun a => (t _ (p _ a)).mpr ((q _ (p _ a)).mp a),
       fun a => (q _ (mem_sep.mp a).1).mpr ((t _ (mem_sep.mp a).1).mp a)⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,t⟩

def EnumeratesClub (K C f : Z) :=
    Approx.Surjects K C f ∧
    ∀ i ∈ K, ∀ j ∈ K, i ∈ j → ∀ x ∈ C, ∀ y ∈ C, pair i x ∈ f → pair j y ∈ f → x ∈ y

theorem asGraph (u : IsFunc X Y f) : ∃ g, f = graphOn X g := by
  classical
  let g := fun i => if h : i ∈ X then (u.2 _ h).exists.choose else ∅
  have b (i) (h : i ∈ X) : pair i (g i) ∈ f := by
    simp only [g,dite_eq_left h]
    exact (u.2 _ h).exists.choose_spec
  refine ⟨g,?_⟩
  ext z
  constructor
  · intro l
    obtain ⟨i,r,y,_,rfl⟩ := mem_prod.mp (u.1 l)
    exact pair_graphOn.mpr ⟨r,isFunc_unique u l (b i r)⟩
  intro l
  obtain ⟨i,r,rfl⟩ := mem_graphOn.mp l
  exact b i r

theorem enum_iff (v : ModelsZF V) (k : Λ ∈ V) (c : Omega.Club V κ C) (h : f ∈ V) :
    EnumeratesClub Λ C f ↔ ∃ g, Cone.Listing V Λ C g ∧ f = graphOn Λ g := by
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    obtain ⟨g,rfl⟩ := asGraph a
    have p (x) (i : x ∈ Λ) : pair x (g x) ∈ graphOn Λ g := pair_graphOn.mpr ⟨i,rfl⟩
    have y (x) (i : x ∈ Λ) := (pair_mem_prod.mp (a.1 (p _ i))).2
    refine ⟨g,⟨v,k,isOrdinal_toZFSet _,(Omega.closed_iff c.mem).mpr c,c.mem,h,y,?_,?_⟩,rfl⟩
    · exact fun _ i _ j t => d _ i _ j t _ (y _ i) _ (y _ j) (p _ i) (p _ j)
    intro x i
    obtain ⟨j,u,z⟩ := b _ i
    exact ⟨j,u,(pair_graphOn.mp z).2⟩
  rintro ⟨g,t,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · constructor
    · intro x u
      obtain ⟨i,j,rfl⟩ := mem_graphOn.mp u
      exact pair_mem_prod.mpr ⟨j,t.maps _ j⟩
    exact fun i j => ⟨_,pair_graphOn.mpr ⟨j,rfl⟩,fun _ u => (pair_graphOn.mp u).2⟩
  · intro x i
    obtain ⟨j,u,e⟩ := t.onto _ i
    exact ⟨j,u,pair_graphOn.mpr ⟨u,e⟩⟩
  intro i u j a l x _ y _ p q
  rw [(pair_graphOn.mp p).2,(pair_graphOn.mp q).2]
  exact t.inc _ u _ a l

def Words (φ : Form (Fin 2)) (M w K J D I x : Z) :=
  ∃ H ∈ D, Queries (Possible φ) M J D I H ∧ ∃ C ∈ M, Derived K H C ∧ Omega.Closed K C ∧
  ∃ f ∈ M, EnumeratesClub K C f ∧ ∀ i ∈ w, ∀ z ∈ K, pair i z ∈ x → pair i z ∈ f

theorem words_code (φ : Form (Fin 2)) (w k j d i x : ι) :
    Expressible fun M v => Words φ M (v w) (v k) (v j) (v d) (v i) (v x) := by
  unfold Words
  apply Expressible.bounded
  apply Expressible.conj (queries_code (possible_code _) _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold Derived Limit.NoLast; firstOrder
  apply Expressible.conj (Omega.closed_code _ _)
  unfold EnumeratesClub Approx.Surjects
  firstOrder

def book (φ : Form (Fin 2)) (M I K J : Z) :=
  (sequences M K).sep (Words φ M w₀ K J (Thin M I K K) I)

theorem book_od (m : ModelsZF M) (k : Λ ∈ M) (u : μ.toZFSet ∈ M) (d : Γ ∈ M)
    (φ : Form (Fin 2)) : OD M (book φ M μ.toZFSet Λ (rankIn M γ)) := by
  have g := sequences_def m k
  have e : Expressible fun M (v : Option (Fin 6) → Z) =>
      v none ∈ v (some 0) ∧ Words φ M (v (some 1)) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v none) :=
    (Expressible.member _ _).conj (words_code _ _ _ _ _ _ _)
  apply od_iff.mpr
  apply Def.subsets m g sep_subset e
    ![sequences M Λ,w₀,Λ,rankIn M γ,Thin M μ.toZFSet Λ Λ,μ.toZFSet]
  · intro i; fin_cases i
    · exact g
    · exact parameter m.omega_mem (isOrdinal_toZFSet _)
    · exact parameter k (isOrdinal_toZFSet _)
    · exact rank_def m d
    · exact thin_def m k u
    exact parameter u (isOrdinal_toZFSet _)
  exact fun _ _ => by rw [mem_sep]; rfl

end Across
end
end V3Main
