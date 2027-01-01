import V3Invariant.Cofinal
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
open FiniteSupport OwnMoves OwnMoves.CofIndex
namespace Clubs
variable {ν : UniversalDet.Ord}
local notation "Ν" => ν.toZFSet


def Move (K L F x B : Z) :=
  (∀ t ∈ K, pair x t ∈ F → t ∈ B) ∧ ∃ i ∈ L, i ∈ B ∧ ∃ z ∈ K, pair i z ∈ F ∧ x ∈ z

theorem closed_under (d : CofIndex M Ν Λ) (f : CofMap M Ν Λ F)
    (m : ModelsZFC V) (s : M ⊆ V) :
    ∃ H, ClosedUnbounded V Ν H ∧
      ∀ b ∈ H, ∀ x ∈ b, Move Ν Λ F x b := by
  let Y := CountableIn V Ν
  let T := filterPairs (prod (prod Ν Ν) Y) fun p b =>
    ∀ x ∈ Ν, p = pair x x → Move Ν Λ F x b
  have k := s d.alpha
  have l := s d.inside
  have y := countable_in m.1 k
  have t : T ∈ V := by
    let g := fun j : Fin 3 => some (some (some j))
    have e : Expressible (fun _ (v : Forcing.Three (Fin 3) → Z) =>
        ∀ x ∈ v (g 0), v (some none) = pair x x →
          Move (v (g 0)) (v (g 1)) (v (g 2)) x (v none)) := by unfold Move; firstOrder
    exact Long.filter_in m.1 (m.1.product (m.1.product k k) y) e (i:=![Ν,Λ,F])
      (by intro i; fin_cases i; exact k; exact l; exact s f.mem) (fun _ _ _=>Iff.rfl)
  have total : ∀ x ∈ Ν, ∀ y ∈ Ν, ∃ b ∈ Y, pair (pair x y) b ∈ T := by
    intro x a z e
    obtain ⟨i,j,u,b,c,g⟩ := reaches d f a
    have h := adjoin_countable m.1 k (UniversalDet.Fixed.empty_count m.1) (subindex d j)
    have good : ∃ b ∈ Y, Move Ν Λ F x b := by
      by_cases p : ∃ t ∈ Ν, pair x t ∈ F
      · obtain ⟨q,w,n⟩ := p
        refine ⟨_,adjoin_countable m.1 k h w,?_,_,j,
          mem_insert_of_mem _ (mem_insert _ _),_,b,c,g⟩
        intro r _ v
        rw [f.unique v n]
        exact mem_insert _ _
      exact ⟨_,h,fun r y q=>(p ⟨r,y,q⟩).elim,_,j,mem_insert _ _,_,b,c,g⟩
    obtain ⟨b,r,v⟩ := good
    refine ⟨_,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,e⟩,r⟩,?_⟩⟩
    intro u _ p
    rw [← (pair_inj.mp p).1]
    exact v
  obtain ⟨H,h,p⟩ := Tower.witnesses m k (UniversalDet.Fixed.empty_count m.1) t total
  refine ⟨_,h.toClosedUnbounded,?_⟩
  intro b r x u
  obtain ⟨a,_,g,q⟩ := (p _ r).2 _ u _ u
  obtain ⟨z,i,j,w,v⟩ := (pair_filterPairs.mp g).2 _ ((countable_parts (h.domain r)).2 u) rfl
  exact ⟨fun y t n=>q (z y t n),i,j,q w,v⟩

theorem supremum (d : CofIndex M Ν Λ)
    (u : ∀ x ∈ b, Move Ν Λ F x b)
    (e : i = b ∩ Λ) (l : y ∈ Ν) (z : CofIndex.Point Ν F i y) :
    ⋃₀ b = y := by
  have upper (x : Z) (a : x ∈ b) : x ∈ y := by
    obtain ⟨j,g,r,w,k,h,v⟩ := (u _ a).2
    have m := z.1 _ (show j ∈ i by rw [e]; exact mem_inter.mpr ⟨r,g⟩) _ k h
    exact (d.ord.mem l).mem_trans v m
  have g (x : Z) (a : x ∈ b) : x ∈ ⋃₀ b := by
    obtain ⟨j,_,r,w,k,h,v⟩ := (u _ a).2
    exact mem_sUnion.mpr ⟨_,(u _ r).1 _ k h,v⟩
  ext x
  rw [mem_sUnion]
  constructor
  · rintro ⟨r,v,q⟩
    exact (d.ord.mem l).mem_trans q (upper _ v)
  intro h
  by_contra v
  apply z.2 _ h
  intro j a p k b'
  have m := (u _ (mem_inter.mp (e ▸ a)).1).1 _ k b'
  rcases (d.ord.mem k).mem_trichotomous ((d.ord.mem l).mem h) with r|r|r
  · exact r
  · exact (v (mem_sUnion.mp (r ▸ g _ m))).elim
  exact (v ⟨_,m,r⟩).elim

theorem project (d : CofIndex M Ν Λ) (f : CofMap M Ν Λ F)
    (m : ModelsZFC V) (s : M ⊆ V) (n : Next V Ω₀ κ)
    (c : ClosedUnbounded V Ν C) :
    ∃ D, Omega.Club V κ D ∧ ∀ i ∈ D, ∀ y ∈ Ν, CofIndex.Point Ν F i y →
      ∃ b ∈ C, ⋃₀ b = y := by
  obtain ⟨H,h,t⟩ := closed_under d f m s
  obtain ⟨Y,u,w,g⟩ := Tower.club_both m (s d.alpha) h c
  obtain ⟨B,z,p⟩ := Tower.club_project m n.mem (s d.alpha) (subindex d) u
  have k := CanonicalContinuum.Collapse.first_big m n
  obtain ⟨D,r,a,j⟩ := Tower.club_both m n.mem z (Reflection.club_samples m n (k.top m.1))
  refine ⟨_,Reflection.sample_club m n r j,?_⟩
  intro i l y o q
  obtain ⟨b,b',e⟩ := p _ (a l)
  exact ⟨_,g b',supremum d (t _ (w b')) e o q⟩

end Clubs
end
end V3Invariant
