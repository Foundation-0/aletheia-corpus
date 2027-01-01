import Continuum.LabelRule
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
variable {φ : Letter B → Letter w.state} {hist : List (Letter K)}

def Available (T : Z) (w : Weak.Program M K) (b : List (Letter K)) (r : Letter w.state) :=
  ∃ y ∈ w.ask b r, Def M (Params T) y

theorem wire_iff (φ : Letter B → Letter w.state) (s u : Letter B) (x : Letter K) (h : p ∈ H) :
    Wire K B H b₀ (letterZ φ) r₀ (pair p s.val) (pair u.val x.val) ↔
      pair (φ u).val x.val ∈ Weak.request b₀ K r₀ p (φ s).val := by
  unfold Weak.request
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨(φ u).property,x.property⟩)]
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,d,_,_,_,_,i,j,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp d
    rwa [(letterZ_at φ s _).mp i,(letterZ_at φ u _).mp j]
  exact fun v => ⟨_,h,_,s.property,rfl,_,u.property,_,x.property,rfl,
    _,(φ s).property,_,(φ u).property,(letterZ_at φ s _).mpr rfl,(letterZ_at φ u _).mpr rfl,v⟩

theorem present (m : ModelsZF M) (k : K ∈ I₀) (c : Codes M T b₀ B φ)
    (s : Letter B) (h : posZ hist ∈ H) :
    Available T w hist (φ s) ↔
      ∃ q ∈ prod B K, Wire K B H b₀ (letterZ φ) r₀ (pair (posZ hist) s.val) q := by
  constructor
  · rintro ⟨y,a,d⟩
    obtain ⟨⟨u,x⟩,rfl,_⟩ := w.decode a
    obtain ⟨j,rfl⟩ := (c.range u).mp (components m d).1
    exact ⟨_,pair_mem_prod.mpr ⟨j.property,x.property⟩,(wire_iff φ s j x h).mpr a⟩
  rintro ⟨q,i,p⟩
  obtain ⟨u,j,x,v,rfl⟩ := mem_prod.mp i
  let a : Letter B := ⟨_,j⟩
  let z : Letter K := ⟨_,v⟩
  exact ⟨_,(wire_iff φ s a z h).mp p,Referee.pair_def m ((c.range _).mpr ⟨_,rfl⟩)
    (Parameters.definable m (Parameters.trans m _ k v))⟩

theorem total (h : posZ hist ∈ H) (s : Letter B) (x : Letter K) (X L R : Z) :
    (Weak.request B K (instructions K B H X L R) (posZ hist) s.val).Nonempty := by
  let W := Wire K B H X L R (pair (posZ hist) s.val)
  have i := pair_mem_prod.mpr ⟨h,s.property⟩
  unfold Weak.request
  by_cases e : ∃ q ∈ prod B K, W q
  · obtain ⟨_,p,q⟩ := e
    exact ⟨_,mem_sep.mpr ⟨p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,p⟩,.inl q⟩⟩⟩
  have j := pair_mem_prod.mpr ⟨s.property,x.property⟩
  exact ⟨_,mem_sep.mpr ⟨j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,.inr e⟩⟩⟩

end
end CanonicalContinuum.Labels
