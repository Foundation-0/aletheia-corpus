import Continuum.LotteryMarker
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
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L
variable {d : Bool} {J₀ : Z} {v : Env (Fin n)}
local notation "F₁" => prod (insert s (∅ : Z)) G

def recording (N L K : Z) (D : Z → Z → Prop) :=
  filterPairs (prod K (lot L)) fun i x => ∃ a ∈ N, D x a ∧ Seen false N L x i a

namespace Session
variable (d₀ : Session M N T L s P R G t u)
variable {D₁ : Z → Z → Prop}
include d₀

theorem record_od (m : Marker M N R₁ F₁ A D₁) (h : OD M K) :
    OD M (recording N L K D₁) := by
  have c := d₀.core
  apply od_iff.mpr
  apply pairs c.ambient (od_iff.mp h) (od_iff.mp (lot_od c.ambient d₀.known))
  exact ((m.code (some (some ())) none).conj
    (seen_pred c d₀.description d₀.level d₀.known false (some (some ())) (some none) none)
    ).groundExists d₀.description c.inside

theorem record_down (m : Marker M N R₁ F₁ A D₁) : Down K R₁ (recording N L K D₁) := by
  intro i p q h r w
  obtain ⟨_,a,l,k,e⟩ := pair_filterPairs.mp w
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,(before.mp r).1⟩,_,l,
    m.lower _ _ _ r k,seen_mono d₀.core.inner d₀.level d₀.trans r e⟩

theorem record_read (m : Marker M N R₁ F₁ A D₁) (k : K ∈ N) (a : A ∈ N)
    (w : val G A ⊆ K) : val G A = readBits K F₁ (recording N L K D₁) := by
  have n₀ := d₀.core.inner
  have g := d₀.generic
  ext i
  rw [readBits,mem_sep]
  constructor
  · intro h
    obtain ⟨p,b,d⟩ := (m.value _ a).mp rfl
    obtain ⟨q,j,o⟩ := (seen_iff (d := false) n₀ d₀.level d₀.trans d₀.tag d₀.site
      d₀.filter d₀.check (n₀.trans _ k (w h)) a).mp h
    obtain ⟨x,l,r,s⟩ := g.directed _ b _ j
    exact ⟨w h,_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w h,g.cond _ l⟩,_,a,
      m.lower _ _ _ r d,seen_mono n₀ d₀.level d₀.trans s o⟩⟩
  rintro ⟨h,x,b,e⟩
  obtain ⟨_,_,l,d,z⟩ := pair_filterPairs.mp e
  obtain rfl := (m.value _ l).mpr ⟨_,b,d⟩
  exact (seen_iff (d := false) n₀ d₀.level d₀.trans d₀.tag d₀.site d₀.filter d₀.check
    (n₀.trans _ k h) a).mpr ⟨_,b,z⟩

theorem reads (f : ∀ a ∈ N, Def M (Params T) a) :
    Reads M (extension N G) R₁ F₁ := by
  intro η i X j w
  obtain ⟨A,l,rfl⟩ := (eval_extension _ _ _).mp j
  have k := Successor.old_ordinal (d₀.site.base d₀.core.inner d₀.level) i
  have h := HOD.od (ordinal_hod d₀.core.ambient (d₀.core.inside k) (isOrdinal_toZFSet _))
  obtain ⟨D,m⟩ := d₀.marker (f _ l)
  exact ⟨_,d₀.record_od m h,d₀.record_down m,d₀.record_read m k l w⟩

end Session

end
end CanonicalContinuum.Parameters
