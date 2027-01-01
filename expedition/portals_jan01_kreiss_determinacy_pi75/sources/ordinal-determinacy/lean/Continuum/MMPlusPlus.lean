import Continuum.StationaryClub
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
local notation "L₀" => sectionAt P R p
local notation "R₀" => induced R L₀
local notation "A₀" => upward P R H

/-- Generic semantics, for countably presented transitive grounds. -/
def SSP (M P R : Z) (α : UniversalDet.Ord) :=
  ∀ G, Forcing.Generic M P R G →
    Next (extension M G) Ordinal.omega0 α ∧
      ∀ S ∈ M, S ⊆ α.toZFSet → Stationary M α S → Stationary (extension M G) α S

def FilterOn (P R H : Z) :=
  H.Nonempty ∧ H ⊆ P ∧ Refines H R ∧ ∀ p ∈ H, ∀ q ∈ P, relates R p q → q ∈ H

/-- Sequences of positive name tables are subsets of ω₁ × (ω₁ × P).
The first coordinate indexes the names. -/
def row (I P T i : Z) := (prod I P).sep fun z => pair i z ∈ T

def MMPlusPlus (M : Z) (α : UniversalDet.Ord) :=
  Next M Ordinal.omega0 α ∧
  ∀ P R, Base M P R → P.Nonempty → SSP M P R α →
    ∀ D ∈ M, D ⊆ prod α.toZFSet P → DenseRows α.toZFSet P R D →
    ∀ F ∈ M, F ⊆ prod α.toZFSet (prod α.toZFSet P) →
    (∀ G, Forcing.Generic M P R G → ∀ i ∈ α.toZFSet,
      Stationary (extension M G) α (readBits α.toZFSet G (row α.toZFSet P F i))) →
    ∃ H ∈ M, FilterOn P R H ∧ HitAll α.toZFSet H D ∧
      ∀ i ∈ α.toZFSet, Stationary M α (readBits α.toZFSet H (row α.toZFSet P F i))

theorem ssp (w : Step M P R t α) : SSP M P R α := by
  intro G g
  have a := w.outer g
  refine ⟨a.first,fun _ t _ h => (stationary a.model a.first).mpr ?_⟩
  exact survives (w.agree g) w.first.mem t ((stationary w.model w.first).mp h)

def restrictName (I P R p T : Z) := filterPairs (prod I (sectionAt P R p))
  fun i q => ∃ v ∈ P, relates R q v ∧ pair i v ∈ T

theorem restrict_mem (b : Base M P R) (k : p ∈ P) (i : I ∈ M) (r : T ∈ M) :
    restrictName I P R p T ∈ M := by
  have c : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ q ∈ v (some (some (some 0))), relates (v (some (some (some 1)))) (v none) q ∧
        pair (v (some none)) q ∈ v (some (some (some 2)))) := by unfold relates; firstOrder
  have w : InModel M ![P,R,T] := by intro j; fin_cases j; exact b.order.conditions; exact b.order.order; exact r
  exact Long.filter_in b.model (b.model.product i (section_mem b k)) c w (fun _ _ _ => Iff.rfl)

theorem restrict_read (s : H ⊆ L₀) :
    readBits I H (restrictName I P R p T) = readBits I A₀ T := by
  ext i
  constructor
  · intro h
    obtain ⟨u,q,a,v⟩ := mem_sep.mp h
    obtain ⟨_,v,w,c,y⟩ := pair_filterPairs.mp v
    exact mem_sep.mpr ⟨u,v,mem_sep.mpr ⟨w,q,a,c⟩,y⟩
  intro h
  obtain ⟨u,v,w,y⟩ := mem_sep.mp h
  obtain ⟨d,q,a,c⟩ := mem_sep.mp w
  exact mem_sep.mpr ⟨u,q,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,s a⟩,v,d,c,y⟩⟩

end
end CanonicalContinuum.Reflection
