import Continuum.InternalNames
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
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

theorem four (a : x ∈ M) (b : y ∈ M) (c : z ∈ M) (d : t ∈ M) :
    InModel M ![x,y,z,t] := by
  intro j; fin_cases j; exact a; exact b; exact c; exact d

theorem safe_iff (b : Base M P R) (cnt : (M : Set Z).Countable) (i : Λ ∈ M) :
    Safe M omegaZ Λ P R ↔ SSP M P R α := by
  have w := b.model.omega_mem
  have nx (G) (g : Forcing.Generic M P R G) :
      Holds (extension M G) nextφ ![G,omegaZ,Λ,Λ] ↔ Next (extension M G) Ordinal.omega0 α :=
    (Classical.choose_spec (Rows.next_code (1 : Fin 4) 2) _ (b.zf g).trans (fun _ => False)
      _ (four (b.generic_mem g) (b.ground g w) (b.ground g i) (b.ground g i))).trans
      (Rows.next_iff (b.ground g i))
  have stat (G) (g : Forcing.Generic M P R G) (S) (s : S ∈ M) :
      Holds (extension M G) statφ ![G,omegaZ,Λ,S] ↔ Stationary (extension M G) α S :=
    (Classical.choose_spec (stat_code (2 : Fin 4) 3) _ (b.zf g).trans (fun _ => False)
      _ (four (b.generic_mem g) (b.ground g w) (b.ground g i) (b.ground g s))).trans stat_iff
  constructor
  · rintro ⟨k,l⟩ G g
    exact ⟨(nx G g).mp ((every_iff b cnt w i i).mp k G g),fun S s u h =>
      (stat G g S s).mp ((every_iff b cnt w i s).mp (l S s (fun _ a => u a)
        (stat_iff.mpr h)) G g)⟩
  intro a
  exact ⟨(every_iff b cnt w i i).mpr (fun G g => (nx G g).mpr (a G g).1),
    fun S s u h => (every_iff b cnt w i s).mpr fun G g =>
      (stat G g S s).mpr ((a G g).2 S s (fun _ q => u _ q) (stat_iff.mp h))⟩

theorem positive_names (b : Base M P R) (cnt : (M : Set Z).Countable)
    (i : Λ ∈ M) (t : T ∈ M) :
    Every M P R namesφ Λ P T ↔ ∀ G, Forcing.Generic M P R G →
      ∀ j ∈ Λ, Stationary (extension M G) α (readBits Λ G (row Λ P T j)) := by
  have p := b.order.conditions
  rw [every_iff b cnt i p t]
  apply forall_congr'
  intro G
  apply forall_congr'
  intro g
  have a := b.ground g i
  have c := b.ground g p
  exact (Classical.choose_spec (evaluates_code (1 : Fin 4) 2 3 0) _ (b.zf g).trans
    (fun _ => False) _ (four (b.generic_mem g) a c (b.ground g t))).trans
    (evaluates_iff (b.zf g) a c)

end
end CanonicalContinuum.Reflection
