import Continuum.StableTest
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

/-- A positive name for the ordinals at which the initial range
of a collapse map lands in a stationary set. -/
def Reads (I X e A T : Z) :=
  ∀ i ∈ I, i ∈ T ↔ ∃ a ∈ A, RangeTest X e i a

theorem reads_iff (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (first : Next M Ordinal.omega0 α)
    (x : X ∈ M) (y : Y ∈ M) (inc : Y ⊆ X) (f : e ∈ M) (v : Onto Λ Y e)
    (a : A ∈ M) (b : A ⊆ CountableIn M X) (t : T ∈ M) (r : Reads Λ X e A T) :
    Meets M Λ T ↔ Meets M Y A := by
  obtain ⟨δ,w,sc⟩ := unb _ (Width.max_mem first.mem (m.1.rankOrdinal y))
  obtain ⟨s,_⟩ := Concrete.tower_theorem _ m cnt unb δ sc
  have pt : Point M α δ s := ⟨m,first,sc.2.1.limit m.1 sc.1.le,(max_lt_iff.mp w).1⟩
  have c : Expressible (fun _ (v : Fin 5 → Z) => Reads (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    unfold Reads RangeTest
    firstOrder
  have hv : InModel M ![Λ,X,e,A,T] := by
    intro i; fin_cases i; exact first.mem; exact x; exact f; exact a; exact t
  rw [stationary_seed m pt.limit s first.mem pt.height t,
    stationary_seed m pt.limit s y (max_lt_iff.mp w).2 a]
  refine exists_congr fun i => ?_
  let j := s.images i
  have l := range_cut m.1 j first.mem x y f v
  have k : Y ∩ X = Y := ZFSet.ext fun _ =>
    ⟨fun u => (mem_inter.mp u).1,fun u => mem_inter.mpr ⟨u,inc u⟩⟩
  rw [k] at l
  have sub : imageSupport j.map Y ⊆ j.map X := by
    intro p hp
    obtain ⟨z,rfl⟩ := mem_range.mp hp
    exact (j.elem.mem (m.1.trans _ y z.property) x).mp (inc z.property)
  refine ((c.transfer j.elem m.1.trans j.trans _ hv).mp r _ (pt.seed i)).trans ?_
  constructor
  · rintro ⟨z,h,g⟩
    have q := sample_sub m.1 j x (image_sub m.1 j a (countable_in m.1 x) b h)
    have eq : z = imageSupport j.map Y := ZFSet.ext fun u =>
      ⟨fun k => (l _ (q k)).mpr ((g _ (q k)).mp k),
        fun k => (g _ (sub k)).mpr ((l _ (sub k)).mp k)⟩
    exact eq ▸ h
  exact fun i => ⟨_,i,l⟩

end
end CanonicalContinuum.Reflection
