import V3Main.Bits
import V3Main.Extract
import Continuum.ImageLifting
import Continuum.ExtendRow
import Continuum.RealDiagram
import Continuum.NarrowSize
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy
namespace Bits
local notation "Δ" => δ.toZFSet
local notation "Ε" => ε.toZFSet

/-- Listing the image alphabet gives a listing of all words via lifted plays. -/
theorem words (m : ModelsZFC M) (a : A ∈ M) (b : B ∈ M) (l : Lists M A B) :
    Lists M (sequences M A) (sequences M B) := by
  by_cases n : B.Nonempty
  case neg =>
    refine (Lists.idle m.1 (sequences_in m.1 a)).adjust (fun _ t => t) ?_
    intro x h
    have u := (word.mp h).2
    obtain ⟨y,r,_⟩ := u.2 _ (natZ_in_omega 0)
    exact (n ⟨y,(pair_mem_prod.mp (u.1 r)).2⟩).elim
  obtain ⟨D,d,p,c⟩ := l
  obtain ⟨F,f,u,v⟩ := Columns.total m.1 a b n d p c
  let P := fun w A B F X Y : Z =>
    ∀ i ∈ w, ∀ y ∈ B, pair i y ∈ Y ↔ ∃ x ∈ A, pair i x ∈ X ∧ pair x y ∈ F
  let H := filterPairs (prod (sequences M A) (sequences M B)) (P w₀ A B F)
  have h : H ∈ M := by
    let k := fun j : Fin 4 => some (some (some j))
    have e : Expressible (fun _ (r : Forcing.Three (Fin 4) → Z) =>
      P (r (k 0)) (r (k 1)) (r (k 2)) (r (k 3)) (r (some none)) (r none)) := by
      unfold P; firstOrder
    have i : InModel M ![w₀,A,B,F] := by
      intro j; fin_cases j <;> first | exact m.1.omega_mem | assumption
    exact Long.filter_in m.1 (m.1.product (sequences_in m.1 a) (sequences_in m.1 b)) e i
      (fun _ _ _ => Iff.rfl)
  refine ⟨H,h,?_,?_⟩
  · intro s x y r t
    obtain ⟨z,e⟩ := pair_filterPairs.mp r
    obtain ⟨z',e'⟩ := pair_filterPairs.mp t
    ext w
    constructor
    · intro d
      obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp ((word.mp (pair_mem_prod.mp z).2).2.1 d)
      exact (e' _ i _ j).mpr ((e _ i _ j).mp d)
    intro d
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp ((word.mp (pair_mem_prod.mp z').2).2.1 d)
    exact (e _ i _ j).mpr ((e' _ i _ j).mp d)
  intro y t
  obtain ⟨r,c⟩ := word.mp t
  obtain ⟨x,k,g,e⟩ := Images.lift_list m.1 (dc_zfc m) a b f ⟨u,v⟩ r c
  have z : x ∈ sequences M A := word.mpr ⟨k,g⟩
  refine ⟨x,z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,t⟩,?_⟩⟩
  intro i hi j hj
  rw [← e,pair_mem_compose]
  exact ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩

def lines (M w A F X Y : Z) :=
  ∀ i ∈ w, ∀ a ∈ A, pair i a ∈ Y →
    ∀ j ∈ w, j ∈ a ↔ ∃ k ∈ X, ∃ p ∈ M, p = pair i j ∧ pair k p ∈ F

theorem packed_reals (m : ModelsZF M) :
    Lists M (space M w₀) (sequences M (space M w₀)) := by
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  let A := space M w₀
  have a : A ∈ M := m.power _ m.omega_mem
  let H := filterPairs (prod A (sequences M A)) (lines M w₀ A F)
  have h : H ∈ M := by
    let k := fun j : Fin 3 => some (some (some j))
    have e : Expressible (fun M (r : Forcing.Three (Fin 3) → Z) =>
      lines M (r (k 0)) (r (k 1)) (r (k 2)) (r (some none)) (r none)) := by
      unfold lines; firstOrder
    have i : InModel M ![w₀,A,F] := by
      intro j; fin_cases j <;> first | exact m.omega_mem | assumption
    exact Long.filter_in m (m.product a (sequences_in m a)) e i (fun _ _ _ => Iff.rfl)
  have line {X Y p i : Z} (e : lines M w₀ A F X Y) (b : i ∈ w₀) (v : p ∈ A)
      (d : pair i p ∈ Y) : p = Branches.component F X i := by
    ext j
    constructor
    · intro s
      have l := (in_space.mp v).1 s
      obtain ⟨k,r,_,_,rfl,y⟩ := (e _ b _ v d _ l).mp s
      exact mem_sep.mpr ⟨l,k,r,y⟩
    intro s
    obtain ⟨l,k,r,t⟩ := mem_sep.mp s
    exact (e _ b _ v d _ l).mpr ⟨k,r,_,m.ordered (m.trans _ m.omega_mem b)
      (m.trans _ m.omega_mem l),rfl,t⟩
  have sub₁ {X Y Z₁ : Z} (q : pair X Y ∈ H) (r : pair X Z₁ ∈ H) : Y ⊆ Z₁ := by
    obtain ⟨s,e⟩ := pair_filterPairs.mp q
    obtain ⟨t,g⟩ := pair_filterPairs.mp r
    have u := (word.mp (pair_mem_prod.mp t).2).2
    intro z d
    obtain ⟨i,b,x,k,rfl⟩ := mem_prod.mp ((word.mp (pair_mem_prod.mp s).2).2.1 d)
    obtain ⟨y,l,_⟩ := u.2 i b
    rw [line (i := i) e b k d,← line (i := i) g b (pair_mem_prod.mp (u.1 l)).2 l]
    exact l
  refine ⟨H,h,fun {_ _ _} q r => by ext; exact ⟨fun h => sub₁ q r h,fun h => sub₁ r q h⟩,?_⟩
  intro s t
  obtain ⟨b,u⟩ := word.mp t
  have l := Branches.joined_in m f b
  refine ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,t⟩,?_⟩⟩
  intro i hi x _ g j hj
  rw [← Branches.recover_component m c u hi g]
  constructor
  · intro s
    obtain ⟨_,z,r,d⟩ := mem_sep.mp s
    exact ⟨z,r,_,m.ordered (m.trans _ m.omega_mem hi) (m.trans _ m.omega_mem hj),rfl,d⟩
  rintro ⟨z,r,_,_,rfl,d⟩
  exact mem_sep.mpr ⟨hj,z,r,d⟩

theorem first_words (m : ModelsZFC M) (n : Next M Ω₀ δ) (h : CH M) :
    Lists M Δ (sequences M Δ) := by
  obtain ⟨i,k,F,f,g,u⟩ := h
  have eq : i = δ := by
    rcases lt_trichotomy i δ with l|l|l
    · exact (k.large (n.small _ l)).elim
    · exact l
    · exact (n.large (k.small _ l)).elim
  subst i
  have r := m.1.power _ m.1.omega_mem
  have p := sequences_in m.1 r
  have a : Lists M Δ (space M w₀) := ⟨F,f,isFunc_unique g.1,g.2⟩
  exact (a.chain (packed_reals m.1) m.1 n.mem r p).chain
    (words m r n.mem (Collapse.reverse_list m.1 n.mem r f g.1 u)) m.1 n.mem p (sequences_in m.1 n.mem)

end Bits
end
end V3Main
