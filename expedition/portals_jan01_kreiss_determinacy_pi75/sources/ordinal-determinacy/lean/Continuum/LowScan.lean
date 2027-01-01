import Continuum.LowSlice
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull

def Scan (H I Y S : Z) :=
  ∃ F ∈ H, Functions H I Y F ∧ ∃ C ∈ H, Slice H I C ∧
    ∃ P ∈ H, Positions.Row true F Y C P ∧ ∃ R ∈ H, Positions.Row false F Y C R ∧
    ∀ f ∈ F, Pass H F P R f → Hit Y C f S

theorem scan_code (i y s : ι) : Expressible (fun M v => Scan M (v i) (v y) (v s)) := by
  unfold Scan
  apply Expressible.bound
  apply Expressible.conj
  · unfold Functions
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (slice_code _ _)
  apply Expressible.bound
  apply Expressible.conj (row_code true _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (row_code false _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (pass_code _ _ _ _)
  unfold Hit
  firstOrder

structure Tables (D V I Y : Z) : Prop where
  dom : I ∈ D
  range : Y ∈ D
  samples : CountableIn V I ∈ D
  filter : trace V I ∈ D
  entries : Long.lists V I Y ∈ D

theorem scan_iff (b : Bridge D H V) (t : Tables D V I Y) :
    Scan H I Y S ↔ Positions.Test V I Y S := by
  constructor
  · rintro ⟨F,h,e,C,k,q,P,_,a,R,_,l,u⟩
    obtain rfl := (b.functions t.dom t.range h).mp e
    obtain rfl := (b.slice t.dom t.samples k).mp q
    obtain rfl := row_iff.mp a
    obtain rfl := row_iff.mp l
    exact fun f i p => u f i ((b.pass t.entries).mpr p)
  have y := t.range
  have f := b.up t.entries
  have c := b.up t.filter
  intro x
  exact ⟨_,f,(b.functions t.dom y f).mpr rfl,_,c,(b.slice t.dom t.samples c).mpr rfl,
    _,b.up (table_mem b.inner t.entries y t.filter),row_iff.mpr rfl,
    _,b.up (table_mem b.inner t.entries y t.filter),row_iff.mpr rfl,
    fun g i p => x g i ((b.pass t.entries).mp p)⟩

def Read (w : Form (Fin 1)) (H Y A : Z) :=
  ∃ I ∈ H, Holds H w (fun _ => I) ∧ ∀ S ∈ H, S ∈ A ↔ (∀ x ∈ S, x ∈ Y) ∧ Scan H I Y S

theorem read_code (w : Form (Fin 1)) (y a : ι) :
    Expressible (fun M v => Read w M (v y) (v a)) := by
  unfold Read
  apply Expressible.bound
  apply Expressible.conj (pure_expr w (fun _ => none))
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply scan_code

theorem read_iff {o : Form (Fin 1)} (b : Bridge D H V) (t : Tables D V I Y)
    (h : Long.Specifies o H I) (a : A ∈ H) :
    Read o H Y A ↔ A = result V I Y := by
  constructor
  · rintro ⟨J,j,u,k⟩
    obtain rfl := (h.2 _ j).mp u
    ext S
    rw [result_iff,← scan_iff b t]
    constructor
    · intro l
      have e := b.trans _ a l
      obtain ⟨p,v⟩ := (k _ e).mp l
      exact ⟨⟨fun _ z => p _ z,b.sub e⟩,v⟩
    rintro ⟨⟨p,e⟩,v⟩
    exact (k _ (b.take t.range e p)).mpr ⟨fun _ z => p z,v⟩
  rintro rfl
  refine ⟨_,h.1,(h.2 _ h.1).mpr rfl,?_⟩
  intro S s
  rw [result_iff,scan_iff b t]
  exact and_congr_left fun _ => ⟨fun v _ z => v.1 z,fun v => ⟨fun _ z => v _ z,b.sub s⟩⟩

end
end CanonicalContinuum.Low
