import Continuum.ImageCover
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

def Often (M ω K R y : Z) := ∀ C ∈ M, Omega.Closed K C →
  ∃ a ∈ K, a ∈ C ∧ Omega.Count M ω a ∧ pair a y ∈ R

def colors (M K R : Z) := K.sep (Often M omegaZ K R)

theorem often_code (w k r y : ι) :
    Expressible (fun M v => Often M (v w) (v k) (v r) (v y)) := by
  unfold Often
  apply Expressible.univ
  apply Expressible.impl (Omega.closed_code _ _)
  apply Expressible.bounded
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj (Omega.count_code _ _) (Expressible.link _ _ _)

theorem colors_mem (m : ModelsZF M) (k : K ∈ M) (r : R ∈ M) : colors M K R ∈ M :=
  (often_code (some 0) (some 1) (some 2) none).sep m k ![omegaZ,K,R]
    (by intro i; fin_cases i; exact m.omega_mem; exact k; exact r)

def Strikes (M ω K F i y C : Z) :=
  ∃ a ∈ K, a ∈ C ∧ Omega.Count M ω a ∧ pair (pair i a) y ∈ F

theorem strikes_code (w k f i y c : ι) : Expressible (fun M v =>
    Strikes M (v w) (v k) (v f) (v i) (v y) (v c)) := by
  unfold Strikes
  apply Expressible.bounded
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj (Omega.count_code _ _) (Limit.pair_link _ _ _ _)

def Solid (M ω K F i y : Z) := ∀ C ∈ M, Omega.Closed K C → Strikes M ω K F i y C

theorem solid_code (w k f i y : ι) : Expressible (fun M v =>
    Solid M (v w) (v k) (v f) (v i) (v y)) := by
  unfold Solid
  apply Expressible.univ
  apply Expressible.impl (Omega.closed_code _ _) (strikes_code _ _ _ _ _ _)

theorem solid_iff (u : y ∈ K) :
    Solid M omegaZ K F i y ↔ Often M omegaZ K (Width.slice K K F i) y := by
  constructor
  · intro h C c z
    obtain ⟨a,w,t,q,b⟩ := h _ c z
    exact ⟨a,w,t,q,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,u⟩,b⟩⟩
  intro h C c z
  obtain ⟨a,w,t,q,b⟩ := h _ c z
  exact ⟨a,w,t,q,(pair_filterPairs.mp b).2⟩

def Spread (M K I F y : Z) := ∀ C ∈ M, Omega.Closed K C →
  ∃ i ∈ I, Strikes M omegaZ K F i y C

def avoid (M K I F B y : Z) := filterPairs (prod I B) fun i C =>
  Omega.Closed K C ∧ ¬ Strikes M omegaZ K F i y C

theorem avoid_mem (m : ModelsZF M) (k : K ∈ M) (l : I ∈ M) (h : F ∈ M)
    (b : B ∈ M) (u : y ∈ M) : avoid M K I F B y ∈ M := by
  let w := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun M (r : Option (Option (Option (Fin 4))) → Z) =>
    Omega.Closed (r (w 1)) (r none) ∧
    ¬ Strikes M (r (w 0)) (r (w 1)) (r (w 2)) (r (some none)) (r (w 3)) (r none)) :=
    (Omega.closed_code _ _).conj (strikes_code _ _ _ _ _ _).neg
  have v : InModel M ![omegaZ,K,F,y] := by intro i; fin_cases i; exact m.omega_mem; exact k; exact h; exact u
  have t' := m.product l b
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)
end
end CanonicalContinuum.Stationary
