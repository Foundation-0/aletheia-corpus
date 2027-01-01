import Continuum.DoubleCollapse
namespace CanonicalContinuum.Isolation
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

def Has (M I T j x : Z) := ∃ k ∈ I, ∃ y ∈ M, y = pair j k ∧ pair y x ∈ T

def Avoid (M I T H A j : Z) :=
  ∀ a ∈ A, ∀ y ∈ M, pair a y ∈ H → ∀ x ∈ M, pair y x ∈ T → ¬ Has M I T j x

def First (M I T H A j : Z) := Avoid M I T H A j ∧ ∀ i ∈ j, ¬ Avoid M I T H A i

theorem first_code (i t h a j : ι) :
    Expressible (fun M v => First M (v i) (v t) (v h) (v a) (v j)) := by
  unfold First Avoid Has
  firstOrder

theorem first_unique (a : j.IsOrdinal) (b : k.IsOrdinal)
    (p : First M I T H A j) (q : First M I T H A k) : j = k := by
  rcases a.mem_trichotomous b with r|r|r
  · exact (q.2 _ r p.1).elim
  · exact r
  exact (p.2 _ r q.1).elim

theorem same_prefix (e : ∀ a ∈ A, ∀ y, pair a y ∈ H ↔ pair a y ∈ G) :
    First M I T H A j ↔ First M I T G A j := by
  have t (x) : Avoid M I T H A x ↔ Avoid M I T G A x :=
    ⟨fun h a b y v u => h a b y v ((e a b y).mpr u),
      fun h a b y v u => h a b y v ((e a b y).mp u)⟩
  exact ⟨fun h => ⟨(t _).mp h.1,fun _ i v => h.2 _ i ((t _).mpr v)⟩,
    fun h => ⟨(t _).mpr h.1,fun _ i v => h.2 _ i ((t _).mp v)⟩⟩

theorem first_take (a : A ⊆ I) : First M I T (takeBelow A H) I j ↔ First M I T H A j := by
  have t (x) : Avoid M I T (takeBelow A H) I x ↔ Avoid M I T H A x :=
    ⟨fun h i b y v u => h i (a b) y v (take_pair.mpr ⟨u,b⟩),
     fun h i _ y v u => h i (take_pair.mp u).2 y v (take_pair.mp u).1⟩
  exact ⟨fun h => ⟨(t _).mp h.1,fun _ i v => h.2 _ i ((t _).mpr v)⟩,
    fun h => ⟨(t _).mpr h.1,fun _ i v => h.2 _ i ((t _).mp v)⟩⟩

def Certificate (M I J T H A F t : Z) :=
  IsFunc A (prod J I) H ∧ IsFunc A I F ∧ First M I T H A t ∧
    ∀ a ∈ A, ∃ j ∈ J, ∃ k ∈ I, ∃ y ∈ M, y = pair j k ∧
      pair a y ∈ H ∧ pair a k ∈ F ∧ First M I T H a j

theorem certificate_unique (i : I.IsOrdinal) (j : J.IsOrdinal) (a : A ∈ I) (t' : t ∈ J)
    (s' : s ∈ J) (r : Certificate M I J T H A F t) (v : Certificate M I J T G B F s) :
    t = s := by
  obtain rfl := equal_length r.2.1 v.2.1
  have o := i.mem a
  have e (b) (k : b ∈ A) (y) : pair b y ∈ H ↔ pair b y ∈ G := by
    induction b using ZFSet.inductionOn generalizing y with
    | _ b ih =>
      obtain ⟨j₁,l,p,u,_,_,rfl,m,n,z⟩ := r.2.2.2 _ k
      obtain ⟨j₂,w,q,d,_,_,rfl,h,g,f⟩ := v.2.2.2 _ k
      have c := (same_prefix (G := G) (fun a h => ih a h (o.mem_trans h k))).mp z
      obtain rfl := first_unique (j.mem l) (j.mem w) c f
      obtain rfl := isFunc_unique r.2.1 n g
      exact ⟨fun x => (isFunc_unique r.1 m x) ▸ h,fun x => (isFunc_unique v.1 h x) ▸ m⟩
  exact first_unique (j.mem t') (j.mem s') ((same_prefix e).mp r.2.2.1) v.2.2.1

end
end CanonicalContinuum.Isolation
