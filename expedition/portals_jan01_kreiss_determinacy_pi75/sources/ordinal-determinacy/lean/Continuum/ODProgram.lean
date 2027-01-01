import Continuum.ProjectAnswers
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y
local notation "Σ₀" => states seat M X A Y
open CanonicalContinuum.Matrix
local notation "H₀" => scripts seat M X A Y
local notation "Req" => Weak.request Σ₀ X H₀
variable {z₀ : ℕ → Z} {n₀ : ℕ}

def ODWin (M X A : Z) (b : Seat) :=
  ∃ d : Weak.Program M X, OD M d.code ∧ d.Wins b A

theorem od_program (m : ModelsZF M) (v : OD M X) (a : OD M A) :
    Weak.Can M X A seat ↔ ODWin M X A seat := by
  constructor
  · intro h
    obtain ⟨α,k,t⟩ := stock m v.1 h
    have i := Obstruction.rank_def m k
    have x := od_iff.mp v
    have z := od_iff.mp a
    exact ⟨_,joined_od m x z i t,joined_wins m x z i t⟩
  rintro ⟨p,_,w⟩
  exact ⟨p,w⟩

def ODSystems (M : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → 0 < α →
  ∀ A, IsPayoff M α.toZFSet A → OD M A → ODWin M α.toZFSet A .first ∨ ODWin M α.toZFSet A .second

theorem systems_iff (m : ModelsZF M) : Psi M ↔ ODSystems M := by
  have e (α : UniversalDet.Ord) (v : α.toZFSet ∈ M) (A) (a : OD M A) :
      Weak.Determined M α.toZFSet A ↔ ODWin M α.toZFSet A .first ∨ ODWin M α.toZFSet A .second := by
    have l : OD M α.toZFSet := od_iff.mpr (parameter v (isOrdinal_toZFSet _))
    exact or_congr (od_program m l a) (od_program m l a)
  exact ⟨fun h α v l A r a => (e α v A a).mp (h α v l A r (rank_definition m a)),
    fun h α v l A r a => (e α v A ((rank_iff m).mp a)).mpr (h α v l A r ((rank_iff m).mp a))⟩

def Candidate (b : Seat) (M q z : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ w, (∀ y ∈ o, ¬ y = y) ∧
    ∃ X ∈ M, ∃ A ∈ M, q = pair X A ∧ ∃ B ∈ M, ∃ h ∈ B, ∃ H ∈ M,
      WinningRule b M w o X A B h H ∧ ∃ f ∈ M, f = pair h H ∧ z = pair B f

theorem candidate_code (b : Seat) (q z : ι) :
    Expressible (fun M v => Candidate b M (v q) (v z)) := by
  unfold Candidate
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj (valid_code _ _ _ _ _ _ _ _)
  firstOrder

theorem candidate_iff (m : ModelsZF M) (v : X ∈ M) (a : A ∈ M) :
    Candidate seat M (pair X A) z ↔ ∃ p : Weak.Program M X, p.Wins seat A ∧ z = p.code := by
  constructor
  · rintro ⟨w,_,e,o,_,i,X',_,A',_,j,B,b,h,l,H,g,d,_,_,rfl,rfl⟩
    obtain rfl := Seed.omega_iff.mp e
    obtain rfl := Obstruction.zero_test.mp i
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    let p : Weak.Program M X := ⟨B,⟨h,l⟩,H,b,g,(total_iff m b v).mp d.1⟩
    exact ⟨p,(valid_iff m v p).mp d,rfl⟩
  rintro ⟨p,g,rfl⟩
  exact ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,Obstruction.zero_test.mpr rfl,
    X,v,A,a,rfl,_,p.states,_,p.start.property,_,p.instructions,(valid_iff m v p).mpr g,_,
    m.ordered (m.trans _ p.states p.start.property) p.instructions,rfl,rfl⟩

theorem uniform_system (b : Seat) : ∃ φ : Form (Fin 2), ∀ M, ModelsZF M →
    ∀ X, OD M X → ∀ A, OD M A → Weak.Can M X A b →
    ∃ p : Weak.Program M X, OD M p.code ∧ p.Wins b A ∧
      ∀ y ∈ M, Holds M φ ![pair X A,y] ↔ y = p.code := by
  have e : ∀ {σ : Type} (q z : σ), Expressible (fun M v => Candidate b M (v q) (v z)) :=
    fun _ _ => candidate_code b _ _
  obtain ⟨φ,c⟩ := chosen_code (Candidate b) @e (0 : Fin 2) 1
  refine ⟨φ,?_⟩
  intro M m X v A a h
  obtain ⟨d,t,g⟩ := (od_program m v a).mp h
  obtain ⟨z,k,r⟩ := chosen_exists (Candidate b) m (X := pair X A)
    ⟨_,t,(candidate_iff m v.1 a.1).mpr ⟨d,g,rfl⟩⟩
  obtain ⟨p,w,rfl⟩ := (candidate_iff m v.1 a.1).mp r.1
  obtain ⟨K,l,_,_,_,n,_⟩ := r.2
  refine ⟨p,names_sound m l k n,w,?_⟩
  intro y i
  refine (c M m.trans (fun _ => False) ![pair X A,y] (by
    intro j; fin_cases j; exact m.ordered v.1 a.1; exact i)).trans ?_
  exact ⟨fun u => chosen_unique (Candidate b) m i k u r,by rintro rfl; exact r⟩

end
end CanonicalContinuum.Referee
