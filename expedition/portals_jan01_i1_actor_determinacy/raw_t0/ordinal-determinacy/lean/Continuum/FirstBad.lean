import Continuum.LeastName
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

def Broken (M X A : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ w, o = natZ 0 ∧ Instance M w X A ∧ ¬ Solution M w o X A

theorem broken_code (x a : ι) : Expressible (fun M v => Broken M (v x) (v a)) := by
  unfold Broken
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  exact (number_code 0 _).conj ((instance_code _ _ _).conj (solution_code _ _ _ _).neg)

theorem broken_iff (m : ModelsZF M) (k : X ∈ M) (a : A ∈ M) :
    Broken M X A ↔ X.IsOrdinal ∧ X.Nonempty ∧ IsPayoff M X A ∧ OD M A ∧ ¬ Weak.Determined M X A := by
  constructor
  · rintro ⟨w,_,e,_,_,rfl,i,t⟩
    obtain rfl := Seed.omega_iff.mp e
    obtain ⟨o,n,p,r⟩ := (instance_iff m a).mp i
    exact ⟨o,n,p,(rank_iff m).mp r,fun g => t ((solution_iff m k).mpr g)⟩
  rintro ⟨o,n,p,r,t⟩
  exact ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,rfl,
    (instance_iff m a).mpr ⟨o,n,p,(rank_iff m).mpr r⟩,fun g => t ((solution_iff m k).mp g)⟩

def FirstBad (M X A : Z) :=
  (∀ Y ∈ X, ∀ B ∈ M, ¬ Broken M Y B) ∧ Chosen Broken M X A

theorem first_code (x a : ι) : Expressible (fun M v => FirstBad M (v x) (v a)) := by
  unfold FirstBad
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply Expressible.univ
    exact (broken_code _ _).neg
  exact chosen_code Broken @broken_code _ _

theorem first_unique (m : ModelsZF M) (k : X ∈ M) (a : A ∈ M) (l : Y ∈ M) (b : B ∈ M)
    (p : FirstBad M X A) (q : FirstBad M Y B) : X = Y ∧ A = B := by
  have o := ((broken_iff m k a).mp p.2.1).1
  have u := ((broken_iff m l b).mp q.2.1).1
  rcases o.mem_trichotomous u with e|e|e
  · exact (q.1 _ e _ a p.2.1).elim
  · subst Y; exact ⟨rfl,chosen_unique Broken m a b p.2 q.2⟩
  exact (p.1 _ e _ b q.2.1).elim

theorem first_exists (m : ModelsZF M) (h : ¬ Psi M) :
    ∃ X ∈ M, ∃ A ∈ M, FirstBad M X A := by
  unfold Psi at h
  push Not at h
  obtain ⟨α,v,l,Y,p,r,u⟩ := h
  have b := (broken_iff m v p.1).mpr ⟨isOrdinal_toZFSet _,nonempty l,p,(rank_iff m).mp r,u⟩
  obtain ⟨X,⟨k,B,j,t⟩,s⟩ := ZFSet.mem_wf.has_min {X | X ∈ M ∧ ∃ A ∈ M, Broken M X A}
    ⟨_,v,Y,p.1,b⟩
  obtain ⟨A,a,e⟩ := chosen_exists Broken (X := X) m
    ⟨B,((broken_iff m k j).mp t).2.2.2.1,t⟩
  exact ⟨X,k,A,a,fun Y i _ j q => s Y ⟨m.trans _ k i,_,j,q⟩ i,e⟩

def Defines (M : Z) (φ : Form (Fin 2)) (X A : Z) := X ∈ M ∧ A ∈ M ∧
  ∀ Y ∈ M, ∀ B ∈ M, Holds M φ ![Y,B] ↔ Y = X ∧ B = A

theorem failure_formula : ∃ φ : Form (Fin 2), ∀ M, ModelsZF M → ¬ Psi M →
    ∃ α : UniversalDet.Ord, 0 < α ∧ ∃ A, Defines M φ α.toZFSet A ∧ IsPayoff M α.toZFSet A ∧
      OD M A ∧ ¬ Weak.Determined M α.toZFSet A ∧
        ∀ β < α, ∀ B, IsPayoff M β.toZFSet B → OD M B → 0 < β → Weak.Determined M β.toZFSet B := by
  obtain ⟨φ,c⟩ := first_code (0 : Fin 2) 1
  refine ⟨φ,?_⟩
  intro M m h
  obtain ⟨X,k,A,a,p⟩ := first_exists m h
  obtain ⟨o,n,w,r,t⟩ := (broken_iff m k a).mp p.2.1
  refine ⟨X.rank,positive o n,A,?_⟩
  rw [o.toZFSet_rank_eq]
  refine ⟨⟨k,a,?_⟩,w,r,t,?_⟩
  · intro Y l B b
    refine (c M m.trans (fun _ => False) ![Y,B] (by intro i; fin_cases i; exact l; exact b)).trans ?_
    exact ⟨fun g => first_unique m l b k a g p,by rintro ⟨rfl,rfl⟩; exact p⟩
  intro β l B b d z
  have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  rw [o.toZFSet_rank_eq] at e
  by_contra q
  exact p.1 _ e _ b.1 ((broken_iff m (m.trans _ k e) b.1).mpr
    ⟨isOrdinal_toZFSet _,nonempty z,b,d,q⟩)

end
end CanonicalContinuum.Referee
