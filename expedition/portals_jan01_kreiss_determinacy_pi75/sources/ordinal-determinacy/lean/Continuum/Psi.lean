import Continuum.RankOD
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

def Assertion (M : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ w, (∀ y ∈ o, ¬ y = y) ∧
    ∀ X ∈ M, ∀ A ∈ M, Instance M w X A → Solution M w o X A

theorem assertion_code : Expressible (fun M (_ : Env Empty) => Assertion M) := by
  unfold Assertion
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.univ
  apply Expressible.univ
  exact (instance_code _ _ _).impl (solution_code _ _ _ _)

theorem positive (_o : X.IsOrdinal) (n : X.Nonempty) : 0 < X.rank := by
  obtain ⟨_,i⟩ := n
  exact bot_le.trans_lt (rank_lt_of_mem i)

theorem nonempty (l : 0 < α) : (A₀).Nonempty :=
  ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩

theorem assertion_iff (m : ModelsZF M) : Assertion M ↔ Psi M := by
  constructor
  · rintro ⟨w,_,e,o,_,a,t⟩
    obtain rfl := Seed.omega_iff.mp e
    obtain rfl := Obstruction.zero_test.mp a
    intro α k p A h q
    exact (solution_iff m k).mp (t _ k _ h.1 ((instance_iff m h.1).mpr
      ⟨isOrdinal_toZFSet _,nonempty p,h,q⟩))
  intro h
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,Obstruction.zero_test.mpr rfl,?_⟩
  intro X k A p t
  obtain ⟨o,n,q,a⟩ := (instance_iff m p).mp t
  apply (solution_iff m k).mpr
  have g := h _ (m.rankOrdinal k) (positive o n)
  rw [o.toZFSet_rank_eq] at g
  exact g _ q a

/-- One sentence for all transitive set models of ZF. -/
theorem sentence : ∃ φ : Form Empty, ∀ M, ModelsZF M → (Holds M φ Empty.elim ↔ Psi M) := by
  obtain ⟨φ,c⟩ := assertion_code
  exact ⟨φ,fun M m => (c M m.trans (fun _ => False) Empty.elim (fun i => i.elim)).trans
    (assertion_iff m)⟩

noncomputable def psiFormula : Form Empty := Classical.choose sentence

theorem psi_iff (m : ModelsZF M) : Holds M psiFormula Empty.elim ↔ Psi M :=
  Classical.choose_spec sentence M m

end
end CanonicalContinuum.Referee
