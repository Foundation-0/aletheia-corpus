import Boundary.OracleOps
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace Machine

def Rule (D x t F G a b : Z) :=
  (t = natZ 0 ∧ b = natZ 0) ∨
  (t = natZ 1 ∧ b = insert a a) ∨
  (t = natZ 2 ∧ ∃ c ∈ omegaZ, num D b c = a) ∨
  (t = natZ 3 ∧ ∃ c ∈ omegaZ, num D c b = a) ∨
  (t = natZ 4 ∧ ((a ∈ x ∧ b = natZ 1) ∨ (a ∉ x ∧ b = natZ 0))) ∨
  (t = natZ 5 ∧ ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, pair a i ∈ F ∧ pair a j ∈ G ∧ num D i j = b) ∨
  (t = natZ 6 ∧ ∃ c ∈ omegaZ, pair a c ∈ G ∧ pair c b ∈ F) ∨
  (t = natZ 7 ∧ ∃ p ∈ omegaZ, ∃ q ∈ omegaZ, num D p q = a ∧ Trail D F G p q b) ∨
  (t = natZ 8 ∧ pair (num D a b) (natZ 0) ∈ F ∧
    ∀ j ∈ b, ∃ k ∈ omegaZ, pair (num D a j) k ∈ F ∧ ¬ k = natZ 0)

def compute (D x t F G : Z) :=
  (prod omegaZ omegaZ).sep fun r => ∃ a ∈ omegaZ, ∃ b ∈ omegaZ, r = pair a b ∧ Rule D x t F G a b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
theorem compute_tm {α : Type} [Fintype α] {L T H K : (α → Z) → Z}
    (m : ModelsZF D) (hx : Tm D L) (ht : Tm D T) (hf : Tm D H) (hg : Tm D K) :
    Tm D (fun v => compute D (L v) (T v) (H v) (K v)) := by
  have o := m.omega_mem
  have empty := m.empty
  have tab := table_mem m
  have n0 := natZ_mem m 0
  have n1 := natZ_mem m 1
  have n2 := natZ_mem m 2
  have n3 := natZ_mem m 3
  have n4 := natZ_mem m 4
  have n5 := natZ_mem m 5
  have n6 := natZ_mem m 6
  have n7 := natZ_mem m 7
  have n8 := natZ_mem m 8
  unfold compute Rule Trail num
  uniform
  all_goals first
    | exact hx.lift (some ∘ some ∘ some)
    | exact ht.lift (some ∘ some ∘ some)
    | exact hf.lift (some ∘ some ∘ some)
    | exact hf.lift (some ∘ some ∘ some ∘ some)
    | exact hf.lift (some ∘ some ∘ some ∘ some ∘ some)
    | exact hf.lift (some ∘ some ∘ some ∘ some ∘ some ∘ some)
    | exact hg.lift (some ∘ some ∘ some ∘ some)
    | exact hg.lift (some ∘ some ∘ some ∘ some ∘ some)
    | exact hg.lift (some ∘ some ∘ some ∘ some ∘ some ∘ some ∘ some)

theorem compute_old (m : ModelsZF D) (hx : x ∈ D) (ht : t ∈ D) (hf : F ∈ D) (hg : G ∈ D) :
    compute D x t F G ∈ D :=
  (compute_tm (α := Unit) m (Tm.const hx) (Tm.const ht) (Tm.const hf) (Tm.const hg)).closed
    (fun _ => x) (fun _ => hx)

theorem check_rule (a b : ℕ) :
    pair (natZ a) (natZ b) ∈ compute D x t F G ↔ Rule D x t F G (natZ a) (natZ b) := by
  rw [compute,mem_sep]
  constructor
  · rintro ⟨_,_,_,_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  · exact fun h => ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,natZ_in_omega _⟩,
      _,natZ_in_omega _,_,natZ_in_omega _,rfl,h⟩

theorem exists_nat {P : Z → Prop} : (∃ i ∈ omegaZ, P i) ↔ ∃ n : ℕ, P (natZ n) :=
  ⟨by rintro ⟨i,h,t⟩; obtain ⟨n,rfl⟩ := omegaZ_cases h; exact ⟨n,t⟩,
    fun ⟨n,t⟩ => ⟨_,natZ_in_omega n,t⟩⟩

theorem all_lt {P : Z → Prop} (b : ℕ) : (∀ j ∈ natZ b, P j) ↔ ∀ j : ℕ, j < b → P (natZ j) :=
  ⟨fun h j t => h _ (natZ_lt.mpr t),
    by intro h i t; obtain ⟨j,l,rfl⟩ := natZ_cases t; exact h j l⟩

end Machine


end
end UniversalDet.Boundary

