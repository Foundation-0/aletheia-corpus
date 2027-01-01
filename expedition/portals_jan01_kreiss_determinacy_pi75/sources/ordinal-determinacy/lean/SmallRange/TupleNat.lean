import SmallRange.BitNames

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

namespace Bits

def Next (i j : Z) :=
  i ∈ j ∧ (∀ x ∈ i, x ∈ j) ∧ ∀ x ∈ j, x = i ∨ x ∈ i

theorem next_iff {i j : Z} : Next i j ↔ j = insert i i := by
  constructor
  · rintro ⟨a,b,c⟩
    ext k
    rw [mem_insert_iff]
    exact ⟨c _,by rintro (rfl|h); exact a; exact b _ h⟩
  rintro rfl
  exact ⟨mem_insert _ _,fun _ => mem_insert_of_mem _,fun _ => mem_insert_iff.mp⟩

theorem step (i : ℕ) : Next (natZ i) (natZ (i+1)) := next_iff.mpr (natZ_step _)

/- These finite computation tables give a formula for the natural pairing
without naming any prechosen graph in the ordinal definition. -/
def Run (D w z a b c : Z) (S : Z → Z → Prop) :=
  ∃ t ∈ w, Next b t ∧ ∃ F ∈ D, IsFunc t w F ∧ pair z a ∈ F ∧ pair b c ∈ F ∧
    ∀ i ∈ b, ∃ j ∈ w, Next i j ∧ ∃ x ∈ w, ∃ y ∈ w,
      pair i x ∈ F ∧ pair j y ∈ F ∧ S x y

theorem run_iff (d : ModelsZF D) {S : Z → Z → Prop} (f : ℕ → ℕ)
    (v : ∀ i y, S (natZ (f i)) y ↔ y = natZ (f (i+1))) (b : ℕ) :
    Run D omegaZ (natZ 0) (natZ (f 0)) (natZ b) x S ↔ x = natZ (f b) := by
  constructor
  · rintro ⟨t,_,_,F,_,m,u,g,h⟩
    have j := (isFunc_iff.mp m).2.1
    have k (i : ℕ) (a : i ≤ b) : pair (natZ i) (natZ (f i)) ∈ F := by
      induction i with
      | zero => exact u
      | succ i ih =>
        obtain ⟨z,_,p,y,_,w,_,l,r,e⟩ := h _ (natZ_lt.mpr a)
        rw [(next_iff.mp p).trans (natZ_step i).symm] at r
        rw [j l (ih (Nat.le_of_succ_le a))] at e
        rwa [← (v i w).mp e]
    exact j g (k _ le_rfl)
  rintro rfl
  let g := Function.extend natZ (natZ ∘ f) (fun _ => natZ 0)
  have i : Function.Injective natZ := fun _ _ => natZ_inj.mp
  have a (l) : g (natZ l) = natZ (f l) := i.extend_apply _ _ _
  have u (l) (m : l ∈ omegaZ) : g l ∈ omegaZ := by
    obtain ⟨k,rfl⟩ := omegaZ_cases m
    rw [a]
    exact natZ_in_omega _
  have p (l) (k : l ≤ b) : pair (natZ l) (natZ (f l)) ∈ graphOn (natZ (b+1)) g :=
    pair_graphOn.mpr ⟨natZ_lt.mpr (Nat.lt_succ_of_le k),(a _).symm⟩
  refine ⟨_,natZ_in_omega _,step b,_,finite_graph d g (fun _ h =>
    d.trans _ d.omega_mem (u _ h)) (b+1),graph_fn (fun _ h =>
      u _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans h (natZ_in_omega _))),
    p _ (Nat.zero_le _),p _ le_rfl,?_⟩
  intro l h
  obtain ⟨j,k,rfl⟩ := natZ_cases h
  exact ⟨_,natZ_in_omega _,step j,_,natZ_in_omega _,_,natZ_in_omega _,
    p _ k.le,p _ k,(v _ _).mpr rfl⟩

def Sum (D w z a b c : Z) := Run D w z a b c Next
def Product (D w z a b c : Z) := Run D w z z b c (fun x y => Sum D w z x a y)

theorem sum_iff (d : ModelsZF D) (a b : ℕ) :
    Sum D omegaZ (natZ 0) (natZ a) (natZ b) x ↔ x = natZ (a+b) := by
  exact run_iff d (fun i => a+i) (fun i y => next_iff.trans (by rw [←natZ_step]; rfl)) b

theorem product_iff (d : ModelsZF D) (a b : ℕ) :
    Product D omegaZ (natZ 0) (natZ a) (natZ b) x ↔ x = natZ (a*b) := by
  refine run_iff d (fun i => a*i) ?_ b
  intro i y
  rw [Nat.mul_succ]
  exact sum_iff d _ _

end Bits
end
end VerificationMaster.SmallRange.Prefix
