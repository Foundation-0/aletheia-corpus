import Erdos1183.AuxWitness
import Erdos1183.CleanSupport
import Erdos1183.TerminalBinomial
import Erdos1183.Uniform

/-! Fair auxiliary trials against an arbitrary function on main labels.
A fixed target can be listed separately, even when it is determined
by older choices. -/
namespace Erdos1183.Auxiliary
open Finset
open scoped Classical
noncomputable section

variable {B C : Type*} [DecidableEq B] [DecidableEq C]
    {s t : Finset ℕ} {b c d e : ℕ} {F : ℕ → B} {G : ℕ → C}

open Law Near Terminal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Bank ι}
    {key : ℕ → ι} {T : ℕ → Bool} {j : ℕ}

def failure (s : Finset ℕ) (F : ℕ → B) (key : ℕ → ι) (T : ℕ → Bool) (e : ℕ) :
    Set (ι → Bool) :=
  {x | ∃ f : B → Bool, (s.filter fun i => x (key i) ≠ (T i ^^ f (F i))).card ≤ e}

omit [Fintype ι] [DecidableEq B] in
theorem reads (s : Finset ℕ) (F : ℕ → B) (key : ℕ → ι) (T : ℕ → Bool) (e : ℕ) :
    Reads (κ := fun _ : ι => Bool) (s.image key) (fun x => x ∈ failure s F key T e) := by
  intro x y h
  simp only [failure,Set.mem_ofPred_eq]
  congr 1
  funext f
  have he := filter_congr (s := s) (p := fun i => x (key i) ≠ (T i ^^ f (F i)))
    (q := fun i => y (key i) ≠ (T i ^^ f (F i))) (fun i hi => by
      rw [h _ (mem_image_of_mem key hi)])
  rw [he]

theorem one (hp : ∀ i ∈ s, (p (key i)).1 = 1/2) (w : ℕ → Bool) :
    p.law.P {x | ∀ i ∈ s, x (key i) = w i} ≤ (1/2:ℝ)^(s.image key).card := by
  obtain ⟨Y,hy,hi,he⟩ := ((s : Set ℕ).surjOn_image key).exists_subset_injOn_image_eq
  lift Y to Finset ℕ using s.finite_toSet.subset hy
  have hy' : Y ⊆ s := mod_cast hy
  have hc : (Y.image key) = s.image key := coe_injective (by simpa using he)
  rw [← hc,card_image_of_injOn hi,← distinct_exact p Y key hi (fun i h => hp i (hy' h)) w]
  exact p.law.P_mono (fun _ h i hi => h i (hy' hi))

theorem probability (hp : ∀ i ∈ s, (p (key i)).1 = 1/2)
    (F : ℕ → B) (T : ℕ → Bool) (e : ℕ) :
    p.law.P (failure s F key T e) ≤
      ((2^(s.image F).card * binomSum s.card e : ℕ) : ℝ) * (1/2:ℝ)^(s.image key).card := by
  let E := s.powerset.filter fun Z => Z.card ≤ e
  let I := (s.image F).powerset ×ˢ E
  let w := fun (z : Finset B × Finset ℕ) (i : ℕ) =>
    (T i ^^ decide (F i ∈ z.1)) ^^ decide (i ∈ z.2)
  let A := fun z => {x : ι → Bool | ∀ i ∈ s, x (key i) = w z i}
  have hc : I.card ≤ 2^(s.image F).card * binomSum s.card e := by
    unfold I
    rw [card_product,card_powerset]
    exact Nat.mul_le_mul_left _ (record_ball le_rfl
      (fun _ h => mem_powerset.mp (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2))
  have hu : ∀ x ∈ failure s F key T e, ∃ z ∈ I, x ∈ A z := by
    rintro x ⟨f,hf⟩
    let S := (s.image F).filter fun j => f j = true
    let Z := s.filter fun i => x (key i) ≠ (T i ^^ f (F i))
    refine ⟨(S,Z),mem_product.mpr ⟨mem_powerset.mpr (filter_subset ..),
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),hf⟩⟩,?_⟩
    intro i hi
    change x (key i) = ((T i ^^ decide (F i ∈ S)) ^^ decide (i ∈ Z))
    simp only [S,Z,mem_filter,mem_image_of_mem F hi,hi,true_and]
    cases x (key i) <;> cases T i <;> cases f (F i) <;> decide
  refine (p.law.union_bound I A hu).trans ?_
  refine (sum_le_sum (s := I) (fun z _ => one hp (w z))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end
end Erdos1183.Auxiliary
