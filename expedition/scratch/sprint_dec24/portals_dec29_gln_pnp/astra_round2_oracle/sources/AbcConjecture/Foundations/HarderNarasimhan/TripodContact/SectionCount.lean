module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
open HarderNarasimhan FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def el (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_iff_apply_mem_elements {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ el A := Iff.rfl
theorem elements_le_elements {A B : M.Sub Unit} (h : A ≤ B) : el A ≤ el B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def tay (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def dv (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_eq_zero {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem act_ev {e : ℕ} (f : Fin e → M.W) : act M.W (ev K e) f () = ∑ i, f i := by simp [act_apply, ev]

theorem co_zero {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem act_divide_apply {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    act M.W (dv K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [act_apply, dv]

private theorem sum_choose_lt {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem taylorCoeff_divide {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (act M.W (dv K e) f) = co (j + 1) f := by
  simp only [co, act_divide_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_choose_lt (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem eq_zero_of_divide_eq_zero {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : act M.W (dv K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (act_divide_apply f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def Sec (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  directSumSub (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (directSumSub fun j : Fin e => P (l - j)).comap (tay K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (Sec A A' P e l).map (ev K e)

variable {A A' P}
theorem mem_Sec {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (Sec A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ el (A i) ∧ f i ∈ el (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ el (P (l - j)) := by
  refine and_congr (mem_directSumSub _ _) ((mem_directSumSub _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [co_eq_zero hj]; exact zero_mem _

theorem mem_Val {e : ℕ} {l : ℤ} {y : M.W} : y ∈ el (Val A A' P e l) ↔ ∃ f ∈ (Sec A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (act_ev f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (act_ev f).trans h⟩⟩

theorem Val_le (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := mem_Val.1 (mem_iff_apply_mem_elements.1 hy)
  have := (mem_Sec.1 hf).2 0
  rwa [co_zero, h, Nat.cast_zero, sub_zero] at this

theorem Sec_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : Sec A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_Sec.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem divide_mem_sections {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (Sec A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    act M.W (dv K e) f ∈ (Sec A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := mem_Sec.1 hf
  refine mem_Sec.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : act M.W (dv K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, act_divide_apply, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, elements_le_elements (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [act_divide_apply]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [elements_le_elements (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [taylorCoeff_divide, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem length_tripodSections_succ_le (e : ℕ) (l : ℤ) :
    lg (Sec A A' P (e + 1) l) ≤ lg (Val A A' P (e + 1) l) + lg (Sec A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := Sec A A' P (e + 1) l ⊓ PP.Sub.comap (ev K (e + 1)) ⊥ with hZ
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (act_ev f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ PP.Sub.comap (dv K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => eq_zero_of_divide_eq_zero (zero f hf.1) hf.2
  have im : Z.map (dv K e) ≤ Sec A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact divide_mem_sections hA hA' hf.1 (zero f hf)
  rw [length_eq_map_add_ker (ev K (e + 1)), ← hZ, length_eq_map_add_ker (dv K e) Z, ker, length_bot₂, add_zero]
  exact add_le_add le_rfl (length_mono₂ im)

theorem length_tripodSections_le_sum {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    lg (Sec A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, lg (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [Sec_eq_bot h, length_bot₂]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (length_tripodSections_succ_le hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end AbcFoundations.JetTheory.TripodContact
