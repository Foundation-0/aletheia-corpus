import Erdos1183.TerminalCramer

/-! Integral separation in fixed dimension. A failed separation gives
a bounded certificate using at most the ambient dimension many rows. -/

namespace Erdos1183.Terminal.Conic
open Finset Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} {n K : ℕ} {ok : ι → Prop} {v : ι → Fin n → ℤ}
variable {J : Finset (Fin n)} {r : Fin n → ι} {i : Fin n} {x : ι}

def matrix (v : ι → Fin n → ℤ) (J : Finset (Fin n)) (r : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a i => if i ∈ J then v (r i) a else (1 : Matrix (Fin n) (Fin n) ℤ) a i

theorem matrix_update :
    matrix v (insert i J) (Function.update r i x) = (matrix v J r).updateCol i (v x) := by
  ext a j
  by_cases he : j=i
  · subst j
    simp [matrix,updateCol_self]
  · rw [updateCol_ne he]
    simp [matrix,he]

theorem complete (ho : ∃ i, ok i) (v : ι → Fin n → ℤ) :
    ∃ J r, (∀ i, ok (r i)) ∧ (matrix v J r).det ≠ 0 ∧
      ∀ i ∉ J, ∀ x, ok x → (matrix v J r).cramer (v x) i = 0 := by
  let admissible := fun J => ∃ r : Fin n → ι, (∀ i, ok (r i)) ∧ (matrix v J r).det ≠ 0
  let R := univ.powerset.filter admissible
  have hn : R.Nonempty := by
    obtain ⟨x,hx⟩ := ho
    have he : matrix v ∅ (fun _ => x) = 1 := by ext; simp [matrix]
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ => x,fun _ => hx,by rw [he,det_one]; decide⟩⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image R Finset.card hn
  obtain ⟨-,r,hr,hne⟩ := mem_filter.mp hj
  refine ⟨J,r,hr,hne,?_⟩
  intro i hi x hx
  by_contra h
  have hm : insert i J ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Function.update r i x,?_,?_⟩
    · intro j
      by_cases he : j=i
      · subst j
        simpa using hx
      · simpa [he] using hr j
    · rw [matrix_update]
      exact h
  have hbad := hmax _ hm
  rw [card_insert_of_notMem hi] at hbad
  omega

def budget (n K : ℕ) := n.factorial * K^n

def Separated (ok : ι → Prop) (v : ι → Fin n → ℤ) (y : Fin n → ℤ) :=
  ∃ q : Fin n → ℤ, (∀ x, ok x → q ⬝ᵥ v x = 0) ∧ q ⬝ᵥ y ≠ 0

structure Certificate (ok : ι → Prop) (v : ι → Fin n → ℤ) (y : Fin n → ℤ) (K : ℕ) where
  d : ℤ
  r : Fin n → ι
  c : Fin n → ℤ
  valid : ∀ i, ok (r i)
  nonzero : d ≠ 0
  size : d.natAbs ≤ budget n K
  price : ∀ i, (c i).natAbs ≤ budget n K
  apply : ∑ i, c i • v (r i) = d • y

theorem alternative (ho : ∃ i, ok i) (hk : 0 < K) (hv : ∀ x, ok x → ∀ j, (v x j).natAbs ≤ K)
    {y : Fin n → ℤ} (hy : ∀ j, (y j).natAbs ≤ K) :
    Separated ok v y ∨ Nonempty (Certificate ok v y K) := by
  obtain ⟨J,r,hr,hdet,hz⟩ := complete ho v
  let M := matrix v J r
  by_cases h : ∃ i ∉ J, M.cramer y i ≠ 0
  · obtain ⟨i,hi,he⟩ := h
    left
    refine ⟨M.adjugate i,?_,?_⟩
    · intro a ha
      have hx : M.cramer (v a) i = 0 := hz i hi _ ha
      rwa [cramer_eq_adjugate_mulVec] at hx
    · rwa [cramer_eq_adjugate_mulVec] at he
  right
  have hm : ∀ a i, (M a i).natAbs ≤ K := by
    intro a i
    simp only [M,matrix,Matrix.of_apply]
    split
    · exact hv _ (hr i) _
    · rw [Matrix.one_apply]
      split <;> simp <;> omega
  refine ⟨M.det,r,M.cramer y,hr,hdet,det_bound M hm,?_,?_⟩
  · intro i
    rw [cramer_apply]
    apply det_bound
    intro a j
    by_cases he : j=i
    · subst j
      rw [updateCol_self]
      exact hy _
    · rw [updateCol_ne he]
      exact hm _ _
  · rw [← mulVec_cramer]
    funext a
    rw [Finset.sum_apply,mulVec,dotProduct]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp only [Pi.smul_apply,zsmul_eq_mul]
      simp [M,matrix,hi,mul_comm]
    · have hf : M.cramer y i = 0 := of_not_not fun hn => h ⟨i,hi,hn⟩
      rw [hf,zero_smul,mul_zero]
      rfl

end
end Erdos1183.Terminal.Conic
