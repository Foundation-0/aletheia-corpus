import Erdos1183.TerminalInterface
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Bounded integral projection. Choose as many genuine rank relation
columns as possible while keeping a nonsingular square matrix completed
by standard coordinate columns. Cramer coordinates at any remaining
standard column then vanish on every genuine relation. -/

namespace Erdos1183.Terminal

open Finset Matrix
open scoped Classical

variable {S : Finset ℕ} {k s : ℕ} {c : ℕ → Fin k → ℤ}
variable {J : Finset (Fin k)} {r : Fin k → Quad} {i : Fin k} {q : Quad}

def relationMatrix (c : ℕ → Fin k → ℤ) (J : Finset (Fin k)) (r : Fin k → Quad) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun a i => if i ∈ J then (r i).eval c a else (1 : Matrix (Fin k) (Fin k) ℤ) a i

theorem relationMatrix_update :
    relationMatrix c (insert i J) (Function.update r i q) =
      (relationMatrix c J r).updateCol i (q.eval c) := by
  ext a j
  by_cases he : j = i
  · subst j
    simp [relationMatrix,updateCol_self]
  · rw [updateCol_ne he]
    simp [relationMatrix,he]

theorem max_relations (hS : S.Nonempty) (c : ℕ → Fin k → ℤ) :
    ∃ J r, (∀ i, (r i : Quad).In S) ∧ (relationMatrix c J r).det ≠ 0 ∧
      ∀ i ∉ J, ∀ q : Quad, q.In S → (relationMatrix c J r).cramer (q.eval c) i = 0 := by
  let admissible := fun J =>
    ∃ r : Fin k → Quad, (∀ i, (r i).In S) ∧ (relationMatrix c J r).det ≠ 0
  let R := univ.powerset.filter admissible
  have hn : R.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    let q : Quad := ⟨x,x,x,x⟩
    have he : relationMatrix c ∅ (fun _ => q) = 1 := by ext; simp [relationMatrix]
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ => q,fun _ => ⟨hx,hx,hx,hx,rfl⟩,by rw [he,det_one]; decide⟩⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image R Finset.card hn
  obtain ⟨-,r,hr,hne⟩ := mem_filter.mp hj
  refine ⟨J,r,hr,hne,?_⟩
  intro i hi q hq
  by_contra h
  have hm : insert i J ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Function.update r i q,?_,?_⟩
    · intro j
      by_cases he : j=i
      · subst j
        simpa using hq
      · simpa [he] using hr j
    · rw [relationMatrix_update]
      exact h
  have hbad := hmax _ hm
  rw [card_insert_of_notMem hi] at hbad
  omega

theorem det_bound {H : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hm : ∀ a i, (M a i).natAbs ≤ H) : M.det.natAbs ≤ k.factorial*H^k := by
  rw [det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), H^k := by
      apply sum_le_sum
      intro σ _
      simp only [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul,Int.natAbs_prod]
      calc
        _ ≤ ∏ _i : Fin k, H := prod_le_prod fun i _ => hm (σ i) i
        _ = H^k := by simp
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem relation_bound (hc : ∀ x ∈ S, ∀ i, (c x i).natAbs ≤ s)
    (hr : ∀ i, (r i).In S) (a i : Fin k) :
    (relationMatrix c J r a i).natAbs ≤ 4*s+1 := by
  simp only [relationMatrix,Matrix.of_apply]
  split
  · obtain ⟨hx,hy,hz,ht,-⟩ := hr i
    have h1 := hc _ hx a
    have h2 := hc _ hy a
    have h3 := hc _ hz a
    have h4 := hc _ ht a
    simp only [Quad.eval,Pi.sub_apply,Pi.add_apply]
    omega
  · rw [Matrix.one_apply]
    split <;> simp

variable {M : Matrix (Fin k) (Fin k) ℤ}

noncomputable def correctedCoeff (M : Matrix (Fin k) (Fin k) ℤ)
    (J : Finset (Fin k)) (c : ℕ → Fin k → ℤ) (x : ℕ) (i : Fin k) : ℤ :=
  if i ∈ J then M.det.sign * M.cramer (c x) i else 0

theorem projection_cost (hm : ∀ a i, (M a i).natAbs ≤ 4*s+1)
    (hdet : M.det ≠ 0) (J : Finset (Fin k)) (hc : ∀ x ∈ S, ∀ i, (c x i).natAbs ≤ s)
    (x : ℕ) (hx : x ∈ S) :
    M.det.natAbs + 4*(∑ i, (correctedCoeff M J c x i).natAbs) ≤ projectionCost k s := by
  let D := k.factorial*(4*s+1)^k
  have hd : M.det.natAbs ≤ D := det_bound M hm
  have hb : ∀ i, (correctedCoeff M J c x i).natAbs ≤ D := by
    intro i
    unfold correctedCoeff
    split
    · rw [Int.natAbs_mul,Int.natAbs_sign_of_ne_zero hdet,one_mul,cramer_apply]
      apply det_bound
      intro a j
      by_cases he : j=i
      · subst j
        rw [updateCol_self]
        have := hc _ hx a
        omega
      · rw [updateCol_ne he]
        exact hm _ _
    · exact Nat.zero_le _
  have hsum : ∑ i, (correctedCoeff M J c x i).natAbs ≤ k*D := by
    calc
      _ ≤ ∑ _i : Fin k, D := sum_le_sum fun i _ => hb i
      _ = _ := by simp
  change _ ≤ (1+4*k)*D
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end Erdos1183.Terminal
