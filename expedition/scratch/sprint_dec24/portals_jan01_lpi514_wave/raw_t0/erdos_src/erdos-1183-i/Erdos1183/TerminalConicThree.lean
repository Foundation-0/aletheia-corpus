import Erdos1183.TerminalConicGraph

/-! Three distinct rows share few letters if the moment differences
admit a vertical separator and one separator per common edge. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {ι : Type*} {S : Finset ι} {u v w : ι → ℤ}
variable {s k : ℕ} {x y z : ℤ} {Q : Form} {i j : ι}

def Fits (Q : Form) (S : Finset ι) (x y z : ℤ) (u v w : ι → ℤ) :=
  ∀ i ∈ S, Q.val x (u i) = Q.val y (v i) ∧ Q.val x (u i) = Q.val z (w i)

def Edge (S : Finset ι) (x y z : ℤ) (u v w : ι → ℤ) :=
  ∀ i ∈ S, ∃ R, Fits R S x y z u v w ∧ R.pure (y-x) (v i-u i) ≠ 0

theorem apart (hx : z ≠ x) (hy : z ≠ y)
    (hq : Q.C ≠ 0) (hf : Fits Q S x y z u v w) (he : Edge S x y z u v w)
    (hi : i ∈ S) (hj : j ∈ S) (hn : u j ≠ u i)
    (hv : v j-v i = u j-u i) (hw : w j-w i = u j-u i ∨ w j-w i = -(u j-u i)) : False := by
  obtain ⟨R,hr,hnz⟩ := he i hi
  obtain ⟨hu',hw'⟩ := hr i hi
  have hu : R.val x (u i+(u j-u i)) = R.val y (v i+(u j-u i)) := by
    rw [show u i+(u j-u i) = u j by omega,show v i+(u j-u i) = v j by omega]
    exact (hr j hj).1
  apply hnz
  apply Form.two (R := Q) hx hy (sub_ne_zero.mpr hn) hu' hw' hu
  rcases hw with hw|hw
  · right
    rw [show u i+(u j-u i) = u j by omega,show v i+(u j-u i) = v j by omega,
      show w i+(u j-u i) = w j by omega]
    exact ⟨hq,(hf i hi).1,(hf i hi).2,hf j hj⟩
  · left
    rw [show u i+(u j-u i) = u j by omega,show w i-(u j-u i) = w j by omega]
    exact (hr j hj).2

theorem many_common (hq : Q.C ≠ 0) (hk : 0 < k) (hc : 4*budgetArc s k < S.card)
    (hu : Times S u s) (hv : Times S v s) (hw : Times S w s)
    (hf : Fits Q S x y z u v w) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      (v j-v i = u j-u i ∨ v j-v i = -(u j-u i)) ∧
      (w j-w i = u j-u i ∨ w j-w i = -(u j-u i)) := by
  have hp := Form.price_eq hq hk hc hu hv (fun i hi => (hf i hi).1)
  have hp' := Form.price_eq hq hk hc hu hw (fun i hi => (hf i hi).2)
  let f := fun i => (Q.branch x y (u i) (v i), Q.branch x z (u i) (w i))
  have ht : (univ : Finset (Bool × Bool)).card < S.card := by
    simp [Fintype.card_prod]
    unfold budgetArc at hc
    have := Nat.zero_le (4*s/k)
    omega
  have hmap : ∀ i ∈ S, f i ∈ (univ : Finset (Bool × Bool)) := fun i _ => mem_univ _
  obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht hmap
  exact ⟨i,hi,j,hj,hn,
    Form.along_branch hq hp (hf i hi).1 (hf j hj).1 (congrArg Prod.fst he),
    Form.along_branch hq hp' (hf i hi).2 (hf j hj).2 (congrArg Prod.snd he)⟩

theorem three (hq : Q.C ≠ 0) (hk : 0 < k)
    (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (hu : Times S u s) (hv : Times S v s) (hw : Times S w s)
    (hf : Fits Q S x y z u v w)
    (h1 : Edge S x y z u v w) (h2 : Edge S x z y u w v) (h3 : Edge S y z x v w u) :
    S.card ≤ 4*budgetArc s k := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij,hm,hn⟩ := many_common hq hk hc hu hv hw hf
  have hi' : u j ≠ u i := fun he => hij (hu.1 hi hj he.symm)
  rcases hm with hm|hm
  · exact apart hy.symm hz.symm hq hf h1 hi hj hi' hm hn
  rcases hn with hn|hn
  · have hp : Fits Q S x z y u w v := fun t ht => (hf t ht).symm
    exact apart hx.symm hz hq hp h2 hi hj hi' hn (Or.inr hm)
  have hp : Fits Q S y z x v w u := fun t ht =>
    ⟨(hf t ht).1.symm.trans (hf t ht).2,(hf t ht).1.symm⟩
  exact apart hx hy hq hp h3 hi hj (by omega) (by omega) (Or.inr (by omega))

end Erdos1183.Terminal.Conic
