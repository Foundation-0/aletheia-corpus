import Erdos1183.TreePieceMix
import Erdos1183.TreeSoftScale
import Erdos1183.CleanTinyPolicy

/-! Sum over names selected before the word is sampled.
The hypotheses permit direct joint bounds on disjoint requests. -/

namespace Erdos1183.Tree.Pieces
open Finset Growth Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω ι : Type} [Fintype Ω] {μ : Law Ω} {n k b d : ℕ}
    {X : Ω → Finset ℕ} {W : Finset ℕ} {bad : Finset ℕ → Prop}

theorem using_names (hs : ∀ ω, X ω ⊆ W)
    (V : Finset ι) (Y : ι → Finset ℕ) (hv : V.card ≤ 2^d)
    (hh : ∀ S ⊆ W, bad S → ∃ i ∈ V, Y i ⊆ S)
    (hp : ∀ f : Fin k → ι, (∀ i, f i ∈ V) →
      (∀ i j, i ≠ j → Disjoint (Y (f i)) (Y (f j))) →
      μ.P {ω | ∀ i, Y (f i) ⊆ X ω} * 2^(((lg n+1)*b+d)*k) ≤ 1) :
    μ.P {ω | Packed bad (X ω) k} * n^(b*k) ≤ 1 := by
  let T := (univ : Finset (Fin k → ↥V)).filter fun f =>
    ∀ i j, i ≠ j → Disjoint (Y (f i).val) (Y (f j).val)
  let A : Set Ω := {ω | Packed bad (X ω) k}
  let E := fun f : Fin k → ↥V => {ω | ∀ i, Y (f i).val ⊆ X ω}
  have he (f : Fin k → ↥V) (hf : f ∈ T) :
      μ.P (E f) * 2^(((lg n+1)*b+d)*k) ≤ 1 :=
    hp (fun i => (f i).val) (fun _ => Subtype.property _) (mem_filter.mp hf).2
  have hu (ω : Ω) (hw : ω ∈ A) : ∃ f ∈ T, ω ∈ E f := by
    obtain ⟨g,hg,hg'⟩ := hw
    choose f hf hy using fun i => hh _ ((hg i).1.trans (hs ω)) (hg i).2
    exact ⟨fun i => ⟨f i,hf i⟩,mem_filter.mpr ⟨mem_univ _,fun i j hn =>
      (hg' i j hn).mono (hy i) (hy j)⟩,fun i => (hy i).trans (hg i).1⟩
  have ht : T.card ≤ 2^(d*k) := by
    apply (card_filter_le _ _).trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
    exact Nat.pow_le_pow_left hv _
  have hn : (n:ℝ)^(b*k) ≤ 2^((lg n+1)*(b*k)) := by
    exact_mod_cast ((show Bits n (lg n+1) from (lg_hi _).le).pow _).le
  refine (mul_le_mul_of_nonneg_left hn (μ.P_nn _)).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(d*k))
  rw [mul_assoc,← pow_add,one_mul,← Nat.mul_assoc,← Nat.add_mul]
  exact (Many.union_bits T E hu he).trans (by rw [mul_one];exact_mod_cast ht)

end
end Erdos1183.Tree.Pieces

