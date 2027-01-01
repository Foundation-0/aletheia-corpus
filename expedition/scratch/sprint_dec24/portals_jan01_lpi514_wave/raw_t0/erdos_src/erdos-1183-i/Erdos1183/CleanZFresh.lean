import Erdos1183.CleanZ

/-!
After replacing the first-conditioned copy, expose an exterior word
and its synthetic occupied parts. The fresh G signs are renewed and
the synthetic sparsity requirement is integrated last.
-/
namespace Erdos1183.Near.Fresh
open Finset Law
open scoped Classical
noncomputable section

variable {s d b L : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] {a : Fresh s ι} {p : Bank ι}
    {z n : ℝ} {old ext : Finset ι} {f : (ι → Bool) → ℝ}
    {W Z : (ι → Bool) → Word s} {key : Fin s → K} {tag : K → ι}
    {B : Set (ι → Bool)}

theorem Valid.supermask (v : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hz : Reads ext Z) (hd : Disjoint ext a.scope)
    (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (ht : Function.Injective tag)
    (hp : ∀ k, (p (tag k)).1 = z/2) (hm : Double key)
    (htg : univ.image tag ⊆ ext) (ho : Disjoint old (univ.image tag))
    (hb : 80*(b:ℝ) ≤ z*s)
    (bad : ∀ x ∈ B, x ∘ tag ∈ coarse key (flip (W x) (draw a.key x)) (Z x) b L) :
    8^b * p.law.E (fun x => f x * ind B x) ≤
      freshPrice n s L d * Real.exp (-z*s/32) * p.law.E f := by
  let M := fun x : ι → Bool => draw key (x ∘ tag)
  let C := {x : ι → Bool | x ∘ tag ∈ sparse K b}
  let g := fun x => (2:ℝ)^(b*2) * ind C x
  have htag : Reads (κ := fun _ : ι => Bool) (univ.image tag) (fun x => x ∘ tag) :=
    fun _ _ e => funext fun i => e _ (mem_image_of_mem tag (mem_univ _))
  have hg : Reads (univ.image tag) g :=
    htag.comp (fun y => (2:ℝ)^(b*2) * ind (sparse K b) y)
  have hi : Reads ext M := (htag.mono htg).comp (draw key)
  have hng : ∀ x, 0 ≤ g x := fun _ => mul_nonneg (by positivity) (ind_nn _ _)
  have hc : ∀ x ∈ B, 2^(M x \ a.stale).card ≤ g x := by
    intro x hx
    have he : x ∈ C := (bad x hx).1
    unfold g
    rw [ind_of_mem he,mul_one]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans
      (hm.draw_size (bad x hx).1))
  have he := v.extend hn hs hf hnf ha hw hz hi hd (hg.mono htg) hng hc
    (fun x hx => (bad x hx).2)
  have hP : p.law.P C ≤ 2^b * Real.exp (-z*s/8) :=
    (Bank.replica_P hr ht hp (sparse K b)).le.trans (sparse_sites hm hr b)
  have hE : p.law.E g ≤ 2^(b*2) * (2^b * Real.exp (-z*s/8)) := by
    unfold g
    rw [Law.E_mul]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have hF : p.law.E (fun x => f x * g x) = p.law.E f * p.law.E g :=
    factor p.trial hf hg ho
  rw [hF] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 8^b)).trans ?_
  have hG := (mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 8^b)).trans
    (compressed_price hb)
  calc
    _ = freshPrice n s L d * (8^b * p.law.E g) * p.law.E f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (freshPrice_nn hn _ _ _)) (p.law.E_nn hnf)

end
end Erdos1183.Near.Fresh
