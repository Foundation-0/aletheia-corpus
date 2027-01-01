import Erdos1183.PrimeAverage

/-! Choose all primes at once. The frequency y is independent of the selected
prime tuple because the target modulus is already fixed. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)

def frequencies (L R : ℕ) [NeZero R] := (univ : Finset (ZMod R)).filter (High L)

def spectralCost {m : ℕ} (L : ℕ) (p : Fin m → ℕ) (R : ℕ) [NeZero R] : ℝ :=
  ∑ y ∈ frequencies L R, ∏ i, energy L y (p i)

theorem choose_primes {L m r : ℕ} (hL : 0 < L) (hr : (L+2)*R ≤ 2^r)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p.Coprime R)
    (hm : m * (L * (L*((2*L+3)*r)) + 1) ≤ s.card) :
    ∃ p : Fin m → ℕ, Function.Injective p ∧ (∀ i, p i ∈ s) ∧
      spectralCost L p R ≤ R * (3*(L:ℝ))^m := by
  let t := L * (L*((2*L+3)*r)) + 1
  obtain ⟨v,hv⟩ := split_pools s hm
  let T := fun i : Fin m => univ.image (fun j : Fin t => (v i j).val)
  have hc : ∀ i, (T i).card = t := by
    intro i
    have hi : Function.Injective (fun j : Fin t => (v i j).val) := by
      intro j k e
      exact congrArg Prod.snd (@hv (i,j) (i,k) (Subtype.ext e))
    simp only [T,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  letI hn (i : Fin m) : Nonempty (T i) := by
    have h : 0 < (T i).card := by rw [hc]; exact Nat.succ_pos _
    exact (card_pos.mp h).to_subtype
  have ht : ∀ i, T i ⊆ s := by
    intro i p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact (v i j).property
  let ρ : ∀ i, Law (T i) := fun i => Law.uniform _
  let μ := Law.product ρ
  let G (y : ZMod R) (x : ∀ i, T i) : ℝ := ∏ i, energy L y (x i).val
  let F (x : ∀ i, T i) : ℝ := ∑ y ∈ frequencies L R, G y x
  obtain ⟨x,_,hx⟩ := μ.exists_le F
  refine ⟨fun i => (x i).val, ?_,fun i => ht i (x i).property, hx.trans ?_⟩
  · intro i j h
    obtain ⟨a,_,ha⟩ := mem_image.mp (x i).property
    obtain ⟨b,_,hb⟩ := mem_image.mp (x j).property
    have he : v i a = v j b := Subtype.ext (ha.trans (h.trans hb.symm))
    exact congrArg Prod.fst (@hv (i,a) (j,b) he)
  · unfold F
    rw [Law.E_sum μ (frequencies L R) G]
    calc
      _ ≤ ∑ _y ∈ frequencies L R, (3*(L:ℝ))^m := by
        apply sum_le_sum
        intro y hy
        unfold μ G
        let g := fun i (x : T i) => energy L y x.val
        rw [Law.E_prod ρ univ g]
        have he : (3*(L:ℝ))^m = ∏ _i : Fin m, 3*(L:ℝ) := by simp
        rw [he]
        apply prod_le_prod₀ (fun i _ => (ρ i).E_nn fun _ => energy_nn _ _ _)
        intro i _
        apply energy_average hL (mem_filter.mp hy).2 (fun p hp => hs p (ht i hp))
        rw [hc]
        exact (Nat.mul_le_mul_left L (bad_count L y hr)).trans (Nat.le_succ _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hh : (frequencies L R).card ≤ R := by
          simpa [ZMod.card] using (card_le_univ (frequencies L R))
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)

end
end Erdos1183.Slot
