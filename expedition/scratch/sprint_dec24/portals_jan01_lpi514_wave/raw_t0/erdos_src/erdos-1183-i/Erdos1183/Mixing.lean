import Erdos1183.PrimeSelect
import Erdos1183.OrderCount
import Erdos1183.Inversion

/-! Pull the modulus outside the slot by using the inverse of each prime
in the prescribed fast period. The resulting weights are local in the primes. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


variable {L m : ℕ} {p : Fin m → ℕ}

abbrev Choice (p : Fin m → ℕ) := ∀ i : Fin m, Fin (p i-1)

def coefficient (R : ℕ) (p : Fin m → ℕ) (b : Choice p) (i : Fin m) : ZMod R :=
  ((b i).val + 1 : ZMod R) * (p i : ZMod R)⁻¹

def intensity (L R : ℕ) [NeZero R] (w : Fin m → ZMod R) : ℝ :=
  ∑ y ∈ frequencies L R, ∏ i, ‖binSum L (y*w i)‖^2

def Mixed (L R : ℕ) [NeZero R] (w : Fin m → ZMod R) : Prop :=
  R * intensity L R w ≤ ((L:ℝ)^m)^2

theorem mixed_grid {w : Fin m → ZMod R} (hw : Mixed L R w) (v : ZMod R) :
    ((univ.filter (fun x : Fin m → Fin L => (∑ i, (x i).val*w i) = v)).card : ℝ) * R ≤
      ((L:ℝ)^2+1) * L^m := by
  let f (y : ZMod R) := ∏ i, ‖binSum L (y*w i)‖
  let S := frequencies L R
  let T := univ.filter (fun z : ZMod R => ¬ High L z)
  have hsn : ∀ y, 0 ≤ f y := fun y => prod_nonneg fun _ _ => norm_nonneg _
  have hh : ∑ y ∈ S, f y ≤ (L:ℝ)^m := by
    have hs : (S.card : ℝ) ≤ R := by exact_mod_cast (by simpa [ZMod.card] using card_le_univ S : S.card ≤ R)
    have he : ∑ y ∈ S, f y^2 = intensity L R w := by
      simp only [S,f,intensity,prod_pow]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ _y ∈ S, (1:ℝ)^2) * (∑ y ∈ S, f y^2) := by
        simpa only [one_mul] using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f
      _ ≤ (R : ℝ) * intensity L R w := by
        rw [one_pow,sum_const,nsmul_eq_mul,mul_one]
        exact mul_le_mul hs he.le (by positivity) (by positivity)
      _ ≤ _ := hw
  have ht : ∑ y ∈ T, f y ≤ (L:ℝ)^2 * L^m := by
    calc
      _ ≤ ∑ _y ∈ T, (L:ℝ)^m := by
        apply sum_le_sum
        intro y _
        have hs : (L:ℝ)^m = ∏ _i : Fin m, (L:ℝ) := by simp
        rw [hs]
        exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => binSum_norm _ _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show T.card ≤ L^2 from low_bound L)
  refine (grid_bound L w v).trans ?_
  change (∑ y, f y) ≤ _
  rw [← sum_filter_add_sum_filter_not univ (High L) f,add_mul,one_mul,add_comm _ ((L:ℝ)^m)]
  exact add_le_add hh ht

def draw (q : ℕ) (hp : q.Prime) : Law (Fin (q-1)) :=
  let _ : Nonempty (Fin (q-1)) := ⟨⟨0,by have := hp.two_le; omega⟩⟩
  Law.uniform _

def drawings {p : Fin m → ℕ} (hp : ∀ i, (p i).Prime) : Law (Choice p) :=
  Law.product fun i => draw (p i) (hp i)

theorem draw_energy (L : ℕ) (y : ZMod R) {q : ℕ} (hp : q.Prime) :
    (draw q hp).E (fun b =>
      ‖binSum L (y*(((b.val : ZMod R)+1)*(q : ZMod R)⁻¹))‖^2) = energy L y q := by
  have : Nonempty (Fin (q-1)) := ⟨⟨0,by have := hp.two_le; omega⟩⟩
  unfold draw
  rw [Law.E_uniform, Fintype.card_fin]
  unfold energy
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun b =>
      ‖binSum L (((b : ZMod R)+1)*((q : ZMod R)⁻¹*y))‖^2)]
  exact sum_congr rfl fun i _ => by
    rw [mul_comm y,mul_assoc]

theorem mean_intensity (L R : ℕ) [NeZero R] (hp : ∀ i, (p i).Prime) :
    (drawings hp).E (fun b => intensity L R (coefficient R p b)) = spectralCost L p R := by
  let G (y : ZMod R) (i : Fin m) (b : Fin (p i-1)) :=
    ‖binSum L (y*(((b.val : ZMod R)+1)*(p i : ZMod R)⁻¹))‖^2
  rw [show (fun b => intensity L R (coefficient R p b)) =
    fun b => ∑ y ∈ frequencies L R, ∏ i, G y i (b i) from rfl]
  rw [Law.E_sum (drawings hp) (frequencies L R) (fun y (b : Choice p) => ∏ i, G y i (b i))]
  apply sum_congr rfl
  intro y _
  unfold drawings
  rw [Law.E_prod _ univ (G y)]
  exact prod_congr rfl fun i _ => draw_energy L y (hp i)

/-- A set of additional conditions, such as the gap conditions for the rotation,
can be imposed while keeping the modular counts. -/
theorem choose_mixed (hL : 0 < L) (hp : ∀ i, (p i).Prime)
    (hs : spectralCost L p R ≤ R * (3*(L:ℝ))^m)
    (hlarge : 4*(R:ℝ)^2*3^m ≤ (L:ℝ)^m)
    {A : Set (Choice p)} (ha : (drawings hp).P A ≤ 1/2) :
    ∃ b : Choice p, b ∉ A ∧ Mixed L R (coefficient R p b) := by
  let t := ((L:ℝ)^m)^2
  let f := fun b => (R:ℝ) * intensity L R (coefficient R p b)
  have ht : 0 < t := by unfold t; positivity
  have hn : ∀ b, 0 ≤ f b := by
    intro b
    unfold f intensity
    positivity
  have he : (drawings hp).E f ≤ t/4 := by
    unfold f
    rw [Law.E_mul,mean_intensity]
    refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
    rw [mul_pow]
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (L:ℝ)^m by positivity)]
  obtain ⟨b,_,hb,hc⟩ := (drawings hp).select_cost hn ht
    (by linarith only [he,mul_le_mul_of_nonneg_left ha ht.le,ht])
  exact ⟨b,hb,hc.le⟩

end
end Erdos1183.Slot
