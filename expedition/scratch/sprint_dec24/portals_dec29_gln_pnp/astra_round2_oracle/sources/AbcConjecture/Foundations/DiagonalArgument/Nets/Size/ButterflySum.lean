module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size.AdderTreeThermometerCode

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
namespace Size
variable {T : ℕ}

def unit (T i : ℕ) : Bits T := fun j => if j.1 = i then 1 else 0

lemma unit_add_self (i : ℕ) : unit T i + unit T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def butterflySum (c : Bits T → ℕ) : ℕ → Bits T → ℕ
  | 0, g => c g
  | i + 1, g => butterflySum c i g + butterflySum c i (g + unit T i)

variable {c : Bits T → ℕ} {m : ℕ}

lemma butterflySum_le (h : ∀ g, c g ≤ m) : ∀ i g, butterflySum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [butterflySum] using h g
  | i + 1, g => by
    have h1 := butterflySum_le h i g
    have h2 := butterflySum_le h i (g + unit T i)
    rw [butterflySum, pow_succ, mul_right_comm]; omega

lemma sum_butterflySum : ∀ i, ∑ g, butterflySum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [butterflySum]
  | i + 1 => by
    have : ∑ g, butterflySum c i (g + unit T i) = ∑ g, butterflySum c i g :=
      Equiv.sum_comp (Equiv.addRight (unit T i)) (butterflySum c i)
    simp only [butterflySum, sum_add_distrib, this, sum_butterflySum i]; ring

lemma butterflySum_add_unit : ∀ i j, j < i → ∀ g, butterflySum c i (g + unit T j) = butterflySum c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [butterflySum, butterflySum, add_assoc, unit_add_self, add_zero, add_comm]
    · rw [butterflySum, butterflySum, add_right_comm, butterflySum_add_unit i j l, butterflySum_add_unit i j l]

lemma const_of_unit (h : ∀ j < T, ∀ g, c (g + unit T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : Bits T) = unit T a := funext fun j => by simp [unit, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma butterflySum_last (g) : butterflySum c T g = ∑ g, c g := by
  have k := const_of_unit (butterflySum_add_unit (c := c) T)
  have := sum_butterflySum (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma eq_butterflySum_iff (r : Bits T → Fin (T + 1) → ℕ) : (∀ g i, r g i = butterflySum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + unit T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma budget_coverNet_sum_wt_le_butterfly {a : (ι → F) → J → F} (ha : ∀ j, Lit (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hJ : card J ≤ 2 ^ T) : HasCoverNet (100 * (card J + (T + 1) ^ 2)) fun x : Bits T → ι → F =>
      ind (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, Lit fun x : Bits T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => Lit.var _
  have : Nonempty (Bits T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine rc_congr (rc_sum (rc_of (plainNet_and (plainNet_and (count (fun j => (ha j).ren fun i => (0, .inl i)) (v 0 0))
    (isPlainNet_forall fun i : Fin T => isPlainNet_add _ (v 0 i.castSucc) (v (unit T i) i.castSucc) (v 0 i.succ) (Lit.const 0)))
    (NetAux.cmp_aux _ (v 0 (.last T)) (fun k => Lit.const (vn (2 * T + 1) σ k)) (Lit.const 1) (Lit.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, butterflySum (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := butterflySum_le (fun g => (wt_le _).trans hJ) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_ind, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, nv_vn_of_lt_two_pow hσ,
    ← le_iff_lt_or_eq]
  refine (NetAux.sum_ind (fun g p => vn _ (butterflySum (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← eq_butterflySum_iff (c := fun g => wt (a (x g))) fun g i => nv fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (eq_vn_of_nv_eq (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact nv_vn_of_lt_two_pow (hlt i g)
  · rintro rfl
    simp only [nv_vn_of_lt_two_pow (hlt _ _)]
    simp only [Fin.val_last, butterflySum_last, forall_const]

lemma budget_coverNet_indicator_sum_weight_le {a : (ι → F) → J → F} (ha : ∀ j, Lit (a · j)) (σ : ℕ) (hJ : card J ≤ 2 ^ T) :
    HasCoverNet (100 * (card J + (T + 1) ^ 2)) fun x : Bits T → ι → F => ind (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact budget_coverNet_sum_wt_le_butterfly ha h hJ
  refine rc_congr (rc.loc plainNet_one) le_rfl fun x => ?_
  rw [prod_const_one, ind_pos]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (wt_le _).trans hJ
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end Size
end
end AbcFoundations.Diagonal
