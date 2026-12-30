module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber
public import AbcConjecture.Foundations.HarderNarasimhan.LoweringGroup.TransferUnit

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LoweringGroup
open HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

structure Unip (G : IntGrading M) (P : ℤ → M.Sub Unit) (u w : M.toPP.defEnd) : Prop where
  anti : Antitone P
  contact : ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.ge i).mapEnd u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  inv_up : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def vandermondeConvolution (G : IntGrading M) (u : M.toPP.defEnd) (n : ℕ) : M.toPP.defEnd :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.fn (binomFn K (-1) 0 p.1) * u * G.fn (binomFn K 1 0 p.2)

variable {G : IntGrading M} {P : ℤ → M.Sub Unit} {u w : M.toPP.defEnd}

theorem binomialSum_block_vandermonde (n : ℕ) (a b : ℤ) :
    G.π a * vandermondeConvolution G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [vandermondeConvolution, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [fn_mul_fn_block, binomFn, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace Unip
variable (h : Unip G P u w)
include h

theorem vandermonde_binomialSum_block_eq_zero (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * vandermondeConvolution G u n * G.π b = 0 := by
  rw [binomialSum_block_vandermonde]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem vandermonde_mapEnd_inv_binomialSum_le (n : ℕ) (j : ℤ) : (G.ge j).mapEnd (w * vandermondeConvolution G u n) ≤ G.ge (j - n) := by
  have le : (G.ge j).mapEnd (vandermondeConvolution G u n) ≤ P (j - n) := PP.Sub.mapEnd_sum_le fun p hp => by
    rw [PP.Sub.mapEnd_mul, PP.Sub.mapEnd_mul]
    refine (PP.Sub.mapEnd_mono _ ((PP.Sub.mapEnd_mono _ (stab_ge G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.contact p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [PP.Sub.mapEnd_mul]
  refine (PP.Sub.mapEnd_mono w le).trans ?_
  rw [← h.flag, ← PP.Sub.mapEnd_mul, h.inv_mul, PP.Sub.mapEnd_one]

theorem vandermonde_inv_binomialSum_block_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * vandermondeConvolution G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine π_mul_of_im_le_ge G ?_ hab
    rw [im_mul]
    exact (PP.Sub.mapEnd_mono _ (G.im_π_le_ge le_rfl)).trans (h.vandermonde_mapEnd_inv_binomialSum_le n b)
  · rw [mul_assoc, ← mul_assoc]
    refine mul_eq_zero_of_blocks G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.inv_up a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.vandermonde_binomialSum_block_eq_zero n (hab.trans_le hd), mul_zero]

theorem block_mul (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have via : ∀ c, G.π c * vandermondeConvolution G u n * G.π b = G.π c * u * G.π (b - n) * (w * vandermondeConvolution G u n * G.π b) := fun c => by
    rw [← mul_eq_single G (b - n) fun d hd => by rw [mul_assoc, h.vandermonde_inv_binomialSum_block_eq_zero n hd, mul_zero]]
    calc G.π c * vandermondeConvolution G u n * G.π b = G.π c * (u * w) * vandermondeConvolution G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := via (b - n)
  rw [h.diag, binomialSum_block_vandermonde, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← binomialSum_block_vandermonde, via, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem exists_scale (α : K) : ∃ f : M.toPP.defEnd,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.orth a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.orth a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.fn (fun i => α ^ (-i)) * u * G.fn fun i => α ^ i, fun a b => ?_⟩
    rw [fn_mul_fn_block]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem scale_add {f : K → M.toPP.defEnd}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine ext_blocks G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, mul_eq_zero_of_blocks G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [mul_eq_sum G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.block_mul n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end Unip

structure Half (G : IntGrading M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toPP.defEnd) (u : K → M.toPP.defEnd) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.ge i).mapEnd (u 1) = P i
  stab : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, Splits (P i) (G.lt i) T) → ∀ l, Stab (U l) T

theorem exists_half (G : IntGrading M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lt i))
    (k : ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, Half G P U u := by
  obtain ⟨G', ge, lt⟩ := exists_grading G anti c
  obtain ⟨u, hu⟩ := G.exists_sum G'.π
  obtain ⟨w, hw⟩ := G'.exists_sum G.π
  have h : Unip G P u w := ⟨anti, k, fun i => (mapEnd_ge_transfer lt hu i).trans (ge i),
    transfer_mul (fun i => (lt i).symm) hw hu, transfer_mul lt hu hw, fun _ _ => transfer_up lt hu,
    fun _ _ => transfer_inv_up lt hw, transfer_diag lt hu⟩
  choose f hf using h.exists_scale
  choose U hU using fun l : ℕ => G.exists_sum fun j => G.π (j - l) * u
  refine ⟨U, f, G.ext_right fun j => ?_, fun i l => G.ext_right fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.scale_add hf, fun i => ?_, fun T hT hP l => G.stab_of_blocks' fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.orth _ _ hj, G.orth i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, ext_blocks G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stab_iff_split T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end AbcFoundations.JetTheory.LoweringGroup
