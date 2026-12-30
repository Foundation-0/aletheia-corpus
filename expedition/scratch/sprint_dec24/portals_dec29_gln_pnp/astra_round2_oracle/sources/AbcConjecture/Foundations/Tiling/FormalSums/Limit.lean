module

public import AbcConjecture.Foundations.Tiling.FormalSums.Iteration
public import AbcConjecture.Foundations.Tiling.FormalSums.Pencil

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.FormalSums

def bound (h s L p : ℝ) (n : ℕ) (R G bs bh : ℝ) : ℝ :=
  (Sm.price R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (bh ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem stage_pencil (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → End A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).rad ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → End A} (ha' : ∀ j, (withPlain ρ a j).Img (a' j))
    (hY : (pencil h (rowsOf ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (pencil h (rowsOf ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((pencil s (rowsOf ρ A c') a v).ex F s)
        ((pencil h (rowsOf ρ A c) a v).ex F h) := by
  have hG0 : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (joined a v).ex F h h h ≤ (simple a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((pencil_img (fun _ => End.Img.refl _) ha' _).ex_le F hh).trans hY
    rw [ex_pencil_eq _ _ _ F hc hh, ex_pencil_eq _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((joined_img h a v h).ex_le F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := Sm.stage (Y := joined a v) (J := Sum.inl) (full_res_joined a v) hg hh hs hR
    (fun l => ((a l.1).norm_le_rad l.2).trans (ha l.1)) hG n
  rw [joined_sub, hK] at key
  have e1 := ex_pencil_eq s a v F hc' hG0
  have e2 := ex_pencil_eq h a v F hc hG0
  rw [WeightedPlacedTensor.ex_rpow F (hh.trans_le hs) hG0, ← hΛ] at e1
  rw [WeightedPlacedTensor.ex_rpow F hh hG0, ← hΛ] at e2
  have e3 := Sm.ex_le_of_subsingleton F (simple a v) h s s hG0
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have f3 : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← f3, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have e4 := mul_le_mul_of_nonneg_left e3
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination e4 + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (simple a v).ex F h h G) * f2

theorem tendsto_bound {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs bh : S → ℝ} {Ns Nh : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 Ns))
    (hbh : Tendsto bh 𝒰 (𝓝 Nh)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (bh σ)) 𝒰 (𝓝 (bound h s L p n 0 s Ns Nh)) := by
  have hexp : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have hprice : Tendsto (fun σ => Sm.price (R σ) (G σ)) 𝒰 (𝓝 (Sm.price 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := hbh.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((hprice.pow 2).pow _).mul
    (((hexp _).mul (h1.add ((hexp _).mul (hexp _)))).add ((h2.mul (hexp _)).const_mul 2))

theorem le_of_bound {h s ϱ p Ns Nh : ℝ} (hh : 0 < h) (hs : 0 < s) (hϱ : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s Ns Nh) : ϱ ≤ Ns + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log hϱ]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have e3 : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos hϱ]; congr 1; field_simp
  have e4 : Sm.price 0 s = 1 := by simp [Sm.price]
  simp only [bound, e1, e2, e3, e4, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (Nh ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem le_of_forall_gt {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end AbcFoundations.Tiling.FormalSums
