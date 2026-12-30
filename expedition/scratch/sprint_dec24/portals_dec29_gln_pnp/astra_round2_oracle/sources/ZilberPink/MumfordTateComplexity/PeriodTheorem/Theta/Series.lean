import ZilberPink.MumfordTateComplexity.DescentStatements
import ZilberPink.Siegel.GaloisAction.ThetaSeries

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex SiegelZilberPink.ThetaGaloisAction
variable {g : ℕ}

theorem thR_eq_thC_cr (τ : Pt g) (y : SymplecticIndex g → ℝ) : thR τ y = thC τ (cr y) := by
  unfold thR thC term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, cz_apply_eq_intCast, cr, sub_eq_add_neg, neg_div]

theorem omegaForm_neg_J_eq_neg_om_cr (x y : SymplecticIndex g → ℝ) : (MumfordTateComplexity.om (-J (Fin g) ℤ) x y : ℂ) = -om (J (Fin g) ℤ) (cr x) (cr y) := by
  simp [MumfordTateComplexity.om, om, dotProduct, mulVec, mc_apply, cr, -Fintype.sum_sum_type]

theorem vectorMap_add₂ (x y : SymplecticIndex g → ℝ) : cr (x + y) = cr x + cr y := funext fun _ => ofReal_add _ _

theorem tr_eq (τ : Pt g) (q p : SymplecticIndex g → ℝ) : MumfordTateComplexity.Tr (-J (Fin g) ℤ) q (thR τ) p =
    ex (-om (J (Fin g) ℤ) (cr q) (cr p) / 2) * thC τ (cr p + cr q) := by
  rw [MumfordTateComplexity.Tr, thR_eq_thC_cr, vectorMap_add₂, ← omegaForm_neg_J_eq_neg_om_cr, MumfordTateComplexity.ee, ex, ofReal_div, ofReal_ofNat]

theorem d1 (l1 : L1) : D1 := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (thR_eq_thC_cr τ)]
    exact (entire_complexTheta h).1.comp (by unfold cr; fun_prop)
  have sq : ∀ v, rc (cx τ) *ᵥ rc (cx τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (MumfordTateComplexity.nsq (-J (Fin g) ℤ) (-cx τ) w : ℂ) = om (J (Fin g) ℤ) (rc (cx τ) *ᵥ cr w) (cr w) := by
    rw [MumfordTateComplexity.nsq, omegaForm_neg_J_eq_neg_om_cr, ← rc_mulVec_cr, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), bilinearForm_smul_left]
    simp
  have e2 : ∀ t : ℂ, cr (MumfordTateComplexity.cs (-cx τ) t w) = t • ((1 / 2 : ℂ) • cr w + (I / 2) • rc (cx τ) *ᵥ cr w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • cr w + (-I / 2) • rc (cx τ) *ᵥ cr w) := fun t => by
    rw [rc_mulVec_cr, MumfordTateComplexity.cs, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [cr] <;> ring
  have e3 : ∀ s : ℂ, ThetaGaloisAction.Fix (J (Fin g) ℤ) (thC τ) (s • ((1 / 2 : ℂ) • cr w + (-I / 2) • rc (cx τ) *ᵥ cr w)) := by
    intro s
    obtain ⟨v, hv⟩ := (eig_iff l1 h (s • ((1 / 2 : ℂ) • cr w + (-I / 2) • rc (cx τ) *ᵥ cr w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact hv ▸ complexTheta_fixed_by_translation h.1 v
  generalize rc (cx τ) *ᵥ cr w = v at e1 e2 e3
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-om (J (Fin g) ℤ) (cr q) ((1 / 2 : ℂ) • cr w + (I / 2) • v) / 2))
    by fun_prop).mul ((entire_complexTheta h).2 (cr q) ((1 / 2 : ℂ) • cr w + (I / 2) • v)) using 2
  rename_i t
  rw [tr_eq, e2, add_comm _ (cr q), ← add_assoc, e3, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [om_add_left₂, om_add_right₂, bilinearForm_smul_left, om_smul_right₂, e1, ← mul_conj']
  have a := form_J.comm v v
  have b := form_J.comm (cr w) (cr w)
  have c := form_J.comm v (cr w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    om (J (Fin g) ℤ) v (cr w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (form_J.comm (cr q) (cr w) - I * form_J.comm (cr q) v)

theorem ex_half (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← ex_add, add_halves, ex_int])

theorem d1b (l1 : L1) (base : ThetaBaseExists) (d1 : D1) : D1b := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : SymplecticIndex g → ℚ, thR τ (fun i => (y i : ℝ)) = th τ y := fun y => by simp [thR, th]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, MumfordTateComplexity.om (-J (Fin g) ℤ) ((-cx τ) *ᵥ x) y = x ⬝ᵥ qf τ *ᵥ y := fun x y => by
    rw [qf, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, MumfordTateComplexity.om,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = mr (-J (Fin g) ℤ) from rfl, map_neg, mr_J_eq_J, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (qf τ)ᵀ = qf τ from p.1, dotProduct_comm]
  · have : MumfordTateComplexity.Tr (-J (Fin g) ℤ) (MumfordTateComplexity.zv a) (thR τ) = chi a • thR τ := funext fun p => by
      rw [tr_eq, show cr (MumfordTateComplexity.zv a) = cz a from funext fun i => ofReal_intCast _, complexTheta_add_intVector, ← mul_assoc,
        mul_left_comm, ← ex_add, neg_div, neg_add_cancel, ex_zero, mul_one, Pi.smul_apply, thR_eq_thC_cr, smul_eq_mul]
    rw [this, chi, cz_dotProduct_cz]
    exact (ex_half _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [thR_eq_thC_cr, thR_eq_thC_cr, thC, thC, ← (Equiv.neg _).tsum_eq, show cr (-x) = -cr x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, T0⟩ := B.chi τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 T0 c hc ((val _).symm.trans (congrFun h0 _))

def tm (τ : Pt g) (y : SymplecticIndex g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem ex_mul_term_add_eq_ex_mul_tm (τ : Pt g) (y : SymplecticIndex g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-om (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ cz k - b ⬝ᵥ a / 2) * tm τ y (cz k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, tm, ← ex_add, e1, e2, om_J_eq_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem tm_hadamard_product (τ : Pt g) (x y z w : SymplecticIndex g → ℂ) (a b c d : Fin g → ℂ) :
    tm τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      tm τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (tm τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      tm τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    tm τ x a * tm τ y b * (tm τ z c * tm τ w d) := by
  simp only [tm, ← ex_add]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_four {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def bz (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • cz (bz c)

theorem sum_odd (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ cz m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, ex_congr (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), ex_zero,
      ex_congr (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, cz_apply_eq_intCast, bz]

theorem d2 : D2 := by
  intro g τ h
  refine ⟨fun c => ex ((bz (c ∘ .inl) ⬝ᵥ bz (c ∘ .inr) : ℤ) / 2), fun c => ex_half _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - bz p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, bz, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, bz, ← forall_and] using h
  have S := term_summable h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((sum_four (S (cr x)) (S (cr y)) (S (cr z)) (S (cr w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [thR_eq_thC_cr]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : SymplecticIndex g → ℝ, cr ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • cr v := fun v => funext fun i => by simp [cr]
  have c2 : ∀ u v : SymplecticIndex g → ℝ, cr (u - v) = cr u - cr v := fun u v => funext fun _ => ofReal_sub _ _
  have c3 : ∀ β p, MumfordTateComplexity.Tr (-J (Fin g) ℤ) (MumfordTateComplexity.half ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (thR τ) p =
      ∑' k, ex (hb β ⬝ᵥ cz k - hb β ⬝ᵥ hb α / 2) * tm τ (cr p) (cz k - hb α) := fun β p => by
    rw [tr_eq, show cr (MumfordTateComplexity.half ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [cr, MumfordTateComplexity.half, bz, cz_apply_eq_intCast, div_eq_inv_mul], thC, ← tsum_mul_left]
    simp only [ex_mul_term_add_eq_ex_mul_tm]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ cz k - hb β ⬝ᵥ hb α / 2) * tm τ y (cz k - hb α)‖ := fun β y => by
    simp only [← ex_mul_term_add_eq_ex_mul_tm]
    simpa only [norm_mul] using (S _).mul_left _
  have c4 : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((bz β ⬝ᵥ bz α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ cz a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ cz b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ cz c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ cz d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ cz (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← cz_dotProduct_cz]
    simp only [← ex_add, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [c3, c1, c2, vectorMap_add₂]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (sum_four (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => c4 β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, sum_odd _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => c4 β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_congr (b := 0) (bz β ⬝ᵥ a) (by
      simp only [ψ, ← cz_dotProduct_cz, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero]
    refine congrArg₂ _ (by simp) ((tm_hadamard_product τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end SiegelZilberPink.MumfordTateComplexityBound
