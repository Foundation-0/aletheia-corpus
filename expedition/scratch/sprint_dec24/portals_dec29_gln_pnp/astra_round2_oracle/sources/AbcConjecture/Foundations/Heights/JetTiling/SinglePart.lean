module

public import AbcConjecture.Foundations.Heights.JetTiling.FormBases
public import AbcConjecture.Foundations.Heights.JetTiling.Parts
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.JetTiling
open HCone JetTheory Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem injective_primeFieldPoint : Injective (ptK (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def nodes (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨ptK, injective_primeFieldPoint⟩

def onK {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun ptK v)

omit [NeZero p] in
@[simp] theorem extend_primeFieldPoint {X : Type*} (z : ZMod p → X) (s : ZMod p) : onK z (ptK s) = z s :=
  congrArg z (leftInverse_invFun injective_primeFieldPoint s)

omit [NeZero p] in
theorem sum_nodes {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ nodes T, f v (onK z v) = ∑ t ∈ T, f (ptK t) (z t) := by
  rw [nodes, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (extend_primeFieldPoint z t)

variable {W : JetTheory.ResData p}

def cur (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := hInf p (nodes T) (onK z) (ptK s)

omit [NeZero p] in
theorem norm_curve_le_sum_norm (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    HCone.nrm (cur T z s) ≤ ∑ t ∈ T, HCone.nrm (z t) :=
  (nrm_hInf_le p _ _ _).trans_eq (sum_nodes T z fun _ => HCone.nrm)

omit [NeZero p] in
theorem sum_inner_le_inner_curve (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, HCone.ip (z t) u ≤ HCone.ip (cur T z s) u :=
  (sum_nodes T z fun _ x => HCone.ip x u).ge.trans (hInf_pos p _ _ _ u)

omit [NeZero p] in
theorem hS_eq_curve {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    hS p (fun v => ptK (N v)) (fun v => z (N v)) (ptK s) = cur (Finset.univ.map ⟨N, hN⟩) z s := by
  have same : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => ptK (N v)) = nodes (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [nodes]
  rw [hS, same _, cur]
  refine hInf_congr p _ _ _ _ fun v hv => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((injective_primeFieldPoint.comp hN).extend_apply _ _ t).trans (extend_primeFieldPoint z _).symm

omit [NeZero p] in
theorem inner_curve_test_inequality {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).mean = 0 ∧ (r v).mean = 0 ∧ (q v).mean = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (HCone.nrm (cur T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • cur T' q v) * HCone.nrm (cur T' q s) +
        ∑ t ∈ T', HCone.ip (q t) (r v)) -
      HCone.nrm (cur T' q s) * (∑ t ∈ T', HCone.nrm (q t) - HCone.nrm (cur T' q s)) ≤
    HCone.ip (cur T (fun v => a v ⊞₂ r v) s) (cur T' q s) := by
  have := curve_test p W.mass (nodes T) (nodes T') ((Finset.disjoint_map _).2 hd) (by rwa [nodes, Finset.card_map])
    (onK a) (onK r) (onK q) (fun v => h0 _) ξ (by rwa [nodes, Finset.card_map]) (ptK s)
  simp only [nodes, Finset.sum_map, Embedding.coeFn_mk, extend_primeFieldPoint] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : JetTheory.Jets W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω δ => E δ ω) (hne : α ≠ γ)
include hE

theorem inner_comb_eq_form (w w' : σ × Λ × Fin n → ℝ≥0) : HCone.ip (𝒥.comb E w) (𝒥.comb E w') = form η w w' :=
  𝒥.gram E w w' hE

theorem nrm_comb_sq (w : σ × Λ × Fin n → ℝ≥0) : HCone.nrm (𝒥.comb E w) ^ 2 = form η w w := by
  rw [← coneInner_self, inner_comb_eq_form 𝒥 hE]

theorem nrm_comb_le (h0 : 0 ≤ wd η) (h1 : wd η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    HCone.nrm (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (nrm_comb_sq 𝒥 hE w ▸ form_le h0 h1 w) (by positivity)

include hne

theorem Phi_eq (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.Phi l j (E α) (E γ) s = 𝒥.comb (line E α γ s) (phi α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (line E α γ s) ⟨_, inj⟩ (phi α γ l j) (unif_line hE hne s) fun q hq =>
    phi_other (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![lineForm E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [line]
    · simp [line, update_of_ne hne.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [phi_left hne, dig, ite_and]
    · simp [phi_right hne, dig, ite_and]

theorem norm_curve_single_part (hK : 𝒥.CurveNorms) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (line E α γ t) (phi α γ l j)
    HCone.nrm (cur T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * wd η -
      2 * T.card * lo η l * (hi η l - lo η l) + (hi η l ^ 2 - lo η l ^ 2) ∧
    dist (cur T q s) ((T.card : ℝ≥0) • q s) ^ 2 = hi η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (unif_two hE hne) (by rwa [Finset.card_map])
  have same : hInf p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (rat p))
      (fun v => (lo η l).toNNReal • 𝒥.Phi l j (E α) (E γ) (invFun (rat p) v)) (rat p s) = cur T q s := by
    rw [Finset.map_map]
    refine hInf_congr p _ _ _ _ fun v hv => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hv
    refine Eq.trans ?_ (extend_primeFieldPoint q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (rat p).injective]
    exact congrArg _ (Phi_eq 𝒥 hE hne l j t)
  simp only [same, Finset.card_map, Phi_eq 𝒥 hE hne, mul_smul] at this
  exact this

theorem inner_comb_phi_rest_eq_form (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ gap α γ R l m)
    (hR0 : gap α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    HCone.ip (𝒥.comb (line E α γ t) (phi α γ l j)) (𝒥.comb (line E α γ v) R) = form η (phi α γ l j) R := by
  rw [comb_cross hE hne 𝒥 h fun l m => gap_nonneg_iff.1 (hR l m),
    comb_cross_swap hE hne 𝒥 h fun l' m => gap_nonneg_iff.1 (by rw [gap_phi hne]; positivity),
    inner_comb_eq_form 𝒥 (unif_cross hE hne h), phi_swap, form_phi_swap, hR0, zero_mul, sub_zero]

omit hE hne in
private theorem part_arith {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (hGq : G ≤ k' * q)
    (hG2 : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left hGq hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem part_test (hK : 𝒥.CurveNorms) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ hi η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ gap α γ R l m)
    (hR0 : gap α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • phi α γ l j
    let h := cur T (fun v => 𝒥.comb (line E α γ v) (c • P + R)) s
    T.card * form η (c • P) (c • P + R) - c * (lo η l * (hi η l - lo η l)) -
      (T.card * (2 * (lo η l * (hi η l - lo η l)) + √(hi η l ^ 2 - lo η l ^ 2) * √(form η P P)) +
        HCone.nrm h * √(hi η l ^ 2 - lo η l ^ 2)) / T'.card ≤ HCone.ip h (𝒥.comb (line E α γ s) (c • P)) := by
  intro P h
  have hL := unif_line hE hne
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (line E α γ t) P with hq
  have KN := fun t => norm_curve_single_part 𝒥 hE hne hK l j h3 t
  simp only [← 𝒥.comb_smul _ _ _ (hL _)] at KN
  simp only [𝒥.comb_smul _ (T'.card : ℝ≥0) _ (hL _)] at KN
  have near : ∀ t, dist (cur T' q t) ((T'.card : ℝ≥0) • q t) = √(hi η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (KN t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, HCone.nrm (q t) = √(form η P P) := fun t => by
    rw [← nrm_comb_sq 𝒥 (hL t), Real.sqrt_sq (nrm_nonneg _)]
  have hPP : √(form η P P) ^ 2 = form η P P := by rw [← size s, nrm_comb_sq 𝒥 (hL s)]
  have val : form η P P = lo η l ^ 2 * (2 * j + 1) * wd η := by
    rw [form_smul_left, form_comm, form_smul_left, form_phi_phi hne, hlo]
    ring
  have test := inner_curve_test_inequality hd h3 (fun v => c • q v) (fun v => 𝒥.comb (line E α γ v) R) q
    (fun v => ⟨𝒥.comb_smul _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have labels : (fun v => c • q v ⊞₂ 𝒥.comb (line E α γ v) R) = fun v => 𝒥.comb (line E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.comb_add _ _ _ (hL v), 𝒥.comb_smul _ _ _ (hL v)]
  have contact : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • cur T' q v) =
      c / T'.card * √(hi η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, HCone.dist_smul, dist_comm, near]
    rfl
  have rest : ∀ v ∈ T, ∑ t ∈ T', HCone.ip (q t) (𝒥.comb (line E α γ v) R) = T'.card * form η P R := by
    intro v hv
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, form_smul_left, ← inner_comb_phi_rest_eq_form 𝒥 hE hne l j hR hR0 (hd.forall_ne_finset hv ht), ← coneInner_smul_left,
      ← 𝒥.comb_smul _ _ _ (hL t)]
  have back : HCone.ip h (cur T' q s) ≤
      T'.card * HCone.ip h (q s) + HCone.nrm h * √(hi η l ^ 2 - lo η l ^ 2) := by
    have := product_sub_product_le h (cur T' q s) ((T'.card : ℝ≥0) • q s)
    rw [near, coneInner_smul_right, NNReal.coe_natCast] at this
    linarith
  rw [labels, Finset.sum_congr rfl fun v hv => by rw [contact v, rest v hv]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : HCone.nrm (cur T' q s) ≤ T'.card * √(form η P P) := by simpa [size] using norm_curve_le_sum_norm T' q s
  have := part_arith (A := lo η l * (hi η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (nrm_nonneg _) (nrm_nonneg h) bound
    (by rw [(KN s).1, hPP, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.comb_smul _ _ _ (hL s), coneInner_smul_right, form_smul_left, form_comm, form_add_left, form_smul_left,
    form_comm R]
  rwa [hPP] at this

theorem part_bound (hK : 𝒥.CurveNorms) (hη : 0 < η) (hη' : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ hi η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ gap α γ R l m)
    (hR0 : gap α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • phi α γ l j
    let h := cur T (fun v => 𝒥.comb (line E α γ v) (c • P + R)) s
    T.card * form η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * wd η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L) / p ≤ HCone.ip h (𝒥.comb (line E α γ s) (c • P)) := by
  intro P h
  have h0 := lo_pos hη' hl.1
  have h1 := lo_le_hi hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := nrm_nonneg h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.comb_smul _ _ _ (unif_line hE hne s), coneInner_smul_right, form_smul_left]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have half : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (part_test 𝒥 hE hne hK l j h0 h1 hc0 hc hR hR0 disjoint_compl_right (by omega) s)
  have deg : lo η l * (hi η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * wd η) :=
    (mul_le_mul_of_nonneg_left (hi_sub_lo_le hη hη' hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (hi η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(hi η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(form η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (form_le (wd_nonneg hη hη') (wd_le_one hη hη') P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sum_phi_le l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (hi η l - lo η l)) + √(hi η l ^ 2 - lo η l ^ 2) * √(form η P P)) +
      HCone.nrm h * √(hi η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + HCone.nrm h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left half num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end AbcFoundations.Heights.JetTiling
