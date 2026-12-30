import Mathlib
import ZilberPink.ModularEffective.Defs
import ZilberPink.ModularCurvesEffective.TowerArithmetic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

namespace TopP

open ModularCurvesEffective ZilberPinkModularCurves ZilberPinkModular MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem nst {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ ZilberPinkModularCurves.ComplexZeroSet q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem vc_ne {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ ZilberPinkModularCurves.ComplexZeroSet q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (nst hq 1 fun y hy => absurd hy (h y)))

def ChosenModularPolynomial (phi : EffectiveModularPolynomials) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem modularPolynomial_spec (phi : EffectiveModularPolynomials) {N : ℕ} (h : 1 ≤ N) : (ChosenModularPolynomial phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (ChosenModularPolynomial phi N) = 0 ↔ ModRel N x y := by
  unfold ChosenModularPolynomial; rw [dif_pos h]; exact (phi N h).choose_spec

theorem modularPolynomial_totalDegree_le (phi : EffectiveModularPolynomials) (N : ℕ) : (ChosenModularPolynomial phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (modularPolynomial_spec phi h).1
  · unfold ChosenModularPolynomial; rw [dif_neg h]; simp

def PairSubstitution {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem aeval_Fp {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (PairSubstitution i k P) = aeval ![y i, y k] P := by
  unfold PairSubstitution
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem Fp_deg {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (PairSubstitution i k P).totalDegree ≤ P.totalDegree := by
  unfold PairSubstitution
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem Fp_coeff {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (PairSubstitution i k P).coeff m ∈ (K : Set ℂ) := by
  unfold PairSubstitution
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem gen_spec {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem gen_of {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def CountingAuxBound (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def fT (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := CountingAuxBound ν A D n e ^ (32 * kap B)

theorem ex_ne (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact le_tw 3 (n + 8)
  omega

theorem monotone_VT {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (CountingAuxBound ν A D n) := fun a b hab => by
  unfold CountingAuxBound; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem le_countingAuxBound {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ CountingAuxBound ν A D n e := by
  unfold CountingAuxBound
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (ex_ne n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem sq_le (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem iter_ge {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (iter_ge hg δ j).trans (hg _)

theorem degSt_mono {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : DegSt K e q)
    (he : e ≤ e') : DegSt K e' q := by
  unfold DegSt at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, hv, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, hv, hc⟩

theorem cmLe_mono {X Y : ℝ} {x : ℂ} (h : IsCMValueDiscriminantLe X x) (hXY : X ≤ Y) : IsCMValueDiscriminantLe Y x := by
  unfold IsCMValueDiscriminantLe at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, e3, e4⟩ := h
  exact ⟨τ, a, b, c, e1, e2, e3, e4.trans hXY⟩

end

end TopP

open ModularCurvesEffective ZilberPinkModularCurves ZilberPinkModular MvPolynomial TopP

attribute [local instance] Classical.propDecidable in
theorem top_of : EffectiveTreeProperty → O1 → EffectiveModularPolynomials → PrimeComplexityBound → EffectiveOptimalityProperty := by
  intro tree o1 phi cpx A B ν n δ D K p hyp hFG hnδ h2δ hcut
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := ZilberPinkModularCurves.C.RationalAdjoinTuple t) (M := K₀)
    omega
  have hk : 1 ≤ kap B := Nat.succ_le_of_lt (by unfold kap; positivity)
  have hVle : ∀ e, e ≤ CountingAuxBound ν A D n e := le_countingAuxBound hyp.le hA hD n
  have hVm : Monotone (CountingAuxBound ν A D n) := monotone_VT hyp.mono A D n
  have hfm : Monotone (fT ν A B D n) := fun a b hab => Nat.pow_le_pow_left (hVm hab) _
  have hfl : ∀ x, x ≤ fT ν A B D n x := fun x =>
    (hVle x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => fT ν A B D n e ^ 2 ^ (n + 5)) = nxt ν A B D n := by
    funext e
    show (CountingAuxBound ν A D n e ^ (32 * kap B)) ^ 2 ^ (n + 5) = CountingAuxBound ν A D n e ^ (kap B * 2 ^ (n + 10))
    have hex : 32 * kap B * 2 ^ (n + 5) = kap B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have hnxt : ∀ x, x ≤ nxt ν A B D n x := fun x => by
    show x ≤ CountingAuxBound ν A D n x ^ (kap B * 2 ^ (n + 10))
    exact (hVle x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → DegSt (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ fT ν A B D n e ∧
        (∀ F ∈ Fs, IsNonzeroPolynomialOn (K : Set ℂ) (fT ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | IsOptimalSubvariety defect p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' hdeg
    have h2V : 2 ≤ CountingAuxBound ν A D n e := (h2δ.trans he).trans (hVle e)
    have hW : CountingAuxBound ν A D n e ≤ CountingAuxBound ν A D n e ^ (2 * kap B) := Nat.le_self_pow (by omega) _
    set V := CountingAuxBound ν A D n e with hVdef
    set W := V ^ (2 * kap B) with hWdef
    have hX : EffectiveThreshold ν A B D n e = W := rfl
    have hfe : fT ν A B D n e = V ^ (32 * kap B) := rfl
    have hW16 : W ^ 16 ≤ fT ν A B D n e := by
      rw [hfe, hWdef, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2W : 2 ≤ W := h2V.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => PairSubstitution x.1 x.2.1 (ChosenModularPolynomial phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := hnδ.trans (he.trans ((hVle e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ h2W
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h2W
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ h2W
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have e3 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have e4 : W * W = W ^ 2 := by ring
            rw [e3]; rw [e1] at a1; rw [e2] at a2; rw [e4] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ fT ν A B D n e := hW16
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have hne : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := gen_spec (K : Set ℂ) δ p q' hnq
        refine ⟨⟨hne, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨hne, ?_, Finset.subset_univ _, Fp_coeff K i k' _⟩, hnq⟩
        calc (PairSubstitution i k' (ChosenModularPolynomial phi N)).totalDegree ≤ 2 * N ^ 4 := (Fp_deg _ _ _).trans (modularPolynomial_totalDegree_le phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ h2W
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ fT ν A B D n e := hW16
    · intro q hq hlt
      have hqo : IsOptimalSubvariety defect p q := hq
      unfold IsOptimalSubvariety at hqo
      obtain ⟨hqp, hpq, hopt⟩ := hqo
      by_cases hpq' : p ≤ q'
      · have hd := hopt q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, hall, hnot⟩ :=
          o1 A B ν n e D K q' q hyp hFG (h2δ.trans he) hq' hqp hlt.le hdeg hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := vc_ne hqp
          obtain ⟨τ, τ', h1, -, -⟩ := hall y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (modularPolynomial_spec phi hN1).2
        refine ⟨PairSubstitution i k' (ChosenModularPolynomial phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← aeval_Fp]
            exact hy _ hmem
        · exact nst hqp _ fun y hy => by rw [aeval_Fp, hspec]; exact hall y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra hne
          push Not at hne
          apply hpq'
          unfold CutBy at hcut
          rw [hcut]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => hne F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := gen_of (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, hdeg⟩ := tree n δ K (fT ν A B D n) {q | IsOptimalSubvariety defect p q} hnδ h2δ hfm hfl
    (fun q hq => by have hqo : IsOptimalSubvariety defect p q := hq; unfold IsOptimalSubvariety at hqo; exact hqo.1) hsep
  rw [hg] at hcard hdeg
  set u := (nxt ν A B D n)^[n + 1] δ with hu
  have hδu : δ ≤ u := iter_ge hnxt δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (nxt ν A B D n)^[n + 2] δ = nxt ν A B D n u := Function.iterate_succ_apply' _ _ _
  have hVu : 1 ≤ CountingAuxBound ν A D n u := hu1.trans (hVle u)
  have hnu : nxt ν A B D n u = CountingAuxBound ν A D n u ^ (kap B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ nxt ν A B D n u := by
    rw [hnu]
    calc u ^ (n + 1) ^ 2 ≤ CountingAuxBound ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (hVle u) _
      _ ≤ CountingAuxBound ν A D n u ^ (kap B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hVu
          ((sq_le n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ kap B ≤ nxt ν A B D n u := by
    rw [hnu]
    have h1 : 2 * A * D * u ≤ CountingAuxBound ν A D n u := by
      unfold CountingAuxBound
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (ex_ne n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ kap B ≤ CountingAuxBound ν A D n u ^ kap B := Nat.pow_le_pow_left h1 _
      _ ≤ CountingAuxBound ν A D n u ^ (kap B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hVu
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold OptimalModularSubvarietiesBounded
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have hqo : IsOptimalSubvariety defect p q := hq
  have hqp : q.IsPrime := by unfold IsOptimalSubvariety at hqo; exact hqo.1
  have hdq := hdeg q hqo
  obtain ⟨hcm, hmod⟩ := cpx A B n u D K q hA hyp.abc hFG hu1 hqp hdq
  exact ⟨degSt_mono hdq ((hnxt u)), fun i c hc hx => cmLe_mono (hcm i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (hmod i k N h1 h2).trans hb2⟩

end ModularEffective
