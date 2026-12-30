import Mathlib
import ZilberPink.ModularCurves.LocalCount.Elimination

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.CoordinateElimination

open Finset

noncomputable section

theorem beta_im_pos {n : ℕ} (P : Piece n) (u : ℂ) (hu : u ∈ UpperHalfPlaneSet₅) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : ee u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_expTwoPiI₄, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.im_ge k (ee u) hq
  have h2 := P.y0_pos
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (ee u)).im := by
    simp [Piece.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem count_lt (E X z s : ℕ) (hz2 : 2 ≤ z) (hz8 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have hexp : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := hexp.symm

def extendExponent₂ {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem prod_pow_extendExponent {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ extendExponent₂ T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [extendExponent₂, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [extendExponent₂, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem toFinsuppExponent_apply {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem toFinsuppExponent_inj {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← toFinsuppExponent_apply m s, ← toFinsuppExponent_apply m' s, h]

theorem eval_monomial_toFinsuppExponent {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [toFinsuppExponent_apply]

end

end ZilberPinkModularCurves.H.CoordinateElimination

namespace ZilberPinkModularCurves.H

open ZilberPinkModularCurves.H.CoordinateElimination Finset

theorem H4_of (h1a : H1a) (h1b : H1b) (h2 : H2) : H4 := by
  classical
  intro n P S i k i' k' v1 v2 Sg x z δ hconst hv1S hv1 hv1i' hv1k' hv2S hv2 hSg hrel hrel'
    hsc hsc' hz2 hz8 hδ hstate J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := S0 S i k i' k' with hT
  have oth : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ Sg, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (hSg (Finset.mem_coe.2 hu))⟩
  have hmemT : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have him : ∀ (a : Fin n), ∀ u ∈ Sg, 0 < (P.β u a).im :=
    fun a u hu => beta_im_pos P u (hSg (Finset.mem_coe.2 hu)) a
  have hv1T : v1 ∈ T := hmemT v1 hv1S (by rcases hv1 with h | h <;> simp [h])
  have hv2T : v2 ∈ T := hmemT v2 hv2S (by rcases hv2 with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases hv2 with h | h
    · exact hv1i' h
    · exact hv1k' h
  have hv2T1 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, hv2T⟩
  set T2 := (T.erase v1).erase v2 with hT2
  have hcardT : T2.card + 2 = T.card := by
    rw [hT2, Finset.card_erase_of_mem hv2T1, Finset.card_erase_of_mem hv1T]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, hv1T⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem hv1T
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, hv2T1⟩
      omega
    omega
  have hcard4 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have a4 := Finset.card_singleton k'
    omega
  have q1 : QuadOn P.β Sg x (T.erase v1) v1 := by
    refine mobiusQuadraticRelation_holds n P.β Sg x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨him i u hu, him k u hu⟩)
      hrel hsc (fun hik hvk => oth i _ (fun hiS => Finset.mem_erase.2 ⟨?_, hmemT i hiS (by simp)⟩))
      (fun hik hvi => oth k _ (fun hkS => Finset.mem_erase.2 ⟨?_, hmemT k hkS (by simp)⟩))
    · rw [hvk]; exact hik
    · rw [hvi]; exact fun h => hik h.symm
  have q2 : QuadOn P.β Sg x T2 v2 := by
    refine mobiusQuadraticRelation_holds n P.β Sg x 1 i' k' v2 T2 hv2 (fun u hu => ⟨him i' u hu, him k' u hu⟩)
      hrel' hsc' (fun hik hvk => oth i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hv1i' h.symm, hmemT i' hiS (by simp)⟩⟩))
      (fun hik hvi => oth k' _ (fun hkS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hv1k' h.symm, hmemT k' hkS (by simp)⟩⟩))
    · rw [hvk]; exact hik
    · rw [hvi]; exact fun h => hik h.symm
  have r1 := quadraticEliminationRank_holds n P.β Sg x (T.erase v1) v1 (8 * E) E q1
  rw [Finset.insert_erase hv1T] at r1
  have r2 := quadraticEliminationRank_holds n P.β Sg x T2 v2 (8 * E + E) (2 * E) q2
  rw [hT2, Finset.insert_erase hv2T1] at r2
  have r3 := finrank_FSp_le_pow_mul_finrank P.β Sg x (8 * E + E + 2 * E) (2 * (2 * E)) T2
  have r4 := h2 n P.β Sg x z δ (8 * E + E + 2 * E) hδ hstate
  have r5 := h1a z δ (8 * E + E + 2 * E) (by omega) hz8 hδ
  have hrank : Module.finrank ℂ (FSp P.β Sg x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ T2.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← hT2] at r2
    calc Module.finrank ℂ (FSp P.β Sg x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (FSp P.β Sg x (8 * E + E + 2 * E) (2 * (2 * E)) T2)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ T2.card *
            Module.finrank ℂ (FSp P.β Sg x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ T2.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := r4.trans r5
          have h6 := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ T2.card) this
          omega
  have hMons : (E + 1) ^ (z - 2) ≤ (MonomialExponentsOn J' (8 * E)).card := by
    have hne : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E hne
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have h39 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, h39]
    omega
  have hlt := count_lt E (δ ^ 8) z T2.card hz2 hz8 (by omega) hK
  let W := FSp P.β Sg x (8 * E) E T
  let ι := MonomialType J' (8 * E) × (T → Fin (E + 1))
  have hcardι : Fintype.card ι = (MonomialExponentsOn J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let fam : ι → W := fun q => ⟨fun u : Sg => mono P.β x q.1.1 (extendExponent₂ T (fun s => (q.2 s : ℕ))) u,
    gen_mem P.β Sg x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [extendExponent₂, hk])
      (fun k => by
        unfold extendExponent₂
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have hfam : ∀ (q : ι) (u : Sg), ((fam q : W) : Sg → ℂ) u =
      mono P.β x q.1.1 (extendExponent₂ T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [hcardι]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (T2.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (MonomialExponentsOn J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [hcardT]
          exact Nat.mul_le_mul_right _ hMons
  have hnli : ¬ LinearIndependent ℂ fam := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, hq0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hg' : ∀ u : Sg, ∑ q : ι, g q * mono P.β x q.1.1 (extendExponent₂ T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : Sg → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hfam] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ MonomialExponentsOn J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : MonomialType J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact hq0 hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (toFinsuppExponent_inj h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ MonomialExponentsOn J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hmd
      · rw [← hmd, toFinsuppExponent_apply]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (MonomialExponentsOn J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, eval_monomial_toFinsuppExponent]
    simp only [mono, prod_pow_extendExponent]
    ring

end ZilberPinkModularCurves.H
