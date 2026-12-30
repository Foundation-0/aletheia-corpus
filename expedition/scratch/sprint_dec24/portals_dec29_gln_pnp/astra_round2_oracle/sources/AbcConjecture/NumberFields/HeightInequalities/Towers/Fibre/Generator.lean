module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GeneratorCoefficients

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre.Generator
open AbcNumberFields.V.Four

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcVojtaHyperbolicity.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem pow_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem le_apply {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (pow_le_of_fair hG b)

theorem grow {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (pow_le_of_fair hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_mono {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (le_apply hG _))


theorem param_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem mul_one_add_le {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end AbcNumberFields.Extra.Towers.Fibre.Generator

namespace AbcNumberFields.V.Four
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.FrameModel AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws AbcNumberFields.Extra.Towers.Fibre
  AbcNumberFields.Extra.Towers.Fibre.Generator AbcNumberFields.Extra.Towers.Fibre.GeneratorCoefficients AbcVojtaHyperbolicity
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)

theorem generatorOf (relation : GenericRelationOf) (derivative : GenericDerivative) (factor : MinimalFactor) :
    GeneratorOf := by
  intro a G G' hstep hquot hetale hfactor g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hstep.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hgrow : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hv => (hB i).symm ▸ grow hG hu hv
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_mono hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => ht_nonneg (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hetale g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hdV, hxl⟩ := derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have hWdeg : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact totalDegree_aeval_le _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hVdeg : V.totalDegree ≤ G^[2] g := (totalDegree_le_of_dvd hP0 hVW).trans hWdeg
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hWht : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [subst_eq_paramSubst, coeff_paramSubst]
    exact hquot _ F γ c _ ⟨_, 1, bounded_coeff_sumAlgEquiv (bounded_rename hPb Sum.swap) α, bounded_one _, by simp,
      by simp⟩
  have hVht := hfactor (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 hWdeg hWht hVW hV1
  set ϑ₀ : K := ∑ l, (μ l : K) * x l with hϑ₀
  have hspF : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F, aeval (fun o : Option (Fin s) => o.elim ϑ₀ (x ∘ e)) (specializeOverRing μ R) =
      aeval (linePoint μ x (x ∘ e)) R := by
    intro R
    rw [specializeOverRing, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [linePoint, hϑ₀]
  set V₁ := specializeOverRing μ V with hV₁
  have hV₁x : aeval (fun o : Option (Fin s) => o.elim ϑ₀ (x ∘ e)) V₁ = 0 := by rw [hV₁, hspF]; exact hVx
  have hV₁0 : V₁ ≠ 0 := by
    intro h0
    apply hdV
    rw [← hspF, ← pderiv_specializeOverRing, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hV₂V₁, hV₂1, hV₂x, hd0, hmin⟩ := factor s F K V₁ ϑ₀ (x ∘ e) hV₁0 hind hV₁x
  have hV₁deg : V₁.totalDegree ≤ G^[2] g := (totalDegree_specializeOverRing_le μ V).trans hVdeg
  have hV₂deg : V₂.totalDegree ≤ G^[2] g := (totalDegree_le_of_dvd hV₁0 hV₂V₁).trans hV₁deg
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (le_apply hG _)
  have hXb : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k)) (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact bounded_mono (by omega) (bounded_X _)
    · refine bounded_C ?_
      simpa using (hμ l).trans (hWdeg.trans Nat.lt_two_pow_self.le)
    · exact bounded_mono (by omega) (bounded_X _)
  have hspZ : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded m R →
      Bounded (m + m * G^[2] g) (specializeOverInt μ R) := fun hR => bounded_aeval hR _ hXb
  have hV₁ht : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hV₁eq : V₁ = paramSubst (fun α : V.support => V.coeff α) (specializeOverInt μ (generic V id)) := by
      rw [paramSubst_specializeOverInt, paramSubst_generic V id _ (fun _ => rfl)]
    rw [hV₁eq, coeff_paramSubst]
    exact hquot _ F V.support _ _ ⟨_, 1, bounded_coeff_sumAlgEquiv
      (bounded_rename (hspZ (bounded_generic V id)) Sum.swap) β, bounded_one _, by simp, by simp⟩
  have hcard' : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hd0 hmin
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 := (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F := Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨Vh, hVh, hVhb⟩ : ∃ Vh : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
      paramSubst c' Vh = V ∧ Bounded (V.totalDegree + 1 + V.support.card) Vh :=
    ⟨generic V fun α => Sum.inr (Sum.inl α), paramSubst_generic _ _ _ fun _ => rfl, bounded_generic _ _⟩
  obtain ⟨W₂, hW₂map, hW₂b⟩ : ∃ W₂ : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (paramSubst c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        BoundedPoly (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨toPoly (generic V₂ fun β => Sum.inr (Sum.inr β)), by rw [map_toPoly, paramSubst_generic V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      boundedPoly_toPoly (bounded_generic _ _)⟩
  have hℓ : paramSubst c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hW₂map, Polynomial.coeff_map]; rfl
  have hℓ0 : paramSubst c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨Bh, hClassifyingSpaceMap, hBb⟩ : ∃ Bh : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      Bh.map (paramSubst c').toRingHom = optionEquivLeft F (Fin s) (specializeOverRing μ (pderiv (Sum.inr none) V)) ∧
        BoundedPoly (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) Bh :=
    ⟨toPoly (specializeOverInt μ (pderiv (Sum.inr (Sum.inr none)) Vh)),
      by rw [map_toPoly, paramSubst_specializeOverInt, ← pderiv_paramSubst, hVh],
      boundedPoly_toPoly (hspZ (bounded_pderiv hVhb _))⟩
  have hA : ∀ l, ∃ Ah : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      Ah.map (paramSubst c').toRingHom = optionEquivLeft F (Fin s) (specializeOverRing μ (-pderiv (Sum.inl l) V)) ∧
        BoundedPoly (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) Ah := fun l =>
    ⟨toPoly (specializeOverInt μ (-pderiv (Sum.inr (Sum.inl l)) Vh)),
      by rw [map_toPoly, paramSubst_specializeOverInt, map_neg, ← pderiv_paramSubst, hVh],
      boundedPoly_toPoly (hspZ (bounded_neg (bounded_pderiv hVhb _)))⟩
  choose Ah hAmap hAb using hA
  have he := evalAt_eq c' (x ∘ e)
  have hroot : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalRoot (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (paramSubst c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [evalRoot, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K) (D : ℕ),
      (q.map (paramSubst c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), evalAt (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          evalRoot (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [hroot, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hℓv : evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hℓ0 (hind (h.trans (map_zero _).symm))
  have exists_pow_mul_mem₂ : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (D : ℕ),
      (q.map (paramSubst c').toRingHom).natDegree ≤ D →
        evalRoot (algebraMap F K ∘ c') (x ∘ e) (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * ϑ₀)
          (scale (W₂.coeff (d + 1)) D q) =
        evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalRoot (algebraMap F K ∘ c') (x ∘ e) ϑ₀ q := by
    intro q D hD
    rw [evalRoot, eval₂_scale, hsum q ϑ₀ D hD]
  have hBv : evalRoot (algebraMap F K ∘ c') (x ∘ e) ϑ₀ Bh = aeval (linePoint μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [hroot, hClassifyingSpaceMap, eval₂_optionEquivLeft, hspF]
  have hAv : ∀ l, evalRoot (algebraMap F K ∘ c') (x ∘ e) ϑ₀ (Ah l) =
      -aeval (linePoint μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [hroot, hAmap, eval₂_optionEquivLeft, hspF, map_neg]
  have hV₂v : evalRoot (algebraMap F K ∘ c') (x ∘ e) ϑ₀ W₂ = 0 := by
    rw [hroot, hW₂map, eval₂_optionEquivLeft]
    exact hV₂x
  have hWlow : (scale (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (natDegree_scale_le _ d W₂))
  have hWdeg' : (Polynomial.X ^ (d + 1) + scale (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  have hWv : evalRoot (algebraMap F K ∘ c') (x ∘ e) (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * ϑ₀)
      (Polynomial.X ^ (d + 1) + scale (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ ϑ₀ (d + 1) (by rw [hW₂map, hQ₂])
    rw [hV₂v, Finset.sum_range_succ] at h1
    rw [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, eval₂_scale]
    linear_combination (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : evalAt (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) = evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * ϑ₀ := by
    rw [map_mul, map_sum, hϑ₀]
    congr 1
    · simp [evalAt, eval₂_rename, Sum.elim_comp_map]
    · simp [evalAt]
  have hBD : (Bh.map (paramSubst c').toRingHom).natDegree ≤ 2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hBb.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((Ah l).map (paramSubst c').toRingHom).natDegree ≤ 2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAb l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hv => hij ▸ (hB _).symm ▸ grow hG hu hv
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g := fun hu hi => (hu.trans (hmono hi)).trans (hstep.2 g)
  have hsV : V.support.card ≤ G^[3] g := by
    refine (card_support_le_pow V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (pow_le_of_fair hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤ (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsV₂ : V₂.support.card ≤ G^[3] g := by
    refine (card_support_le_pow V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (pow_le_of_fair hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h24 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hVdeg.trans h23) hsV
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hV₂deg.trans h23) hsV₂
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with hn₁def
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with hn₂def
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega) (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with hDdef
  have hDsize : D + D + D * D ≤ G' g := hfin (i := 8) (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hℓD : Bounded D (W₂.coeff (d + 1)) := bounded_mono (by omega) (hW₂b.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + scale (W₂.coeff (d + 1)) d W₂,
    scale (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card)) Bh,
    fun l => scale (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card)) (Ah l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add hWlow, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hWv, isMinimal_of c' (x ∘ e) ϑ₀ _ (d + 1) _ hWdeg' hℓ0 hmin, ?_, fun l => ?_⟩
    · rw [exists_pow_mul_mem₂ Bh _ hBD, hBv]
      exact mul_ne_zero (pow_ne_zero _ hℓv) hdV
    · rw [exists_pow_mul_mem₂ Bh _ hBD, exists_pow_mul_mem₂ (Ah l) _ (hAD l), hBv, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hsV hsV₂
    have hg4 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hg4) (v := V.support.card + V₂.support.card) (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤ ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hVht α).trans ((mul_one_add_le (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge (hB 2).ge)
          (by linarith)))
    have hsum4 : ∑ α : V.support, ht (V.coeff α) ≤ ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hV₁7 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hV₁ht β).trans ((mul_one_add_le hX hsum4).trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h24
        omega
      have hv : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hsV.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hv
    have hV₂8 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hfactor (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hcard' hV₁0 hV₁deg hV₁7 hV₂V₁ hV₂1 β).trans
        ((mul_one_add_le (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h89 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hstep.2 g)) (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => ht_nonneg (c k)) (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (le_apply hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h89
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h89)
    · exact (hV₂8 β).trans h89
  · have hterm : ∀ l ∈ (Finset.univ : Finset ι), Bounded (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) := fun l _ =>
      bounded_mul (bounded_C (by simpa using (hμ l).trans (hWdeg.trans Nat.lt_two_pow_self.le))) (bounded_X _)
    refine bounded_mono ?_ (bounded_mul (bounded_rename (hW₂b.2 (d + 1)) (Sum.map id e))
      (bounded_sum Finset.univ _ hterm))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((param_le_of_fair hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h24 ha4
    have h6 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι) (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6) (by norm_num)
  · have hdd : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hV₂deg
    refine boundedPoly_mono (boundedPoly_X_pow_add (boundedPoly_scale (D := d) hW₂b (hW₂b.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact boundedPoly_mono (boundedPoly_scale (boundedPoly_mono hBb (by omega)) hℓD) hDsize
  · exact fun l => boundedPoly_mono (boundedPoly_scale (boundedPoly_mono (hAb l) (by omega)) hℓD) hDsize

end AbcNumberFields.V.Four
