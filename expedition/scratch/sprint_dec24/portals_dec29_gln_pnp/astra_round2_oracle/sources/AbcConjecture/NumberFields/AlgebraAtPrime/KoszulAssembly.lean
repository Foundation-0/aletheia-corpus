import AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

namespace KoszulMonomialSplitting

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem deg_congr {ω ω' : ι → ℝ} {a : Mon dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    deg p ω a = deg p ω' a := by
  simp only [deg, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hv => by rw [h v hv]

omit [Fact p.Prime] in
theorem deg_zero_weight (a : Mon dep) : deg p (0 : ι → ℝ) a = 0 := by
  simp [deg, Finsupp.weight_apply, Finsupp.sum]

theorem mon_dLe {K : Type} [Field K] (ω : ι → ℝ) (a : Mon dep) {γ : ℝ} (h : deg p ω a ≤ γ) :
    (monomial a (1 : K) : O K dep) ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem dLe_mono' {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep}
    (hQ : Q ∈ weightedDegreeLE p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h
end deg

def toRel {r m : ℕ} (w : Var (depOne r m)) : Var (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = FieldLetter.b0 then 1 else 0, w.1.2), w.2⟩

theorem deg_toRel (p : ℕ) {r m : ℕ} (A : Mon (depOne r m)) :
    deg p (1 : Fin 7 → ℝ) (Finsupp.mapDomain toRel A) = deg p (1 : FieldLetter r → ℝ) A := by
  simp only [deg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 m2; exact add_smul _ _ _

def E1 (p r m : ℕ) : Mon (depOne r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (coordZero (FieldLetter.u v j)) ((ex r j - 1) * p ^ m)

theorem v0_u_inj {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (coordZero (m := m) (FieldLetter.u v' j') : Var (depOne r m)) = coordZero (FieldLetter.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : Var (depOne r m) => w.1.1) h
    simpa [coordZero] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem E1_apply_u (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    E1 p r m (coordZero (FieldLetter.u v j)) = (ex r j - 1) * p ^ m := by
  simp [E1, Finsupp.finsetSum_apply, Finsupp.single_apply, v0_u_inj, ite_and]

theorem E1_apply_other (p : ℕ) {r m : ℕ} (w : Var (depOne r m)) (hw : ∀ v j, coordZero (FieldLetter.u v j) ≠ w) :
    E1 p r m w = 0 := by
  simp [E1, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem bar_gain (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    bar p (depOne r m) K (map (Int.castRingHom K) (gain r)) = monomial (E1 p r m) 1 := by
  simp only [E1, monomial_sum_one, ← X_pow_eq_monomial, gain, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [bar, aeval_X, uni, WittVector.coeff_mk, depOne, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end KoszulMonomialSplitting

open KoszulMonomialSplitting in
theorem koszulMemOfShearSupport_holds : KoszulMemOfShearSupport := by
  intro hR hSh p _ r s l m k Q hr hl hk hQ1 hQab hZ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hSh p r m hr
  set D1 : ℝ := ((2 * TT m * (l + s) : ℕ) : ℝ) with hD1
  set G0 : ℕ := TT m * (l - (2 * s + 1)) with hG0def
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h3' : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4' : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hG0 : (G0 : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show G0 ≤ 2 * TT m * (l + s) by
      calc G0 ≤ TT m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * TT m * (l + s) := by ring)
  have hkK : ((koszulDeg r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [koszulDeg]; push_cast; ring
  have hkk : ((koszulDeg r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * TT m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have hk1 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold koszulDeg
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold TT; positivity)) (by omega))
  have P1 : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have hrD : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have hone : ∀ l' : FieldLetter r, (0 : ℝ) ≤ (1 : FieldLetter r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : Mon (depOne r m), (∀ w ∈ b.support, w.1.1 ∉ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) →
      shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (shearInv p (AbcFoundations.JetTheory.Kb p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (FieldLetter.a0 : FieldLetter r) ≠ FieldLetter.b0 := by simp [FieldLetter.a0, FieldLetter.b0]
  have key : ∀ a ∈ (shearMap p (AbcFoundations.JetTheory.Kb p) r m Q).support,
      shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial a 1) ∈
        (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ G0} ⊔
          relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) * weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m) := by
    intro a ha
    obtain ⟨hs1, hs2⟩ := h5 _ _ Q hD0 hQ1 hQab
    have da1 := mem_dLe.1 hs1 a ha
    have dab := mem_dLe.1 hs2 a ha
    rw [hx] at da1
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) := ⟨_, rfl⟩
    have hApR : A + R = a := by rw [hA, hRdef]; exact Finsupp.filter_pos_add_filter_neg a _
    have hAsupp : ∀ w ∈ A.support, w.1.1 ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hRsupp : ∀ w ∈ R.support, w.1.1 ∉ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) := by
      intro w hw; rw [hRdef, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have dA1 : deg p 1 A = deg p (towerIndicator {FieldLetter.a0, FieldLetter.b0}) a := by
      rw [← hApR, deg_add, deg_congr (ω' := 0) (a := R) (fun w hw => by simp [towerIndicator, hRsupp w hw]),
        deg_zero_weight, add_zero]
      exact deg_congr fun w hw => by simp [towerIndicator, hAsupp w hw]
    have dsum : deg p 1 a = deg p 1 A + deg p 1 R := by rw [← hApR, deg_add]
    have hAnn : 0 ≤ deg p 1 A := deg_nonneg hone A
    have hRnn : 0 ≤ deg p 1 R := deg_nonneg hone R
    have hdA : deg p 1 A ≤ D1 := dA1 ▸ dab
    have hsplit : shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial a 1) =
        shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : AbcFoundations.JetTheory.Kb p) : O (AbcFoundations.JetTheory.Kb p) (depOne r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, hApR]
      rw [this, map_mul, hfix R hRsupp]
    have hdegA : shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) ∈
        weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (6 * r ^ 4 * deg p 1 A) :=
      h4 _ _ hAnn (mon_dLe _ _ le_rfl)
    have hevA : ev (AbcFoundations.JetTheory.Kb p) (fun _ : Fin 7 => m + 1) (relPointOne p (AbcFoundations.JetTheory.Kb p) r m)
        (monomial (Finsupp.mapDomain toRel A) 1) = shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (shearInv p (AbcFoundations.JetTheory.Kb p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := hAsupp _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((relPointOne p _ r m (toRel w).1.1).coeff w.1.2) ^ A w = shearInv p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have hw2 : w = (⟨(FieldLetter.a0, w.1.2), w.2⟩ : Var (depOne r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← hw2] at e
          rw [e]
          simp only [toRel, hy, if_neg hab]
        · have hw2 : w = (⟨(FieldLetter.b0, w.1.2), w.2⟩ : Var (depOne r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← hw2] at e
          rw [e]
          simp only [toRel, hy, if_true]
      · intro b; simp
      · intro b m1 m2; exact pow_add _ _ _

    rcases hZ a ha with hz | hz
    ·
      have hmem : shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) ∈ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k := by
        rw [← hevA]
        unfold relIdealOne null₀
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain toRel A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact mem_dGe.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), deg_toRel, dA1]; exact hz
        · refine mon_dLe _ _ ?_
          rw [deg_toRel]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (mon_dLe _ _ ?_)
      linarith
    ·
      obtain ⟨g, hgdef⟩ : ∃ g, g = bar p (depOne r m) (AbcFoundations.JetTheory.Kb p) (map (Int.castRingHom _) (gain r)) :=
        ⟨_, rfl⟩
      have hle : G0 • E1 p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, coordZero (FieldLetter.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [E1_apply_u, hRdef, Finsupp.filter_apply, if_pos (by simp [coordZero])]
          by_cases he : 2 ≤ ex r j
          · calc G0 * ((ex r j - 1) * p ^ m) = (ex r j - 1) * G0 * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [E1_apply_other p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - G0 • E1 p r m := ⟨_, rfl⟩
      have hRsplit : G0 • E1 p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have hmonR : (monomial R (1 : AbcFoundations.JetTheory.Kb p) : O (AbcFoundations.JetTheory.Kb p) (depOne r m)) =
          g ^ G0 * monomial R' 1 := by
        rw [hgdef, bar_gain, monomial_pow, one_pow, monomial_mul, one_mul, hRsplit]
      have dR : deg p 1 R = G0 * deg p 1 (E1 p r m) + deg p 1 R' := by
        rw [← hRsplit, deg_add]
        simp only [deg, map_nsmul, nsmul_eq_mul]
      have hEnn : 0 ≤ deg p 1 (E1 p r m) := deg_nonneg hone _
      have hR'nn : 0 ≤ deg p 1 R' := deg_nonneg hone _
      have hpsi : barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 1 := by
        have := bar_mem_dEq (p := p) (dep := depOne r m) (K := AbcFoundations.JetTheory.Kb p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (AbcFoundations.JetTheory.Kb p) (FieldLetter.psi : FieldLetter r))
        exact mem_dLe.2 fun b hb => by rw [mem_dEq.1 this b hb]; simp
      have hg : g ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (deg p 1 (E1 p r m)) := by
        rw [hgdef, bar_gain]; exact mon_dLe _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range G0, barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi ^ i * g ^ (G0 - 1 - i) :=
        ⟨_, rfl⟩
      have hgeom : S * (barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi - g) = barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi ^ G0 - g ^ G0 := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have hSdeg : S ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (G0 + G0 * deg p 1 (E1 p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i binFormAt => ?_
        have hi' : i < G0 := Finset.mem_range.1 binFormAt
        refine dLe_mono' ?_ (dLe_mul (dLe_pow hpsi i) (dLe_pow hg (G0 - 1 - i)))
        have e1 : (i : ℝ) ≤ G0 := by exact_mod_cast hi'.le
        have e2 : ((G0 - 1 - i : ℕ) : ℝ) ≤ G0 := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have e3 := mul_le_mul_of_nonneg_right e2 hEnn
        linarith
      have hrel : barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi - g ∈ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k := by
        have := hR p r m k 6 hk1
        have e6 : rel r 6 = X FieldLetter.psi - gain r := rfl
        rw [e6] at this
        simp only [map_sub, map_X] at this
        rw [hgdef]
        exact this
      have hc : shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) * monomial R' 1 ∈
          weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (6 * r ^ 4 * deg p 1 A + deg p 1 R') :=
        dLe_mul hdegA (mon_dLe _ _ le_rfl)
      have heq : shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial a 1) =
          barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi ^ G0 * (shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) * monomial R' 1) -
          (barVar p (AbcFoundations.JetTheory.Kb p) r m FieldLetter.psi - g) *
            (S * (shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, hmonR]
        linear_combination (shearInv p (AbcFoundations.JetTheory.Kb p) r m (monomial A 1) * monomial R' 1) * hgeom
      have Q1 : 6 * (r : ℝ) ^ 4 * deg p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left hdA (by positivity)
      have Q2 : (6 * (r : ℝ) ^ 4 - 1) * deg p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left hdA (by linarith)
      have Q3 : 0 ≤ (G0 : ℝ) * deg p 1 (E1 p r m) := mul_nonneg (Nat.cast_nonneg _) hEnn
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (dLe_mono' ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (dLe_mono' ?_ (dLe_mul hSdeg hc)))
      · rw [hkK]; nlinarith
      · rw [hkK]; nlinarith
  rw [← h1 Q, (shearMap p (AbcFoundations.JetTheory.Kb p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hmon : (monomial a ((shearMap p (AbcFoundations.JetTheory.Kb p) r m Q).coeff a) : O (AbcFoundations.JetTheory.Kb p) (depOne r m)) =
      (shearMap p (AbcFoundations.JetTheory.Kb p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end AbcNumberFields.A
