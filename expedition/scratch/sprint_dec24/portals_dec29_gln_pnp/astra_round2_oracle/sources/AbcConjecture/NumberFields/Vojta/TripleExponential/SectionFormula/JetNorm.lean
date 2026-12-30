module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.JetNorm.DegreeBounds

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor
open AbcNumberFields.V.Four.JetNormOf
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

section Main

private theorem valid_mono {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : Model γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : Valid g 𝓜 I) : Valid g' 𝓜 I := by
  unfold Valid ModelBounded BoundedPoly Bounded at *
  obtain ⟨h1, h2, hb1, hb2, ⟨hb3, hb4⟩, hb5, hb6⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨hb3.trans hg, fun k => ⟨(hb4 k).1.trans hg, (hb4 k).2.trans hp⟩⟩,
    fun f => ⟨(hb5 f).1.trans hg, fun k => ⟨((hb5 f).2 k).1.trans hg, ((hb5 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hb6 β).1.trans hg, (hb6 β).2.trans hp⟩⟩

private theorem pow_four_le_of_isMonotoneDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold fair
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem sizes_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hstep : Step a G G') {g d E : ℕ}
    (hdg : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hstep.1
  have hx4 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hx4 x).trans (pow_four_le_of_isMonotoneDominating hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (pow_four_le_of_isMonotoneDominating hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hstep.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hy4 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have hGy := pow_four_le_of_isMonotoneDominating hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (hdg.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (hdg.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem jetNormOf_holds : JetNormOf := by
  intro a G G' hstep hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : Valid (2 * g) 𝓜 I := valid_mono (by omega) hV
  obtain ⟨hM, hCpl, hB⟩ := hV
  unfold ModelBounded BoundedPoly Bounded at hB
  obtain ⟨E, hE, hJ⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have hdg : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hNb, hPb⟩ := sizes_le_of_step hstep hdg hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (levelZeroVar hm1 i) : O (Kb p) fun _ : ι => m + 1) ∈ weightedDegreeLE p _ _ 1 w :=
    fun i => by
      rw [hw, ← varDegree_levelZeroVar (p := p) hm1 i]
      exact X_mem_dLe _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hCpl
  set θJ : O (Kb p) (fun _ : Φ => m + 1) :=
    X (levelZeroVar hm1 a₁) - X (levelZeroVar hm1 a₂) with hθJ
  have hθd : θJ ∈ weightedDegreeLE p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * θJ ^ (i : ℕ) ∈ weightedDegreeLE p (fun _ : Φ => m + 1) (Kb p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine mem_dLe_mono ?_ (dLe_mul hP (dLe_pow hθd i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans hdg)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hMd hMe using fun i : Fin d => hJ p c hc (P * θJ ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMe
  obtain ⟨MM, hMM⟩ : ∃ MM : Matrix (Fin d) (Fin d) (O (Kb p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = MM i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hMM] at hMd hMe
  let pull : (O (Kb p) fun _ : Fin s => m + 1) →ₐ[Kb p] O (Kb p) fun _ : Φ => m + 1 :=
    aeval fun u => X (mapVar (𝓜.fr 𝓜.root) u)
  have hpoint : ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S) (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v →
      (∀ Q, ev (Kb p) _ v (pull Q) = ev (Kb p) _ T Q) ∧ ev (Kb p) _ v θJ = Θ.coeff 0 := by
    intro S _ _ T Θ v hpt
    have hsat : Satisfies I fun g => WittVector.map (algebraMap (Kb p) S) (c g) :=
      satisfies_ringHom (WittVector.map (algebraMap (Kb p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hsat hpt.1 hpt.2.1 hpt.2.2
    have hK' := hK (WittVector p S) _ T Θ v hsat hpt.1 hpt.2.1 hpt.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (Kb p) (fun _ : Φ => m + 1) v).comp pull = ev (Kb p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [ev_X, ev_X]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hθJ, map_sub, ev_X, ev_X, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := levelZero p (m + 1) hm1 c 𝓜.dl with hδ
  have hevδ : ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v → IsUnit (ev (Kb p) _ T δ) := fun S _ _ T Θ v hpt => by
    rw [hδ, ev_levelZero]
    exact hpt.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hδ0 : δ = 0
  · refine ⟨1, mem_dLe_mono (by positivity) one_mem_dLe, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hpt
    have hu := hevδ S T Θ v hpt
    rw [hδ0, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := MM.charpoly with hχ
  have hχd : ∀ k, χ.coeff k ∈ weightedDegreeLE p _ _ 1 ((d : ℝ) * b) :=
    coeff_charpoly_mem_dLe MM (Nat.cast_nonneg _) fun i j => hMd i j
  have hδd : δ ∈ weightedDegreeLE p _ _ 1 ((g : ℝ) * w) := by
    have hδe : δ = eval₂ (Int.castRingHom _)
        (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (levelZeroVar hm1 i)) 𝓜.dl := rfl
    have h := eval₂_int_mem_dLe (p := p) 𝓜.dl
      (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (levelZeroVar hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact mem_dLe_mono hw0 (C_mem_dLe _)
        | inr i => exact hX i
    rw [hδe]
    exact mem_dLe_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : O (Kb p) fun _ : Fin s => m + 1}, Q ∈ weightedDegreeLE p _ _ 1 x →
      pull Q ∈ weightedDegreeLE p (fun _ : Φ => m + 1) (Kb p) 1 x := fun hQ =>
    aeval_mem_dLe _ (fun u => by rw [← varDegree_mapVar (𝓜.fr 𝓜.root) u]; exact X_mem_dLe _) hQ
  set Dt := pull δ ^ (E * p ^ m) with hDt
  have hDtd : Dt ∈ weightedDegreeLE p _ _ 1 ((E : ℝ) * g) := by
    refine mem_dLe_mono (le_of_eq ?_) (dLe_pow (hpd hδd) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(Dt * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (Dt * P) ^ k) with hP'
  have hP'd : P' ∈ weightedDegreeLE p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (dLe_mul hDtd (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine mem_dLe_mono ?_ (dLe_mul (hpd (hχd (k + 1))) (dLe_pow (dLe_mul hDtd hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, mem_dLe_mono (by exact_mod_cast hNb) (hχd 0), P',
    mem_dLe_mono (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hP'd, ?_, ?_⟩
  · have hdet : MM.det ≠ 0 := by
      obtain ⟨Tu, Θu, vu, hptu, hTu, hΘu⟩ := exists_universalPoint 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ0)
      have hpu := hpoint _ Tu Θu vu hptu
      have hrow : ∀ i : Fin d, ((evalAt (fun g => WittVector.map
          (algebraMap (Kb p) (AdjoinRoot (rootEquation 𝓜 hm1 c))) (c g)) Tu 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (Kb p) _ vu P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (MM i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMe i _ Tu Θu vu hptu
        rw [map_mul, map_pow, hpu.2, hΘu] at h
        simp only [hTu] at h
        rw [mul_assoc]
        exact h
      generalize hyu : ((evalAt (fun g => WittVector.map
          (algebraMap (Kb p) (AdjoinRoot (rootEquation 𝓜 hm1 c))) (c g)) Tu 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (Kb p) _ vu P) = yu at hrow
      have hmon := rootEquation_monic 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hmon).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, rootEquation, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hmon).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hmat : Algebra.leftMulMatrix bs yu =
          (MM.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, hrow j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (rootEquation 𝓜 hm1 c))
              (algebraMap _ _ (MM j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (MM j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) yu = algebraMap _ (Localization.Away δ) MM.det := by
        rw [Algebra.norm_eq_matrix_det bs, hmat, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hne := norm_ne_zero_of_generic 𝓜 hm1 c hδ0 Tu hTu yu fun Ω _ _ ψ hinj => by
        have hmap := isPoint_map_ringHom 𝓜 (WittVector.map (ψ : _ →+* Ω)) hptu
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (Kb p) (AdjoinRoot (rootEquation 𝓜 hm1 c))) (c g))) =
            fun g => WittVector.map (algebraMap (Kb p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hmap
        have hP0 := hgen Ω _ _ _ hmap hinj
        have h1 : ψ (ev (Kb p) _ Tu δ) =
            ev (Kb p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (Tu i)) δ :=
          map_ev ψ Tu δ
        rw [hδ, ev_levelZero, ev_levelZero] at h1
        rw [← hyu, map_mul, map_pow, h1, map_ev]
        have hu := hmap.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hne
      rw [hnorm, h0, map_zero]
    intro h0
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hpt
    obtain ⟨hpull, hθv⟩ := hpoint S T Θ v hpt
    have hDt' : ev (Kb p) _ v Dt =
        (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDt, map_pow, hpull, hδ, ev_levelZero]
    have hrow : ∀ i : Fin d, ∑ j, ev (Kb p) _ T (MM i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (Kb p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMe i S T Θ v hpt, map_mul, map_pow, hθv]
      ring
    generalize (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at hrow hDt'
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hW1 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hd0
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hpt.2.1
      simp only [hW1, evalRoot, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have hvec : (MM.map (ev (Kb p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (Kb p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact hrow i
    have hCH := aeval_mulVec _ w' _ hvec
      (MM.map (ev (Kb p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCH
    have h0 := congrFun hCH ⟨0, hdpos⟩
    have hlt : (χ.map (ev (Kb p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (Kb p) _ T (χ.coeff (k + 1)) * (D * ev (Kb p) _ v P) ^ (k + 1) =
        (D * ev (Kb p) _ v P) *
          ∑ k ∈ Finset.range d, ev (Kb p) _ T (χ.coeff (k + 1)) * (D * ev (Kb p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hpull, hDt']
    linear_combination (-1 : S) * h0 - hs

end Main


end AbcNumberFields.V.Four
