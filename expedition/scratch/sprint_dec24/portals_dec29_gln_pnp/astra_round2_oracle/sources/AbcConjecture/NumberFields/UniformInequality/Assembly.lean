module
public import AbcConjecture.NumberFields.UniformInequality.RelationBounds
public import AbcConjecture.NumberFields.UniformInequality.Gaps

@[expose] public section

noncomputable section
namespace AbcNumberFields.UniformInequality
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

theorem ev_bar_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (bar p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (uni p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [uni, WittVector.coeff_mk]
  rw [bar, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem PointIntegerData.gap {s m κ d t : ℕ} {h o : ℝ} {z : FieldLetter (rN d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : PointIntegerData d (rN d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : rN d t * o ≤ h) (j : ℕ) :
    gam d (rN d t) s (lN s d t) m κ (fun x => lh (z x)) j + h ≤
      gg d s (lN s d t) m κ j * lp (Algebra.norm ℤ (z (placeLetter (rN d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have er : (rN d t : ℝ) = 22 * w := by rw [hw, rN]; push_cast; ring
    have el : (lN s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, lN]; push_cast; ring
    have eδ : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have eh : h = 22 * w * y := by rw [hy]; field_simp
    have hoy : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← er]
      exact hr
    have hy0 : 0 ≤ y := ho.trans hoy
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.big FieldLetter.a0 (by simp)
    have h2 := fd.big FieldLetter.b0 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [er, ← hy] at h3 h4
    have e6 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [er, eδ, e6] at h5
    have hT : (1 : ℝ) ≤ TT m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold TT; positivity))
    have := gap0 (S := lh (z FieldLetter.a0) + lh (z FieldLetter.b0)) (a := lh (z FieldLetter.al) + lh (z FieldLetter.be))
      (N := lp (Algebra.norm ℤ (z FieldLetter.psi))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [gam, gg, placeLetter]
    rw [Nat.cast_mul, Nat.cast_sub (two_mul_add_one_le_lN s d t), er, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.big FieldLetter.a (by simp)
    have h2 := fd.big FieldLetter.b (by simp)
    have h3 := fd.big FieldLetter.c (by simp)
    have h4 : (8 * d : ℝ) ≤ rN d t := by exact_mod_cast rN_ge d t
    have := gap1 (κ := κ) (G := GG d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (GG d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast mul_le_gap_succ hd κ j) (by exact_mod_cast mul_sum_gap_le_gap_succ hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.nc
    simp only [gam, gg, placeLetter]
    rw [Finset.sum_range_succ]
    exact this

theorem glue : Glue := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ hFd x h0 h1
  by_contra hcon
  have hL := one_le_logDiscriminantSize F
  have hN := normalizedLogRadical_nonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := two_le_rN d t
  have hr' : (2 : ℝ) ≤ rN d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcVojtaHyperbolicity.normalizedLogRadical x +
      (rN d t * (cF d (rN d t) * lD F) + J₀ * lD F + Q * lD F + lD F) < AbcVojtaHyperbolicity.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [aN, lD]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (rN d t) * lD F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have ho0 : 0 ≤ o := by rw [ho]; positivity
  have hJL : (J₀ : ℝ) ≤ J₀ * lD F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hQL : (Q : ℝ) ≤ Q * lD F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJ0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ rN d t * o := mul_le_mul_of_nonneg_right hr' ho0
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcVojtaHyperbolicity.normalizedLogRadical x := by positivity
  have hδ : AbcVojtaHyperbolicity.normalizedLogRadical x ≤ (1 - 1 / (t + 2)) * AbcVojtaHyperbolicity.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (rN d t) hFd hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hh1 : 1 ≤ h := by linarith
  have hdh : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJp : 0 < J := by linarith
  obtain ⟨k1, k2, k3⟩ := kA_lower_bounds s (lN s d t) m κ hd hr
  have k2' : (50 * d : ℝ) ≤ kA d (rN d t) s (lN s d t) m κ := by exact_mod_cast k2
  have τ0 : ∀ y, 0 ≤ lh (z y) / J := fun y => div_nonneg (logHouse_nonneg₆ _) hJp.le
  have nle : ∀ y, lp (Algebra.norm ℤ (z y)) ≤ d * lh (z y) := fun y => hFd ▸ lp_norm_le (z y)
  have nc : lp (Algebra.norm ℤ (z FieldLetter.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show lh (z FieldLetter.c) ≤ 2 * h by linarith [fd.big FieldLetter.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [nle FieldLetter.c]
  have nm : lp (Algebra.norm ℤ (z FieldLetter.m)) ≤ d * h :=
    (nle FieldLetter.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hpM, hkp, hσ, hkill⟩ := hO F hFd J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (rN d t) i)) (placeLetter _) (gg d s (lN s d t) m κ)
    (fun y => lh (z y) / J) (gam d (rN d t) s (lN s d t) m κ fun y => lh (z y) / J)
    (Algebra.norm ℤ (z FieldLetter.c) * Algebra.norm ℤ (z FieldLetter.m)) (by linarith) (by change Q * lD F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJp.ne').ge, by
      rw [div_le_iff₀ hJp]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((rel_bd hr i).1.trans k1), fun a => by
      have := mul_le_mul_of_nonneg_left (logHouse_intCast_le_two (F := F) ((rel_bd hr i).2 a)) hQ0
      rw [coeff_map, eq_intCast]
      change Q * lh _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨k3 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [placeLetter]; linarith
      | succ j => simp only [placeLetter]; linarith, gam_nonneg hd _ _ _ _ _ τ0 j, by
      have h2 := fd.gap (s := s) (m := m) (κ := κ) hd ho0 (by linarith) j
      have h3 : 1 / (kA d (rN d t) s (lN s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJp]
        nlinarith
      rw [gam_div _ _ _ _ _ _ _ hJp, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJp.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((lp_mul_le _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (lN s d t) m κ d (rN d t) _ hc hd hr (two_mul_add_one_le_lN s d t) le_rfl p hkp _ τ0
  have erel : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (FieldLetter (rN d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => uni p (fun _ : FieldLetter (rN d t) × Fin d => m + 1) (JetTheory.Kb p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => uni p (fun _ : FieldLetter (rN d t) × Fin d => m + 1) (JetTheory.Kb p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [erel] at hkill
  have hz := hkill _ hmem
  have uc := coeff_ne_zero (hσ (z FieldLetter.c)) fun hdvd => hpM (hdvd.mul_right _)
  have um := coeff_ne_zero (hσ (z FieldLetter.m)) fun hdvd => hpM (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, ev_bar_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (uc i)))
    (pow_ne_zero _ (pow_ne_zero _ (um i)))) hz

end AbcNumberFields.UniformInequality
