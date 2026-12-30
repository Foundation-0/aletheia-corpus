import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

variable {κ : Type}

private theorem par_self (x : κ → ℂ) : Par x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem par_of_par_of_par {a b y z : κ → ℂ} (hy : Par a y) (hz : Par b z) (hyz : Par y z) :
    Par a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem degLe_of_par {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : DegLe E d x) (hp : Par x y) :
    DegLe E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem degLe_mono {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : DegLe E d x) (hdD : d ≤ D) :
    DegLe E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans hdD, hx⟩

private theorem exists_bound_of_le_mul_rpow (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with hTdef
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with hydef
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ hd1
  have hTle : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [hTdef]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤ (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hTle (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ hd1 (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem closed_forms_of_closed {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : Closed X (formsOver θ K) V) : Closed X (fm θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

end SiegelZilberPink.F

theorem SiegelZilberPink.F.P5_of : SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P5 := by
  classical
  intro hComplexAutOfAlgIndependent hP3 A κ _ X θ 𝒯 Spc sp Cx ζ hM hS hO E hE hζ hCx V hV
  obtain ⟨c, k, hck⟩ := hCx
  obtain ⟨hVfm, hVX⟩ := SiegelZilberPink.F.closed_forms_of_closed hV
  obtain ⟨C, hC⟩ := hO V hVfm (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := SiegelZilberPink.F.exists_bound_of_le_mul_rpow C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl⟩
  have hpX := hVX hpV
  obtain ⟨d, σ, hσE, hσd, hpd, hσpar⟩ := (hComplexAutOfAlgIndependent E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, SiegelZilberPink.F.Conj X θ (σ i) p q ∧
      SiegelZilberPink.F.dim X (SiegelZilberPink.F.fm θ) (sp q) = SiegelZilberPink.F.dim X (SiegelZilberPink.F.fm θ) (sp p) :=
    fun i => hS.gal (σ i) (hσE i ζ hζ) p hpX
  choose q hq hqdim using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ SiegelZilberPink.F.Jump X θ sp V (q i) := by
    intro i
    have hσ := ((hP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS).2.2 (σ i) (hσE i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, hjump⟩ := (hσ.2 (E : Set ℂ) (hσE i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (hjump h)⟩
  have hqcx : ∀ i, ∃ N ≤ c * d ^ k, Cx (sp (q i)) N := fun i =>
    hck d (q i) (hq i).2.1 (SiegelZilberPink.F.degLe_of_par (hσd i) (hq i).2.2)
  have hinj : ∀ i j, SiegelZilberPink.Par (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    hσpar i j (SiegelZilberPink.F.par_of_par_of_par (hq i).2.2 (hq j).2.2 h)
  have hqinj : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact SiegelZilberPink.F.par_self _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
  have hdD : d ≤ D := by
    apply hD d
    by_contra hlt
    have hmemS : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        SiegelZilberPink.F.dim X (SiegelZilberPink.F.fm θ) (sp p') = SiegelZilberPink.F.dim X (SiegelZilberPink.F.fm θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, Cx (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hcx⟩ := hqcx i
      exact ⟨(hqV i).1, hqdim i, N, hN.trans (Nat.le_succ _), hcx⟩
    have hparS : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        SiegelZilberPink.Par (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' hpar
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j hpar]
    obtain ⟨p', hp', hj⟩ := hC (SiegelZilberPink.F.dim X (SiegelZilberPink.F.fm θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) hmemS hparS (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  obtain ⟨N, hN, hcx⟩ := hck D p hpX (SiegelZilberPink.F.degLe_mono hpd hdD)
  exact Set.mem_biUnion hN ⟨(hS.least p hpX).1.1, hcx⟩
