import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.RealSpan
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def Carries (a b : Mat g ℚ) (𝔩 𝔩' : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ 𝔩'

private def pullAlg (c d : Mat g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma carries_pullAlg (a b : Mat g ℚ) (hba : b * a = 1) (𝔩' : Lie g) :
    Carries a b (pullAlg a b hba 𝔩') 𝔩' := fun _ => Iff.rfl

private lemma carries_symm {a b : Mat g ℚ} (hab : a * b = 1) {𝔩 𝔩' : Lie g}
    (h : Carries a b 𝔩 𝔩') : Carries b a 𝔩' 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma exists_carries {a b : Mat g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ 𝔩', Carries a b 𝔩 𝔩' :=
  ⟨pullAlg b a hab 𝔩, carries_symm hba (carries_pullAlg b a hab 𝔩)⟩

private lemma ratMatrixToReal_mul_distrib (A B : Mat g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma ratMatrixToReal_one : toR (1 : Mat g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma ratMatrixToReal_mul_eq_one {a b : Mat g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← ratMatrixToReal_mul_distrib, hab, ratMatrixToReal_one]

private lemma realSpan_carries {a b : Mat g ℚ} {𝔩 𝔩' : Lie g} (h : Carries a b 𝔩 𝔩') {Y : Mat g ℝ}
    (hY : Y ∈ rs 𝔩) : toR a * Y * toR b ∈ rs 𝔩' := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ 𝔩' := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [ratMatrixToReal_mul_distrib, ratMatrixToReal_mul_distrib]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma mem_realSpan_iff_conj_mem {a b : Mat g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 𝔩' : Lie g}
    (h : Carries a b 𝔩 𝔩') (Y : Mat g ℝ) : Y ∈ rs 𝔩 ↔ toR a * Y * toR b ∈ rs 𝔩' := by
  refine ⟨realSpan_carries h, fun hY => ?_⟩
  have := realSpan_carries (carries_symm hab h) hY
  have hba' := ratMatrixToReal_mul_eq_one hba
  rwa [← mul_assoc, ← mul_assoc, hba', one_mul, mul_assoc, hba', mul_one] at this

private lemma isSymplecticLie_conj {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : Mat g ℚ} (hA : IsSymplecticLie A) : IsSymplecticLie (a * A * b) := by
  have hJ : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold IsSymplecticLie at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [hJ, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def conjEquiv {K : Type} [Field K] (a b : Mat g K) (hab : a * b = 1) (hba : b * a = 1) :
    Mat g K ≃ₗ[K] Mat g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_of_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma anti_iff {A B : Mat g ℝ} (hBA : B * A = 1) {τ τ' : Pt g}
    (hcx : cx τ' = A * cx τ * B) (Y : Mat g ℝ) : Y ∈ anti τ ↔ A * Y * B ∈ anti τ' := by
  simp only [anti, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * cx τ * B * (A * Y * B) + A * Y * B * (A * cx τ * B) =
      A * (cx τ * Y + Y * cx τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma conj_mul_conj {K : Type} [Field K] {A B : Mat g K} (hBA : B * A = 1) (X Y : Mat g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma conj_conj_inv {K : Type} [Field K] {A B : Mat g K} (hAB : A * B = 1) (X : Mat g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma trace_conj {K : Type} [Field K] {A B : Mat g K} (hBA : B * A = 1) (X : Mat g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma ratMatrixToReal_mul_mul (a b X : Mat g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [ratMatrixToReal_mul_distrib, ratMatrixToReal_mul_distrib]

private lemma weaklySpecialDim_carries {a b : Mat g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 𝔩' : Lie g}
    (h : Carries a b 𝔩 𝔩') {τ τ' : Pt g} (hcx : cx τ' = toR a * cx τ * toR b) :
    md 𝔩' τ' = md 𝔩 τ := by
  unfold md
  rw [finrank_eq_of_iff (conjEquiv (toR a) (toR b) (ratMatrixToReal_mul_eq_one hab) (ratMatrixToReal_mul_eq_one hba))
    (rs 𝔩 ⊓ anti τ) (rs 𝔩' ⊓ anti τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_realSpan_iff_conj_mem hab hba h Y, anti_iff (ratMatrixToReal_mul_eq_one hba) hcx Y]
  rfl

private lemma finrank_carries {a b : Mat g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 𝔩' : Lie g}
    (h : Carries a b 𝔩 𝔩') : Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 :=
  finrank_eq_of_iff (conjEquiv a b hab hba) 𝔩.toSubmodule 𝔩'.toSubmodule h

private lemma mem_mumfordTate_iff (τ : Pt g) (A : Mat g ℚ) : A ∈ mt τ ↔ ∀ 𝔥 : Lie g, cx τ ∈ rs 𝔥 → A ∈ 𝔥 := by
  rw [mt, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma mumfordTate_carries {a b : Mat g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : Pt g}
    (hcx : cx τ' = toR a * cx τ * toR b) : Carries a b (mt τ) (mt τ') := by
  intro A
  rw [mem_mumfordTate_iff, mem_mumfordTate_iff]
  constructor
  · intro hA 𝔥' h𝔥'
    have hc := carries_pullAlg a b hba 𝔥'
    exact (hc A).1 (hA _ ((mem_realSpan_iff_conj_mem hab hba hc _).2 (hcx ▸ h𝔥')))
  · intro hA 𝔥 h𝔥
    obtain ⟨𝔥', hc⟩ := exists_carries hab hba 𝔥
    exact (hc A).2 (hA 𝔥' (hcx ▸ realSpan_carries hc h𝔥))

private lemma cm_carries {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : Pt g}
    (hτ' : τ' ∈ siegel g) (hcx : cx τ' = toR a * cx τ * toR b) (hτ : IsCMPoint₂ τ) : IsCMPoint₂ τ' := by
  obtain ⟨-, t, ht, hcm⟩ := hτ
  refine ⟨hτ', a * t * b, isSymplecticLie_conj ha hab hba ht, fun A hA hAt => ?_⟩
  have hA0 : IsSymplecticLie (b * A * a) := isSymplecticLie_conj hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [hAt]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := hcm _ hA0 hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← ratMatrixToReal_mul_mul, conj_conj_inv hab]
  rw [hcx, hA, conj_mul_conj (ratMatrixToReal_mul_eq_one hba), conj_mul_conj (ratMatrixToReal_mul_eq_one hba), h0]

private lemma toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma toQ_one : toQ (1 : Mat g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma den_carries {a b : Mat g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 𝔩' : Lie g}
    (h : Carries (toQ a) (toQ b) 𝔩 𝔩') (N : ℕ) (hN : Den (𝔩 : Set (Mat g ℚ)) N) :
    Den (𝔩' : Set (Mat g ℚ)) N := by
  have qab : toQ a * toQ b = 1 := by rw [← toQ_mul, hab, toQ_one]
  have qba : toQ b * toQ a = 1 := by rw [← toQ_mul, hba, toQ_one]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [toQ_mul, toQ_mul]
    exact (h _).1 hB₀
  · have hY₀ : toQ b * Y * toQ a ∈ 𝔩 := (carries_symm qab h Y).1 hY'
    have e₁ : toQ a * ((N : ℚ) • toQ (b * A * a) - toQ B₀) * toQ b =
        (N : ℚ) • toQ A - toQ (a * B₀ * b) := by
      simp only [toQ_mul]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, conj_conj_inv qab]
    have e : ((N : ℚ) • toQ A - toQ (a * B₀ * b)) * Y = toQ a *
        ((((N : ℚ) • toQ (b * A * a) - toQ B₀) * (toQ b * Y * toQ a))) * toQ b := by
      rw [← conj_mul_conj qba, e₁, conj_conj_inv qab]
    rw [e, trace_conj qba]
    exact hY _ hY₀

private lemma inSymplecticLie_carries {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 𝔩' : Lie g} (h : Carries a b 𝔩 𝔩') (hsp : InSymplecticLieAlgebra₂ 𝔩) : InSymplecticLieAlgebra₂ 𝔩' := by
  intro B hB
  have := isSymplecticLie_conj ha hab hba (hsp _ ((carries_symm hab h B).1 hB))
  rwa [conj_conj_inv hab] at this

private lemma normalised_of_carries {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 𝔩' : Lie g} (h : Carries a b 𝔩 𝔩') {τ τ' : Pt g} (hτ' : τ' ∈ siegel g)
    (hcx : cx τ' = toR a * cx τ * toR b) (hN : Nor 𝔩 τ) : Nor 𝔩' τ' := by
  obtain ⟨-, hsp, hn⟩ := hN
  refine ⟨hτ', inSymplecticLie_carries ha hab hba h hsp, fun B hB => ?_⟩
  have hB₀ := (carries_symm hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← ratMatrixToReal_mul_mul, conj_conj_inv hab]
  have e : cx τ' * toR B - toR B * cx τ' =
      toR a * (cx τ * toR (b * B * a) - toR (b * B * a) * cx τ) * toR b := by
    rw [hcx, hB, conj_mul_conj (ratMatrixToReal_mul_eq_one hba), conj_mul_conj (ratMatrixToReal_mul_eq_one hba), mul_sub, sub_mul]
  rw [e]
  exact realSpan_carries h (hn _ hB₀)

private lemma tight_carries {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 𝔩' : Lie g} (h : Carries a b 𝔩 𝔩') {τ τ' : Pt g} (hτ' : τ' ∈ siegel g)
    (hcx : cx τ' = toR a * cx τ * toR b) (hT : Tight 𝔩 τ) : Tight 𝔩' τ' := by
  refine ⟨normalised_of_carries ha hab hba h hτ' hcx hT.1, fun 𝔪 h𝔪 => ?_⟩
  have hc := carries_pullAlg a b hba 𝔪
  have hle : rs 𝔩 ⊓ anti τ ≤ rs (pullAlg a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (mem_realSpan_iff_conj_mem hab hba hc Y).2
      (h𝔪 (Submodule.mem_inf.2 ⟨realSpan_carries h hY.1, (anti_iff (ratMatrixToReal_mul_eq_one hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((carries_symm hab h B).1 hB))
  rwa [conj_conj_inv hab] at this

private lemma adm_carries {a b : Mat g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 𝔩' : Lie g} (h : Carries a b 𝔩 𝔩') {τ τ' : Pt g} (hτ' : τ' ∈ siegel g)
    (hcx : cx τ' = toR a * cx τ * toR b) (hA : Adm 𝔩 τ) : Adm 𝔩' τ' :=
  ⟨hτ', inSymplecticLie_carries ha hab hba h hA.2.1, hcx ▸ realSpan_carries h hA.2.2⟩

theorem lieTransportOfStructure_holds : LieTransportOfStructure := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, hone, hact⟩ := L2_holds g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (ratMatrixToReal_mul_eq_one hab)
  have hcx : ∀ τ ∈ siegel g, rationalSiegelAction α τ ∈ siegel g ∧ cx (rationalSiegelAction α τ) = toR α * cx τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨exists_carries hab hba, fun τ hτ => ?_, fun 𝔩 𝔩' h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := mumfordTate_carries hab hba hc
    exact ⟨hm, weaklySpecialDim_carries hab hba hm hc, cm_carries hα hβ hab hba hs hc⟩
  refine ⟨finrank_carries hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : toQ (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← toQ_mul, h1, toQ_one])).symm
    refine den_carries h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨normalised_of_carries hα hab hba h hs hc, tight_carries hα hab hba h hs hc,
    adm_carries hα hab hba h hs hc, ?_, weaklySpecialDim_carries hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact realSpan_carries h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : rationalSiegelAction α (rationalSiegelAction α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (hone τ₂).1]
    refine ⟨rationalSiegelAction α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [mem_realSpan_iff_conj_mem hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end SiegelZilberPink
