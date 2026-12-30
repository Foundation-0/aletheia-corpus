import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma differentiableOn_det {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma differentiableOn_inv_apply {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((differentiableOn_det h).inv hd).mul (differentiableOn_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma det_sub_bar_ne_zero (hL6 : L6) {τ₀ τ : Pt g} (h₀ : τ₀ ∈ siegel g) (h : τ ∈ siegel g) :
    (τ - bar τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := hL6 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - bar τ₀)⁻¹ + co τ₀ τ = (τ - bar τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def combo {m : ℕ} (b : Fin m → Pt g) (c : Fin m → ℂ) : Pt g := ∑ k, c k • b k

private def filtMat (τ₀ : Pt g) (W : MatrixTensorSquare₂ g ℂ) (s : Pt g) : Pt g :=
  omL τ₀ * (1 - xi τ₀ s) * app W (mu τ₀ + (2 : ℂ) • xi τ₀ s) * (1 + xi τ₀ s) * omR τ₀

private lemma map_app {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : MatrixTensorSquare₂ g R) (Y : Mat g R) :
    (app v Y).map f = app (v.map f) (Y.map f) := by
  ext i j
  simp [app, map_sum, map_mul]

private lemma exists_poly_filtMat {m : ℕ} (τ₀ : Pt g) (b : Fin m → Pt g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ,
      ∀ (W : MatrixTensorSquare₂ g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = filtMat τ₀ W (combo b c) p.1 p.2 := by
  classical
  let Cm : ℂ →+* MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ := C
  let sP := ∑ k, (X (Sum.inr k) : MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ) • (b k).map Cm
  let xiP := (omR (bar τ₀)).map Cm * sP * (omL (bar τ₀)).map Cm
  let WP : MatrixTensorSquare₂ g (MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let fP := (omL τ₀).map Cm * (1 - xiP) * app WP ((mu τ₀).map Cm + Cm 2 • xiP) * (1 + xiP) * (omR τ₀).map Cm
  refine ⟨fun p => fP p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map Cm).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [Cm]
  have hs : sP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = combo b c := by
    ext i j
    simp [sP, combo, Cm, Matrix.sum_apply]
  have hxi : xiP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = xi τ₀ (combo b c) := by
    simp only [xiP, Matrix.map_mul, hC, hs, xi]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : fP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = filtMat τ₀ W (combo b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (xiP i j) = xi τ₀ (combo b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - xiP).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - xi τ₀ (combo b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + xiP).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + xi τ₀ (combo b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((mu τ₀).map Cm + Cm 2 • xiP).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        mu τ₀ + (2 : ℂ) • xi τ₀ (combo b c) := by
      ext i j; simp [Cm, hx]
    simp only [fP, filtMat, Matrix.map_mul, hC, map_app, hW, h1, h2, h3]
  show eval _ (fP p.1 p.2) = _
  rw [← key]; rfl

private lemma app_add' (W : MatrixTensorSquare₂ g ℂ) (Y Z : Mat g ℂ) : app W (Y + Z) = app W Y + app W Z := by
  ext i j
  simp [app, mul_add, Finset.sum_add_distrib]

private lemma app_smul' (W : MatrixTensorSquare₂ g ℂ) (e : ℂ) (Y : Mat g ℂ) : app W (e • Y) = e • app W Y := by
  ext i j
  simp [app, Finset.mul_sum, mul_left_comm]

private lemma xi_smul' (τ₀ s : Pt g) (e : ℂ) : xi τ₀ (e • s) = e • xi τ₀ s := by
  simp [xi, Matrix.mul_smul, Matrix.smul_mul]

private lemma filtMat_smul (τ₀ : Pt g) (W : MatrixTensorSquare₂ g ℂ) (s : Pt g) (e : ℂ) :
    filtMat τ₀ W (e • s) = omL τ₀ * app W (mu τ₀) * omR τ₀ +
      e • (omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) + app W (mu τ₀) * xi τ₀ s - xi τ₀ s * app W (mu τ₀)) *
        omR τ₀) +
      e ^ 2 • (omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) * xi τ₀ s - xi τ₀ s * ((2 : ℂ) • app W (xi τ₀ s)) -
        xi τ₀ s * app W (mu τ₀) * xi τ₀ s) * omR τ₀) +
      e ^ 3 • (omL τ₀ * (-(xi τ₀ s * ((2 : ℂ) • app W (xi τ₀ s)) * xi τ₀ s)) * omR τ₀) := by
  simp only [filtMat, xi_smul', app_add', app_smul']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma hasDerivAt_filtMat (τ₀ : Pt g) (W : MatrixTensorSquare₂ g ℂ) (s : Pt g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => filtMat τ₀ W (e • s) i j)
      ((omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) + app W (mu τ₀) * xi τ₀ s - xi τ₀ s * app W (mu τ₀)) *
        omR τ₀) i j) 0 := by
  simp_rw [filtMat_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) + app W (mu τ₀) * xi τ₀ s - xi τ₀ s * app W (mu τ₀)) *
    omR τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((omL τ₀ * app W (mu τ₀) * omR τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) * xi τ₀ s - xi τ₀ s * ((2 : ℂ) • app W (xi τ₀ s)) -
        xi τ₀ s * app W (mu τ₀) * xi τ₀ s) * omR τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((omL τ₀ * (-(xi τ₀ s * ((2 : ℂ) • app W (xi τ₀ s)) * xi τ₀ s)) * omR τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma map_eval_polyCombo {m : ℕ} (A₀ : Pt g) (b : Fin m → Pt g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + combo b c := by
  ext i j
  simp [combo, Matrix.sum_apply, map_sum]

private lemma exists_poly_inv_entry {m : ℕ} (A₀ B : Pt g) (b : Fin m → Pt g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + combo b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + combo b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have hmap : AP.map (eval c) = A₀ + combo b c := map_eval_polyCombo A₀ b c
  have hdet : eval c AP.det = (A₀ + combo b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + combo b c).adjugate p.1 p.2 := by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, hdet] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, hdet, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end SiegelZilberPink

open Matrix Complex MvPolynomial SiegelZilberPink in
theorem SiegelZilberPink.WeaklySpecialDomains.T1_of : SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.T1a → SiegelZilberPink.HolomorphicDiscRank → SiegelZilberPink.T1c → SiegelZilberPink.T1 := by
  intro hL6 hL7 hL8 hT1a hT1b hT1c g 𝔥 𝔩 N v τ w hτ hw hrk hw0 hv hadm hnor harc
  classical
  set τ₀ := τ 0 with hτ₀
  have h₀ : τ₀ ∈ siegel g := hadm.1
  obtain ⟨hco, hunco, hco0, -⟩ := hL6 g τ₀ h₀
  obtain ⟨hmu, hkeep, hproj⟩ := hT1c g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((hL7 g τ₀ h₀).2.2.2 𝔩 hnor).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → Pt g := fun k => (b k : Pt g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegel g := fun t ht => (harc t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (hL8 g 𝔩 τ₀ hnor (τ t) (hsg t ht)).1 (harc t ht).1
  have hcombo : ∀ x ∈ slice 𝔩 τ₀, combo bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, combo bv (c t) = co τ₀ (τ t) :=
    fun t ht => hcombo _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← hτ₀, hco0]
  have hc : Hol c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine differentiableOn_inv_apply (A := fun t => τ t - bar τ₀) (fun a b' => ?_)
      (fun t ht => det_sub_bar_ne_zero hL6 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := exists_poly_filtMat τ₀ bv
  have hEt : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (ent w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := hco (τ t) (hsg t ht)
    have hk : Keeps (w t) (siegelChartInverse τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (harc t ht).2
    have h0 := hkeep _ hd.1 (w t) hk
    rw [show ent w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [filtMat, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] Pt g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = combo bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have hder : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (ent w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := combo bv y with hs
    have hsl : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : MatrixTensorSquare₂ g ℂ := v.map (Int.cast : ℤ → ℂ)
    have hfun : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (ent w 0) (c 0 + e • y)) (E p)) =
        fun e => filtMat τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show ent w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [combo, hs, Finset.smul_sum, smul_smul]
    have hD : omL τ₀ * ((2 : ℂ) • app W (xi τ₀ s) + app W (mu τ₀) * xi τ₀ s - xi τ₀ s * app W (mu τ₀)) *
        omR τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [hfun, (hasDerivAt_filtMat τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (hproj 𝔥 N v hadm hv).1
    have hinner : (2 : ℂ) • app W (xi τ₀ s) + app W (mu τ₀) * xi τ₀ s - xi τ₀ s * app W (mu τ₀) =
        (2 : ℂ) • (app W (xi τ₀ s) - (N : ℂ) • xi τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (hmu s).1, (hmu s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : omL τ₀ * (app W (xi τ₀ s) - (N : ℂ) • xi τ₀ s) * omR τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (hproj 𝔥 N v hadm hv).2 s (hsym s hsl) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hrkc : RkLe (1 + Module.finrank ℂ U) c := hT1a _ (Fin g × Fin g) m 1 (ent w) c E U hw hc hrk hEt hder
  rw [← hU]
  refine (hT1b (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (ent τ) hc hτ hrkc).2 fun p => ?_
  obtain ⟨P, hP⟩ := exists_poly_inv_entry ((τ₀ - bar τ₀)⁻¹) (bar τ₀) bv p
  have hgood : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - bar τ₀)⁻¹ + combo bv (c t)).det ≠ 0 ∧
      ent τ t p = (bar τ₀ + ((τ₀ - bar τ₀)⁻¹ + combo bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := hco (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(hunco _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show ent τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (hgood 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(hgood t ht).2]
  exact (hP _ (hgood t ht).1).2
