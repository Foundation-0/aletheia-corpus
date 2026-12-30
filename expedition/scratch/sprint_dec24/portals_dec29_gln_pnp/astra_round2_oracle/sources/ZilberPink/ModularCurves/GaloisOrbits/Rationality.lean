import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.CyclicSubgroup
import ZilberPink.ModularCurves.GaloisOrbits.LemmaStatements
import ZilberPink.ModularCurves.GaloisOrbits.InvariantsTransport
import ZilberPink.ModularCurves.GaloisOrbits.InvariantsAlgebraic
import ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.ModularCurves.GaloisOrbits.Adjoin
import ZilberPink.ModularCurves.GaloisOrbits.CyclicGenerator

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def PeriodPairOneTau (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) : PeriodPair :=
  IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem mem_Lt (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (z : ℂ) :
    z ∈ (PeriodPairOneTau τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem indep0 (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at him
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem int_mul_mem_lattice (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem psi_sub (l : ℂ) (L : PeriodPair) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (a b : ℂ)
    (e : psiL L l a = psiL L l b) : a - b ∈ L.lattice := by
  obtain ⟨hadd, hker, -⟩ := psi_facts l L h
  rw [← hker]
  have := hadd (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem cast_zsmul {l m : ℂ} (h : m = l) (P : (IsogenyEstimate.Leg m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) h) P := by
  subst h
  rfl

theorem mapFix_zsmul (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (IsogenyEstimate.Leg l).toAffine.Point)
    (k : ℤ) : mapFix σ l h (k • P) = k • mapFix σ l h P := by
  unfold mapFix
  rw [map_zsmul]
  exact cast_zsmul h _ k

theorem c_pos (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination him
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at hre
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination hre
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem prim_dvd (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hco : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (hco.dvd_of_dvd_mul_left hb')
    (hco.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem u_ord (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (scalePair (PeriodPairOneTau τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [mem_scalePair, mem_Lt] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := indep0 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem inter_mem (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (scalePair (PeriodPairOneTau τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (scalePair (PeriodPairOneTau τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (scalePair (PeriodPairOneTau τ hτ) s hs).lattice := by
  rw [mem_scalePair, mem_Lt] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨m2, n2, hmn2⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * m2 + n * c : ℤ) : ℂ) + ((a * n2 - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * hmn2 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := indep0 τ hτ _ _ e
  have hd : a ∣ n := prim_dvd a n b c ha.ne' hp ⟨m - n2, by linarith⟩ ⟨-m2, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [mem_scalePair, mem_Lt]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have haa : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * haa

end Core

theorem lattice_eq_of_isLatticeAdjoin (L M M'' : PeriodPair) (u u3 : ℂ) (hM : IsLatticeAdjoin L M u) (hM'' : IsLatticeAdjoin L M'' u3)
    (k0 x0 : ℤ) (h1 : u3 - (k0 : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * u3 ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [hM'' z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * k0, ?_⟩
    have e : z - ((k * k0 : ℤ) : ℂ) * u = (z - (k : ℂ) * u3) + (k : ℂ) * (u3 - (k0 : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (int_mul_mem_lattice L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * u3 = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * u3) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (int_mul_mem_lattice L k h2)

theorem gen_back (L : PeriodPair) (u u3 : ℂ) (a k0 : ℤ) (ha : 0 < a)
    (hk0 : u3 - (k0 : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * u3 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (hord : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * u3 ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right k0 ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * u3 ∈ L.lattice := by
    have e : (a' : ℂ) * u3 = (a' : ℂ) * (u3 - (k0 : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (int_mul_mem_lattice L a' hk0) (int_mul_mem_lattice L k' hau)
  have hd := hord a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left ha'0).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * u3 = (-(x : ℂ)) * (u3 - (k0 : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * k0 + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := int_mul_mem_lattice L (-x) hk0
  push_cast at this
  exact add_mem this (int_mul_mem_lattice L y hau)

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

theorem quadraticPointRationality_aux : QuadraticPointRationality := by
  intro F hF τ a b c hτ ha hp hq hjF
  obtain ⟨l, hl0, hl1, hjl, F1, hFF1, hlF1, hF1, hdeg1⟩ := legendreParameterDegree_holds F hF (modularJComplex₂ τ) hjF
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have hr2 : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have hr2F : r ^ 2 ∈ F1 := by
    rw [hr2]
    exact intCast_mem F1 _
  obtain ⟨F2, hF12, hrF2, hF2, hdeg2⟩ := SqrtAdjP_holds F1 hF1 r hr2F
  have hβF2 : (a : ℂ) * τ ∈ F2 := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem hrF2 (intCast_mem F2 b)) (inv_mem (intCast_mem F2 2))
  have hlF2 : l ∈ F2 := hF12 hlF1
  obtain ⟨L0, -, hcub0⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  obtain ⟨hJ1, hJ2, hJ3⟩ := ZilberPinkModularCurves.J.J3_holds.2.1
  have hjLt : ZilberPinkModularCurves.P.latticeJInvariant (PeriodPairOneTau τ hτ) = ZilberPinkModularCurves.P.latticeJInvariant L0 := by
    rw [hJ2 L0 l hcub0, hjl, hJ1 (PeriodPairOneTau τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show modularJComplex₂ (τ / 1) = modularJComplex₂ τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := hJ3 _ _ hjLt
  set L := scalePair (PeriodPairOneTau τ hτ) s hs with hL
  have hLL0 : L.lattice = L0.lattice := by
    ext z
    rw [mem_scalePair]
    constructor
    · intro h
      have : z ∈ (L0.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (L0.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (PeriodPairOneTau τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have hcub : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l := by
    obtain ⟨e2, e3⟩ := g_congr L L0 hLL0
    unfold IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic
    rw [e2, e3]
    exact hcub0
  set β : ℂ := (a : ℂ) * τ with hβ
  have hτ0 : 0 < τ.im := hτ
  have hβH : β ∈ UpperHalfPlaneSet₅ := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) hτ0
  have hβ0 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt hβH)
  have hc := c_pos τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have hgP : ZilberPinkModularCurves.J.Prim g := by
    intro d hd
    have h01 := hd 0 1
    have h10 := hd 1 0
    have h11 := hd 1 1
    simp [hg] at h01 h10 h11
    exact hp d h01 h11 h10
  have hgdet : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := CycGenP_holds L β g hgP hgdet hb1 hb2
  have hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have hβw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := cmCyclicSubgroupStable_of_invariantsTransport invariantsTransport_holds F2 l β hlF2 hβF2 hβ0 L hcub hβL w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have hNa : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have hN0 : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have hNu : (N : ℂ) * u ∈ L.lattice := by rw [hNa]; exact hau
  have hβu : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L u N hN0 hNu
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ F2, σ z = z) → σ (ZilberPinkModularCurves.P.latticeJInvariant M) = ZilberPinkModularCurves.P.latticeJInvariant M := by
    intro σ hσF
    have hσl : σ l = l := hσF l hlF2
    have hcub' : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 (σ l)) = IsogenyEstimate.f (σ l) := by rw [hσl]; exact hcub
    obtain ⟨hadd, hker, -⟩ := psi_facts l L hcub
    obtain ⟨-, hker', hsurj'⟩ := psi_facts (σ l) L hcub'
    obtain ⟨u3, hu3⟩ := hsurj' (legendrePointMap₃ σ l (psiL L l u))
    have hfixu : mapFix σ l hσl (psiL L l u) = psiL L l u3 := mapFix_eq σ l hσl L _ u3 hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 hβu
    have hψu : psiL L l u = j • psiL L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, hadd, psi_zsmul l L hcub, (hker _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ hσF)
    have hψ3 : psiL L l u3 = psiL L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← hfixu, hψu, mapFix_zsmul, ← hi, smul_smul]
      exact (psi_zsmul l L hcub (j * i) w).symm
    have h3w := psi_sub l L hcub _ _ hψ3
    have hβu3 : β * u3 ∈ L.lattice := by
      have e : β * u3 = β * (u3 - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (hβL _ h3w) (int_mul_mem_lattice L _ hβw)
    have hNu3 : (N : ℂ) * u3 ∈ L.lattice := by
      rw [← hker', psi_nsmul (σ l) L hcub' N u3, hu3, ← map_nsmul, ← psi_nsmul l L hcub N u,
        (hker _).2 hNu, map_zero]
    have hau3 : (a : ℂ) * u3 ∈ L.lattice := by rw [← hNa]; exact hNu3
    obtain ⟨k0, hk0⟩ := inter_mem τ hτ s hs a b c ha hp hq u3 hau3 hβu3
    have hinj : ∀ t : ℤ, (t : ℂ) * u3 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← hker]
      apply legendrePointMap_injective₂ σ l
      rw [map_zero, psi_zsmul l L hcub t u, map_zsmul, ← hu3, ← psi_zsmul (σ l) L hcub',
        (hker' _).2 ht]
    have hord : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => u_ord τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := gen_back L u u3 a k0 ha hk0 hau hinj hord
    obtain ⟨M'', hM''⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L u3 N hN0 hNu3
    obtain ⟨e2, e3⟩ := invariantsTransport_holds σ l L L hcub hcub' u N hN0 hNu M hM u3 hu3 M'' hM''
    have hlat := lattice_eq_of_isLatticeAdjoin L M M'' u u3 hM hM'' k0 x0 hk0 hx0
    obtain ⟨f2, f3⟩ := g_congr M'' M hlat
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h3' : σ M.g₃ = M.g₃ := by rw [← e3, f3]
    unfold ZilberPinkModularCurves.P.latticeJInvariant
    simp [map_div₀, h2', h3', map_ofNat]
  have hjM : ZilberPinkModularCurves.P.latticeJInvariant M = modularJComplex₂ ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := scalePair (PeriodPairOneTau β hβH) (s / a) hsa with hM0
    have hMM0 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, mem_scalePair, mem_Lt]
      constructor
      · rintro ⟨k, hk⟩
        rw [mem_scalePair, mem_Lt] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have haa : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * haa
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [mem_scalePair, mem_Lt]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have haa : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * haa
    have hrat : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, f3⟩ := g_congr M M0 hMM0
    have : ZilberPinkModularCurves.P.latticeJInvariant M = ZilberPinkModularCurves.P.latticeJInvariant M0 := by
      unfold ZilberPinkModularCurves.P.latticeJInvariant
      rw [f2, f3]
    rw [this, hJ1 M0 (by rw [hrat]; exact hβH), hrat]
  have hl_alg : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, hlF1⟩ : F1) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨g2a, g3a⟩ := invariantsAlgebraic_holds l L hl_alg hcub u N hN0 hNu M hM
  have hjalg : IsAlgebraic ℚ (ZilberPinkModularCurves.P.latticeJInvariant M) := by
    rw [← mem_algebraicClosure_iff] at g2a g3a ⊢
    unfold ZilberPinkModularCurves.P.latticeJInvariant
    refine div_mem (mul_mem ?_ (pow_mem g2a 3)) (sub_mem (pow_mem g2a 3) (mul_mem ?_ (pow_mem g3a 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have hjalg2 : IsAlgebraic F2 (ZilberPinkModularCurves.P.latticeJInvariant M) := hjalg.tower_top F2
  obtain ⟨y, hy⟩ := ZilberPinkModularCurves.C.G0_holds.2 F2 (ZilberPinkModularCurves.P.latticeJInvariant M) hjalg2
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨F2, le_trans hFF1 hF12, hF2, by omega, ?_, r, hrF2, hr2⟩
  rw [← hjM, ← hy]
  exact y.2

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

namespace ZilberPinkModularCurves.G

theorem quadraticPointRationality_holds : QuadraticPointRationality := PolynomialNormAndLatticeGenerators.quadraticPointRationality_aux

end ZilberPinkModularCurves.G
