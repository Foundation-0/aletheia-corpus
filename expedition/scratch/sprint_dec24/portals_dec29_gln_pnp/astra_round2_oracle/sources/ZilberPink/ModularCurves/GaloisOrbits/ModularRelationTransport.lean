import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.InvariantsTransport
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Lattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem leg_j (l : ℂ) : (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (IsogenyEstimate.Leg l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimate.Leg, IsogenyEstimate.a2]
    ring
  have hD : (IsogenyEstimate.Leg l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimate.Leg, IsogenyEstimate.a2]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem exists_leg (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ = x := by
  have hdeg : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [hdeg]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have hl0 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have hl1 : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, hl0, hl1, ?_⟩
  rw [leg_j, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ hl0)
    (pow_ne_zero _ (sub_ne_zero.mpr hl1))), mul_one]

theorem leg_j_map (σ : ℂ →+* ℂ) (l : ℂ) :
    (IsogenyEstimate.Leg (σ l)).c₄ ^ 3 / (IsogenyEstimate.Leg (σ l)).Δ = σ ((IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ) := by
  rw [leg_j, leg_j]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem latticeJInvariant_map_ringHom (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : ZilberPinkModularCurves.P.latticeJInvariant L'' = σ (ZilberPinkModularCurves.P.latticeJInvariant L') := by
  unfold ZilberPinkModularCurves.P.latticeJInvariant
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem latticeJInvariant_eq_of_lattice_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : ZilberPinkModularCurves.P.latticeJInvariant L = ZilberPinkModularCurves.P.latticeJInvariant L' := by
  obtain ⟨a, b⟩ := ZilberPinkModularCurves.J.InvariantsDetermineLattice.g_congr L L' h
  unfold ZilberPinkModularCurves.P.latticeJInvariant
  rw [a, b]

theorem latticeJ_mkPair (a b : ℂ) (h : 0 < (b / a).im) :
    ZilberPinkModularCurves.P.latticeJInvariant (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair a b h) = modularJComplex₂ (b / a) :=
  ZilberPinkModularCurves.J.latticeJInvariant_holds.1 _ h

theorem psi_nsmul (l : ℂ) (L : PeriodPair) (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • psiL L l z = 0 := by
  obtain ⟨hadd, hker, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hc
  have e : psiL L l ((k : ℂ) * z) = k • psiL L l z := by
    have := map_nsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L hadd) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (hker _).symm

theorem omega_one_ne_zero_of_im_pos (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem modRel_of_cyclic_extension (l : ℂ) (Ls L'' : PeriodPair) (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic Ls (IsogenyEstimate.a2 l) = IsogenyEstimate.f l)
    (hred : IsogenyEstimate.TranscendenceArgument.Reduced Ls) (w : ℂ) (hA : IsLatticeAdjoin Ls L'' w) (N : ℕ) (hN : 0 < N)
    (hNw : (N : ℂ) * w ∈ Ls.lattice) (hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ Ls.lattice → N ≤ k) :
    ModRel N (ZilberPinkModularCurves.P.latticeJInvariant Ls) (ZilberPinkModularCurves.P.latticeJInvariant L'') := by
  obtain ⟨P, hP, hredP⟩ := IsogenyEstimate.TranscendenceArgument.existsReducedLatticeBasis_holds L''
  have hsub : Ls.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : Ls.ω₁ ∈ Ls.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : Ls.ω₂ ∈ Ls.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with hMdef
  have h0 : Ls.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : Ls.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have hord := IsogenyEstimate.TranscendenceArgument.U3d_holds l Ls P M hc h0 h1
  have himg : IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup Ls P (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) = IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup Ls L'' (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) := by
    simp only [IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup, hP]
  rw [himg, image_adjoin_eq_zmultiples l Ls L'' hc w hA, IsogenyEstimate.ord, Nat.card_zmultiples] at hord
  have hao : addOrderOf (psiL Ls l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(psi_nsmul l Ls hc w N).1 hNw, fun m hm hm0 h => ?_⟩
    exact absurd (hmin m hm0 ((psi_nsmul l Ls hc w m).2 h)) (not_le.2 hm)
  rw [hao] at hord
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := IsogenyEstimate.TranscendenceArgument.U3e_holds Ls P M h0 h1 ⟨w, hwP, fun k hk hkw => hord ▸ hmin k hk hkw⟩
  have hP1 := omega_one_ne_zero_of_im_pos P hredP.1
  have hL1 := omega_one_ne_zero_of_im_pos Ls hred.1
  set z := Ls.ω₂ / Ls.ω₁ with hzdef
  set z' := P.ω₂ / P.ω₁ with hz'def
  have hz : z * Ls.ω₁ = Ls.ω₂ := div_mul_cancel₀ _ hL1
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hre him
  have hdetM : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * him + ((n0 : ℝ) * z'.im) * hre
  have hpos : 0 < M.det := by
    have hne : M.det ≠ 0 := by
      intro h
      rw [h] at hord
      simp at hord
      omega
    have hv : 0 < z'.im := hredP.1
    have hb : 0 < z.im := hred.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt hv
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [hdetM] at hne ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with hgdef
  have hdetg : g.det = M.det := by
    rw [hdetM]
    simp [g, Matrix.det_fin_two_of]
    ring
  have hMR : MobiusRel g z' z := by
    refine ⟨hdetg ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := ZilberPinkModularCurves.J.modularRelOfMatrix_holds₂ g z' z hredP.1 hMR
  have hcont : ZilberPinkModularCurves.J.cont g = 1 := by
    apply hprim
    have dA : ((ZilberPinkModularCurves.J.cont g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have dB : ((ZilberPinkModularCurves.J.cont g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have a00 := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have a01 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have a10 := dB.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have a11 := dB.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact a11
    · exact a10
    · exact a01
    · exact a00
  have hN' : (g.det / ((ZilberPinkModularCurves.J.cont g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, hdetg]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [ZilberPinkModularCurves.J.latticeJInvariant_holds.1 Ls hred.1, ← latticeJInvariant_eq_of_lattice_eq P L'' hP, ZilberPinkModularCurves.J.latticeJInvariant_holds.1 P hredP.1]
  exact ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ hR

theorem modularRelTransport_of_invariantsTransport (hTR : ZilberPinkModularCurves.G.G1a) : ZilberPinkModularCurves.G.G1b := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hl0, hl1, hlj⟩ := exists_leg (modularJ τ)
  obtain ⟨L, -, hc⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ZilberPinkModularCurves.P.latticeJInvariant (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ) = modularJ τ := by
    rw [latticeJ_mkPair, div_one, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hjL : ZilberPinkModularCurves.P.latticeJInvariant L = modularJ τ := (ZilberPinkModularCurves.J.latticeJInvariant_holds.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hLs⟩ := ZilberPinkModularCurves.J.latticeJInvariant_holds.2.2 _ L (hj0.trans hjL.symm)
  have memL : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ).lattice : Set ℂ) := by
      rw [hLs]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNc
  have hNw : (N : ℂ) * (s / N) ∈ L.lattice := (memL _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hkw
    obtain ⟨m, n, e⟩ := (memL _).1 hkw
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have e3 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := ZilberPinkModularCurves.J.InvariantsDetermineLattice.int_indep τ e3
    have hk' : (k : ℤ) = N * m := by linarith
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    have hkz : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L (s / N) N hN hNw
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hQL : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (memL _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (memL _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hjL' : ZilberPinkModularCurves.P.latticeJInvariant L' = modularJ τ' := by
    rw [← latticeJInvariant_eq_of_lattice_eq _ _ hQL, latticeJ_mkPair, hq, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hσ0 : σ l ≠ 0 := (map_ne_zero σ).mpr hl0
  have hσ1 : σ l ≠ 1 := fun h => hl1 (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨Ls, hreds, hcs⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds (σ l) hσ0 hσ1
  obtain ⟨-, -, hsurj⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg (σ l) Ls hcs
  obtain ⟨w'', hw''⟩ := hsurj (legendrePointMap₃ σ l (psiL L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ Ls.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [psi_nsmul (σ l) Ls hcs, psi_nsmul l L hc]
    change k • IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation Ls (IsogenyEstimate.a2 (σ l)) (IsogenyEstimate.Leg (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (legendrePointMap_injective₂ σ l)]
  obtain ⟨L'', hL''⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver Ls w'' N hN ((key N).2 hNw)
  obtain ⟨h2, h3⟩ := hTR σ l L Ls hc hcs (s / N) N hN hNw L' hL' w'' hw'' L'' hL''
  have hR := modRel_of_cyclic_extension (σ l) Ls L'' hcs hreds w'' hL'' N hN ((key N).2 hNw)
    (fun k hk hkw => hmin k hk ((key k).1 hkw))
  rwa [latticeJInvariant_map_ringHom σ L' L'' h2 h3, hjL', ZilberPinkModularCurves.J.latticeJInvariant_holds.2.1 Ls (σ l) hcs, leg_j_map, hlj] at hR

end

end ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

namespace ZilberPinkModularCurves.G

theorem modularRelTransport_holds : G1b := EtaleDerivationAndModularRelation.modularRelTransport_of_invariantsTransport invariantsTransport_holds

end ZilberPinkModularCurves.G
