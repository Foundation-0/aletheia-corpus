/- Reading edition
Proves monotonicity and conjunction rules for prime quantifiers, inclusion of principal
congruence subgroups, degree scaling and congruence lifting, then combines them to prove a
conditional main assembly.
-/

import Mathlib
import P.PureShimura.E.EtaleChartUpwardAndMainAssemblies

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv DiagonalTorsion IsAdaptedSelfCentralizingSubspace queryKey translateWitt inSomeLocalChart)

theorem almostAllPrimes_and2 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : ForAlmostAllPrimes P) (hQ : ForAlmostAllPrimes Q) :
    ForAlmostAllPrimes fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem boundedPrimes_mono2 {P Q : ∀ p, Place2 p → Prop} (hP : HasBoundedProjectiveCoords P) (h : ∀ p v, P p v → Q p v) : HasBoundedProjectiveCoords Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem boundedPrimes_and {P Q : ∀ p, Place2 p → Prop} (hP : HasBoundedProjectiveCoords P) (hQ : HasBoundedProjectiveCoords Q) : HasBoundedProjectiveCoords fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := almostAllPrimes_and2 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem splitPrimes_and2 {P Q : ∀ p, Place2 p → Prop} (hP : FunctionalTranscendence P) (hQ : FunctionalTranscendence Q) : FunctionalTranscendence fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, boundedPrimes_mono2 (boundedPrimes_and hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem principalCongruence_mul_le {D : Datum2} (a b : ℕ) : D.level2 (a * b) ≤ D.level2 b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem projHeight_mul_degree {D : Datum2} {d e : ℕ} {α : SquareMatrix D.n ℚ} (h : IsBoundedIsogeny D D d α) (he : 0 < e) : IsBoundedIsogeny D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem diagonalTorsion_three_of_mul {p : ℕ} {v : Place2 p} {D : Datum2} {𝔱 : RationalSubspace D.n} {h : Vec2 D.n ℂ} {δ : SquareMatrix D.n ℚ} {m₀ : ℕ}
    (ht : DiagonalTorsion v 𝔱 (3 * m₀) h δ) : DiagonalTorsion v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem eqv_pow_succ_of_eqv {n r j : ℕ} {α : SquareMatrix n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem level_etale_main_assembly : LevelEtaleMainAssembly := by
  intro hUniformInput hBaseInput hAdvice hTransfer hClosed hIndepBound hSizeAux hT1Mem hLowerEstimates hSourceIndex hKInput hSplitInput hExtraInput boundedDiag S hS
  intro D 𝔱 T o m x hxMem hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have hSource : SourceCodeIndex (S.C D) (o.pr x) 𝔱 := hSourceIndex D (S.C D) (o.pr x) 𝔱 ⟨S⟩ hxMem
  have hBoundedDiag := boundedDiag S hS D (o.pr x) 𝔱 hxMem m₀ hm₀
  have hSplitData2 := hSplitInput S hS D (o.pr x) 𝔱 3 T o m hxMem h0 dvd_rfl hIs
  obtain ⟨r, -, hr, hNotDvd6, hRProp, hDAux⟩ := hIndepBound.2 _ (splitPrimes_and2 hBoundedDiag.2 hSplitData2) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => hNotDvd6 (e.mul_right _)
  have hTransferApp := hTransfer D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r hxMem hSource hr hrM hDAux
  have hG := (hClosed D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := hLowerEstimates D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := hKInput D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := hExtraInput S hS D (o.pr x) 𝔱 3 T o m hxMem h0 dvd_rfl hIs
  have hBoundedCoords : HasBoundedProjectiveCoords fun p v => ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v (S.C D) y → inSomeLocalChart v (S.C D) (translateWitt α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have hFamilyProp : HasBoundedProjectiveCoords fun p v => m.CoordinateFamily v.V x := by
    obtain ⟨N, hN, h⟩ := (hUniformInput T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have hNeR : HasBoundedProjectiveCoords fun p (_ : Place2 p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := splitPrimes_and2 hRProp (splitPrimes_and2 hTransferApp (splitPrimes_and2 hE hDAux))
  obtain ⟨N, hN, hNSpec⟩ := boundedPrimes_and hR (boundedPrimes_and hBoundedDiag.1 (boundedPrimes_and hG
    (boundedPrimes_and hL.2.1 (boundedPrimes_and hK (boundedPrimes_and hBoundedCoords (boundedPrimes_and hFamilyProp hNeR))))))
  refine ⟨r, N, K, hr, hNotDvd6, hN, hKf, fun p hp hNotDvd v => ?_⟩
  obtain ⟨hR3, hunr, ⟨hgd, hInt, -⟩, hExtend, hkp, hHeightBound, hPoint, hpr⟩ := hNSpec p hp hNotDvd v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := hR3 h1
  have hPr : IsPrimrecBoundedIndex v (o.pr x) 𝔱 δ' := diagonalTorsion_three_of_mul hS2.bounded_equiv_of_indep_specialization
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hPr.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (hBaseInput T m v.V p hgd x).1 hPoint
  obtain ⟨s, Φ, hsSpec, -⟩ := hb δ x I τ hPr rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, hsSpec⟩, ?_⟩⟩
  · intro M' A hM' hMA hFinal
    obtain ⟨A', hA', hAPrimeLe, -⟩ := hExtend M' 0 hM'
    refine hAdvice T m v.V p hgd A A' hAPrimeLe (he M' 0 A' hM' hA') (fun g hg => ?_) hMA
    obtain ⟨γ, hγ, hGamma⟩ := (hA' g).1 hg
    exact hFinal g γ (principalCongruence_mul_le 3 M' hγ.1) hGamma
  · intro d g hd hgMem
    exact (hkp hHeightBound d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g hgMem g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := hHeightBound d _ _ hdk ((hInt y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (hInt (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl hPoint⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, eqv_pow_succ_of_eqv hq⟩
    rw [pow_succ]
    exact projHeight_mul_degree hj hr.pos

end PureShimura2.Lattice3
