import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.ComparableInverse
import ZilberPink.Siegel.WeaklySpecial.WeightedComparison
import ZilberPink.Siegel.WeaklySpecial.ReducedFormSize
import ZilberPink.Siegel.WeaklySpecial.BoundedIntegralMatrices
import ZilberPink.Siegel.WeaklySpecial.ProjectorSize

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma eq_zero_of_trace_orthogonal (hL3 : L3) (hL5 : L5) {𝔩 : Lie g} {τ : Pt g}
    (hN : Nor 𝔩 τ) {W : Mat g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ rs 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have horth : ∀ Z ∈ rs 𝔩, (toR W * Z).trace = 0 := by
    intro Z hZ
    have hZ' : Z ∈ realSpan {A : Mat g ℚ | ∀ B ∈ ({W} : Set (Mat g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) hZ
    exact ((hL3 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (hL5 g 𝔩 τ hN).2.1 _ hR horth
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma exists_int_multiple (X : Mat g ℚ) : ∃ (B : Mat g ℤ) (k : ℤ), k ≠ 0 ∧ toQ B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (SymplecticIndex g × SymplecticIndex g)) (fun p => X p.1 p.2)
  choose z hz using fun p : SymplecticIndex g × SymplecticIndex g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [toQ, this, zsmul_eq_mul]

private def recovered (N : ℕ) (v : MatrixTensorSquare₂ g ℤ) : Set (Mat g ℚ) :=
  {X | ∃ (B : Mat g ℤ) (k : ℤ), k ≠ 0 ∧ toQ B = (k : ℚ) • X ∧ (N : ℚ) • toQ B = toQ (app v B)}

private lemma mem_iff_mem_recovered (hL3 : L3) (hL5 : L5) {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ)
    {N : ℕ} (hN0 : 0 < N) {v : MatrixTensorSquare₂ g ℤ}
    (hv : ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0) (X : Mat g ℚ) :
    X ∈ 𝔩 ↔ X ∈ recovered N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := exists_int_multiple X
    refine ⟨B, k, hk, hB, ?_⟩
    have hBm : toQ B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • toQ B - toQ (app v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ hBm) (hv B).1
    exact sub_eq_zero.mp (eq_zero_of_trace_orthogonal hL3 hL5 hN hW (hv B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (hv B).1
    have hne : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast hN0.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h

private lemma finite_bounded (K : ℝ) : {v : MatrixTensorSquare₂ g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v hv
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((hv p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((hv p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma finite_normalised (hL3 : L3) (hL5 : L5) (hS : ReducedIntegralTensorBound) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | Den (𝔩 : Set (Mat g ℚ)) N ∧ ∃ τ, Reduced c τ ∧ Nor 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((finite_bounded (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, Nor 𝔩 τ ∧ ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨hN0, τ, hN, hv⟩ 𝔩' ⟨-, τ', hN', hv'⟩
    ext X
    rw [mem_iff_mem_recovered hL3 hL5 hN hN0 hv, mem_iff_mem_recovered hL3 hL5 hN' hN0 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, hv⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, hv⟩

theorem finiteAlgebrasWithDenominator_holds : FiniteBoundedDenominatorAlgebras := by
  intro g c N hc
  exact finite_normalised L3_holds L5_holds (integral_projector_size_bound_of L1_holds L3_holds L5_holds S1_holds S3_holds S4_holds integral_matrices_bounded_weighted_form) g c N hc

end SiegelZilberPink
