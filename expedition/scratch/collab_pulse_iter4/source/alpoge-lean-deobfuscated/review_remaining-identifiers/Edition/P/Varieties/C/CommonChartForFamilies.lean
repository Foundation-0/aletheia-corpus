/- Reading edition
Shows from the imported foundations that a finite family of derivative-controlled
projective presentations admits one common target chart z with compatible presentation
data for every member.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.V.ValuationDenominatorClearing
import P.Varieties.A.AffineChartCoordinateRings
import P.Varieties.P.ProjectiveRatioIntegrality

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2
open Filter hiding map

namespace ProjectiveVarieties2.B

theorem common_chart_for_family : ImportedFoundations → reembeddingExists := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p hBase τ δ y A η D ω _ _ g N d H _ G x hValAlgIff
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨R, ⟨ε⟩⟩ := Finite.exists_equiv_fin (H × Fin r)
  obtain ⟨N', z, hz⟩ := o.resolve N R E L (fun s => x (ε.symm s).1 (ε.symm s).2) g.fg fun s => ((hValAlgIff _).on _).1
  have tr : Algebra.trdeg E L = (r * n : ℕ) := by
    rw [← g.basis.cardinalMk_eq_trdeg]
    simp
  obtain ⟨d', q', G', weightedColumnBlocks, hSpec⟩ := o.localData4 N' (r * n) E L z tr fun c => ⟨(hz c).1, (hz c).2.1, (hz c).2.2.1⟩
  have ex : ∀ (c : H × Fin (N' + 1)) i, ∃ l, x c.1 i l ≠ 0 ∧ ∀ j, x c.1 i j / x c.1 i l ∈ affineChartAlgebra E z c.2 := fun c i => by
    simpa only [Equiv.symm_apply_apply] using (hz c.2).2.2.2 (ε (c.1, i))
  choose l hLNeZero4 hl using ex
  choose e₀ TranscendenceBasisWithDualDerivations hF hχ using fun c => AffineChartCoordinates.exists_chart_specialization_hom (gen G') z (fun f k h => (hSpec.2 f k h).2) c (hz c).1 (affineChartAlgebra E z c) rfl
  obtain ⟨x', hx'⟩ : ∃ x' : H × Fin (N' + 1) → Fin r → Fin N → L, ∀ c i, x' c i = (x c.1 i (l c i))⁻¹ • x c.1 i := ⟨_, fun _ _ => rfl⟩
  have hNormalized : ∀ c i j, x' c i j = x c.1 i j / x c.1 i (l c i) := fun c i j => by
    rw [hx', Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have x1 : ∀ c i, x' c i (l c i) = 1 := fun c i => (hNormalized _ _ _).trans (div_self (hLNeZero4 c i))
  have hMemChart : ∀ c i j, x' c i j ∈ affineChartAlgebra E z c.2 := fun c i j => (hNormalized c i j).symm ▸ hl c i j
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ∀ c : H × Fin (N' + 1), Fin r → Fin N → affineChartAlgebra E z c.2, ∀ c i, (fun j => (ξ c i j : L)) = x' c i :=
    ⟨fun c i j => ⟨_, hMemChart c i j⟩, fun _ _ => rfl⟩
  have hAevalCoe : ∀ c i (f : Poly2 N E), ((aeval (ξ c i) f : affineChartAlgebra E z c.2) : L) = aeval (x' c i) f := fun c i f => by
    rw [AffineChartCoordinates.coe_aeval_subalgebra2, hξ]
  obtain ⟨M, hM⟩ : ∃ M : ∀ c : H × Fin (N' + 1), (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N) → affineChartAlgebra E z c.2,
    ∀ c s, M c s = ∏ i, aeval (ξ c i) (jacobianMinor (G c.1) (s.1 i) (s.2 i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : H × Fin (N' + 1) → (Fin r → Fin n → Fin N) → L, ∀ c S,
    Δ c S = (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (x' c v.1 (S v.1 v.2))).det := ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, c, S, ne, all⟩ := AffineChartCoordinates.exists_finite_enumeration fun (c : H × Fin (N' + 1))
    (S : (Fin r → Fin n → Fin N) × (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N)) =>
      (∀ i j, j ∈ Set.range (S.2.2 i) ↔ j ≠ l c i ∧ j ∉ Set.range (S.1 i)) ∧ M c S.2 ≠ 0
  have M0 : ∀ β, (M (c β) (S β).2 : L) ≠ 0 := fun β h => (ne β).2 (Subtype.ext h)
  have le : ∀ β (O : ValuationSubring L), (∀ s : affineChartAlgebra E z (c β).2, (s : L) ∈ O) → O.valuation (M (c β) (S β).2 : L) = 1 →
      O.valuation ω ≤ O.valuation (Δ (c β) (S β).1) := fun β O a b => by
    rw [hM, SubmonoidClass.coe_finsetProd, map_prod, Finset.prod_eq_one_iff_of_le_one fun i _ => (O.valuation_le_one_iff _).2 (a _)] at b
    have := (hValAlgIff (c β).1).int O (fun s => a (algebraMap E _ s)) (l (c β)) (S β).1 (S β).2.1 (S β).2.2 fun i =>
      ⟨(ne β).1 i, hLNeZero4 _ i, fun j => a ⟨_, hl _ i j⟩, by rw [← hx', ← aeval_def, ← hAevalCoe]; exact b i (Finset.mem_univ i)⟩
    simpa only [pow_one, hΔ, hNormalized] using this
  have hDeltaNe : ∀ β, Δ (c β) (S β).1 ≠ 0 := fun β => (Valuation.pos_iff _).1
    (((Valuation.pos_iff _).2 g.ne).trans_le (le β ⊤ (fun _ => ValuationSubring.mem_top _) (valData.top (M0 β))))
  have mU : ∀ β, ∃ j : ℕ, ω / Δ (c β) (S β).1 * (M (c β) (S β).2 ^ j : affineChartAlgebra E z (c β).2) ∈ affineChartAlgebra E z (c β).2 := fun β => by
    have := (hz (c β).2).2.1
    have := (hz (c β).2).2.2.1
    have := o.baseData4 E (affineChartAlgebra E z (c β).2)
    obtain ⟨j, s, e⟩ := valData.exists_pow_mul_mem_of_valuations (L := L) (t := ω / Δ (c β) (S β).1) (ne β).2 fun O a b => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le β O a b) zero_le)
    rw [← map_pow] at e
    exact ⟨j, (congrArg (· ∈ affineChartAlgebra E z (c β).2) e).mp s.2⟩
  choose j mU using mU
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ∀ β, affineChartAlgebra E z (c β).2, ∀ β, M (c β) (S β).2 ^ j β = Γ β := ⟨_, fun _ => rfl⟩
  simp only [hΓ] at mU
  have hGammaNe : ∀ β, (Γ β : L) ≠ 0 := fun β h => pow_ne_zero _ (ne β).2 ((hΓ β).trans (Subtype.ext h))
  obtain ⟨e', e0, he⟩ : ∃ e' : ℕ, 0 < e' ∧ ∀ β, e₀ (c β).2 (Γ β) ≤ e' ∧ e₀ (c β).2 (ω / Δ (c β) (S β).1 * Γ β) ≤ e' ∧
      ∀ i j, e₀ (c β).2 (x' (c β) i j * Γ β) ≤ e' :=
    ((eventually_gt_atTop 0).and (eventually_all.2 fun β => (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop _)))).exists
  obtain ⟨F, hFDiag, hFOff⟩ : ∃ F : H → Fin q → L → Poly2 (N' + 1) E, (∀ β t, F (c β).1 β t = TranscendenceBasisWithDualDerivations (c β).2 t e') ∧ ∀ h β t, (c β).1 ≠ h → F h β t = 0 :=
    ⟨fun h β t => if (c β).1 = h then TranscendenceBasisWithDualDerivations (c β).2 t e' else 0, fun _ _ => ite_eq_left rfl, fun _ _ _ h => ite_eq_right h⟩
  have hFHomog : ∀ h β, ∀ t ∈ affineChartAlgebra E z (c β).2, e₀ (c β).2 t ≤ e' → (F h β t).IsHomogeneous e' := fun h β t a b => by
    by_cases u : (c β).1 = h
    · rw [← u, hFDiag]
      exact (hF _ t a e' b).1
    · rw [hFOff h β t u]
      exact isHomogeneous_zero _ _ _
  have hRatioEval : ∀ β (t : L), t * Γ β ∈ affineChartAlgebra E z (c β).2 → e₀ (c β).2 (t * Γ β) ≤ e' → aeval z (F (c β).1 β (t * Γ β)) / aeval z (F (c β).1 β (Γ β)) = t :=
    fun β t a b => by
      rw [hFDiag, hFDiag, (hF _ _ a e' b).2, (hF _ _ (Γ β).2 e' (he β).1).2, mul_left_comm, mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hz _).1) (hGammaNe β))]
  have := (hz 0).2.1
  refine ⟨N' + 1, d', q, e', q', fun β => l (c β), fun β => (S β).1, G',
    fun h => ⟨fun β => F h β (Γ β), fun β => F h β (ω / Δ (c β) (S β).1 * Γ β), fun β i j => F h β (x' (c β) i j * Γ β)⟩, z, fun h =>
    ⟨weightedColumnBlocks, hSpec, AffineChartCoordinates.top z 0 (affineChartAlgebra E z 0) rfl, e0, fun β => ⟨hFHomog h β _ (Γ β).2 (he β).1, hFHomog h β _ (mU β) (he β).2.1, fun i =>
      ⟨congrArg (F h β) ((congrArg (· * (Γ β : L)) (x1 (c β) i)).trans (one_mul _)), fun j => hFHomog h β _ (mul_mem (hMemChart _ i j) (Γ β).2) ((he β).2.2 i j)⟩⟩,
      fun K _ φ w hw => ?_, fun β u => ?_⟩⟩
  · obtain ⟨b, hb⟩ : ∃ b : Fin (N' + 1), w b ≠ 0 := Function.ne_iff.1 hw.1
    obtain ⟨c', rfl, rfl⟩ : ∃ c' : H × Fin (N' + 1), c'.1 = h ∧ c'.2 = b := ⟨(h, b), rfl, rfl⟩
    obtain ⟨χ, hChiSpec, hChiProp⟩ := hχ c'.2 K φ w hw hb
    obtain ⟨hom, -, e, γ, can⟩ := (hValAlgIff c'.1).weightedColumnBlocks
    have ev : ∀ i (f : Poly2 N E), χ (aeval (ξ c' i) f) = eval₂ φ (fun j => χ (ξ c' i j)) f := fun i f => by
      rw [aeval_def, eval₂_comp_left, show χ.comp (algebraMap E _) = φ from RingHom.ext hChiSpec]
      rfl
    have one : ∀ i, χ (ξ c' i (l c' i)) = 1 := fun i => by
      rw [show ξ c' i (l c' i) = 1 from Subtype.ext ((congrFun (hξ c' i) _).trans (x1 c' i)), map_one]
    have zero : ∀ i j, eval₂ φ (fun j => χ (ξ c' i j)) (G c'.1 j) = 0 := fun i j => by
      have : aeval (x' c' i) (G c'.1 j) = 0 := by
        rw [hx', aeval_def, ProjectiveVarieties2.LocalReduction3.eval_smul_of_isHomogeneous20 _ _ _ (hom j), ((hValAlgIff c'.1).on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
      rw [← ev, show aeval (ξ c' i) (G c'.1 j) = 0 from Subtype.ext ((hAevalCoe c' i _).trans this), map_zero]
    choose S' ι κ _ hS' cp using fun i => o.patchData N n 0 0 e d E K J φ (G c'.1) γ (l c' i) (fun j => χ (ξ c' i j)) hom can (one i) (zero i)
    have hChiNe : χ (M c' (S', ι, κ).2) ≠ 0 := by
      rw [hM, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (ev i _).trans_ne (hS' i).ne_zero
    obtain ⟨β, rfl, v⟩ := all c' (S', ι, κ) ⟨cp, fun h => hChiNe (by rw [h, map_zero])⟩
    rw [← v] at hChiNe
    refine ⟨β, ((congrArg (eval₂ φ w) (hFDiag β _)).trans (hChiProp (Γ β) e' (he β).1)).trans_ne (mul_ne_zero (pow_ne_zero _ hb) ?_)⟩
    rw [← hΓ, map_pow]
    exact pow_ne_zero _ hChiNe
  · obtain rfl : (c β).1 = h := by_contra fun a => u (hFOff h β _ a)
    have pt := fun i j => hRatioEval β (x' (c β) i j) (mul_mem (hMemChart _ i j) (Γ β).2) ((he β).2.2 i j)
    refine ⟨((congrArg (aeval z) (hFDiag β _)).trans (hF _ _ (Γ β).2 e' (he β).1).2).trans_ne (mul_ne_zero (pow_ne_zero _ (hz _).1) (hGammaNe β)),
      fun i => (_root_.funext (pt i)).trans (hx' _ _), Eq.trans ?_ (div_mul_cancel₀ ω (hDeltaNe β))⟩
    refine congrArg₂ (· * ·) (hRatioEval β _ (mU β) (he β).2.1) (Eq.trans (congrArg Matrix.det (Matrix.ext fun u v => ?_)) (hΔ (c β) (S β).1).symm)
    exact congrArg (D (.inr u)) (pt v.1 _)

end ProjectiveVarieties2.B
