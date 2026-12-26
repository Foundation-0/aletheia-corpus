/- Reading edition
Uses étale separation to produce unit pairings distinguishing chart points, and rewrites
conjugation relations for invertible matrices acting on rational transformation data.
-/

import P.PureShimura.B.BasepointChartAndTranslationFactors
import P.PureShimura.S.SaturationAndCongruencesModPPowers

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K LatticeModel.X GaloisTorusUnits IsLocalRing
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open FiniteGrowthAlgebra (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : degreeFactor2 p W m} {H : Transfer4.WeightedLieData n l}
theorem exists_lift_preserving_divisibility (w : IsPadicHenselRing p W) (auxInput5 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (el : liftingProperty) {π} (a : harm U V π) (bounds_pull : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.coefficientSpace)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.coefficientSpace, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((pIdeal p W).comap y) (⨅ z ∈ 𝒪, (pIdeal p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, hMaximal, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (auxInput5 p W m V w).2.2.1 𝔪 hMaximal
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((e3 p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ pIdeal p W := le (e.ge (show y (f - U.j (y f)) ∈ pIdeal p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.comp_j_eq z).trans sz) _] at this))
  exact ⟨z', (a.comp_j_eq z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem lieCenter (δ : FiniteGrowthAlgebra.SecondAuxIndex.AdmissibleRing H A) {π g : SquareMatrix n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine FiniteGrowthAlgebra.SecondAuxIndex.G_induction (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [FiniteGrowthAlgebra.SecondAuxIndex.torusElement2, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.tripleUltrafilter (FiniteGrowthAlgebra.ad_degree_commutator (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [FiniteGrowthAlgebra.degree4, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' M : ℕ} {a : LevelStructure2 e L} {c : LevelStructure2 e L'} {θ : SquareMatrix D.n ℚ}
  {y : Vec2 D.n ℝ} {E : EnvironmentMatrix e}
theorem subsystem_of_usesSteps {S} (h : normProduct.IsAdmissibleIsogeny D e.r 3 S θ) : SubmoduleModel D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((fact_prime (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.local_spec_transfer.2.2.1)).symm).pow_left j, h⟩
theorem exists_unit_pairing_separating_points (eps : EtaleDiagonalIdempotent) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.On2 x y E → a.On2 x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.approxData.fn L a ha
  obtain ⟨h, m, hmSpec⟩ := e.approxData.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ hmSpec
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' hWitness using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ pIdeal p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (span_le_comap_of_mem x (map_natCast x p ▸ p_mem_maximalIdeal e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← hWitness]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => target_matches o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def HasLevelCompatibleMatrix (ξ : a.R →+* e.w.V) (θ : SquareMatrix D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ isLatticeAutomorphism e.H ⊤ Γ ∧ ∀ x y E, a.On2 x y E → translateWitt θ y = y → IsUnit (x ω) →
  E * ratMatrixToComplex θ = (Γ.map x).map e.w.V.subtype * E
theorem conj_relation_of_gl_mul (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : SquareMatrix e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * ratMatrixToComplex θ =
    (Γ.map x).map e.w.V.subtype * E) : E * ratMatrixToComplex θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, map_inv_mul_eq_one, map_one8,
    Matrix.one_mul]
namespace FactorialHypotheses
variable (κ : FactorialHypotheses e)
include κ
theorem deep (eps : EtaleDiagonalIdempotent) (i : normProduct.inSomeLocalChart e.w 𝒞 y) {s : Set (SquareMatrix D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, SubmoduleModel D p θ ∧ translateWitt θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.On2 ξ y E ∧ ∀ θ ∈ s, HasLevelCompatibleMatrix a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.approxData.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, hMDvd, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, hEta⟩ := κ.span_bounded_elements_eq_top hMDvd ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ nonsing_inv (over_automorphism o₁)
    refine ⟨M', c', c, hc, ζ, E', hEta, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := exists_unit_pairing_separating_points eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, bounded_mul4 gi (over_automorphism o₂), fun x y E o f z => conj_relation_of_gl_mul g ?_⟩
      obtain ⟨E₂, w, w'⟩ := on_over_transport κ.monic_relation_bound three_dvd_three_mul o₂ o
      have r := on_over_trivial κ.monic_relation_bound three_dvd_three_mul o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', frame_unique_of_three_dvd κ.monic_relation_bound three_dvd_three_mul w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, bounded_mul4 gi (bounded_mul4 (map_ringHom2 b η) (over_automorphism o₁)), fun x y E o f z => conj_relation_of_gl_mul g (by
      rw [t _ _ _ (on_over_trivial κ.monic_relation_bound three_dvd_three_mul o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem auxNode {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => p_mem_maximalIdeal e.toLoc (isUnit_of_dvd_unit (p_dvd_map_of_p_dvd e.ι d) h)
end FactorialHypotheses

end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
