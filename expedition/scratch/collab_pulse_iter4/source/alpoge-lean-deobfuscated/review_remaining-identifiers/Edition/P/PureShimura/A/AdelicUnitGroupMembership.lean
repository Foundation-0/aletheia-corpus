/- Reading edition
Studies membership of adelic matrices in preimages of identity components, density bounds,
supported lifts at single primes, generator sets and rational automorphisms acting on
charts.
-/

import P.PureShimura.U.UltrametricUnipotentNeighbourhood
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.I.IsogenyCollisionStatements
import P.PureShimura.F.FrobeniusValuationsOnComplexNumbers
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (harm)
open Lie (isAutomorphismMatrix)
open Transfer4 (logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open E.Estimates31 (adCentralizer mem_centralizer_iff3)
variable {D : Datum2} {p d M N : ℕ} {α : SquareMatrix D.n ℚ} {a b k τ τ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {q q' : PrimesAwayFromP p} {r : ℝ}

def TorsionCongruenceHypothesis : Prop := forAllLargePrimeData fun {D _ p _} _ _ => hasCoprimePPowerFactorization D p

theorem hom_inv (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨harm.inv2 h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.basis_change_bijective_surjective ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((rational_action_mul _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, rational_action_one])) m'⟩
theorem density_ad_single (h : densityProperty q r a) (hrZeroCond : 0 ≤ r) (i) : densityProperty q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hrZeroCond fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem bound_of_mul_eq_one (h : densityProperty q r (a - 1)) (hrZeroCond : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : densityProperty q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (one_entries_norm_le_one.mono (le_max_left _ _)).add ((densityProperty.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) hrZeroCond).neg2.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem congr_smul_zero_iff (h : 0 < N) : congruentModAwayFromP 1 ((N : HasBoundedProjectiveCoords p) • a) 0 ↔ ∀ q, densityProperty q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  congruent_one_zero_iff.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (pos_self_pairing q h), ← norm_mul]; rfl)
theorem congruentMod_of_sameValueAt (hp : p.Prime) {A B : SquareMatrix D.n ℤ} (h : sameValueAt M A B) : congruentModAwayFromP M (auxWidth p (queryKey A)) (auxWidth p (queryKey B)) := by
  choose Z hDataZ using h
  exact congruentMod_of_eqv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
    simpa [queryKey] using this⟩
theorem valuation_lt_one_iff7 (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.hMemIff14]
theorem hTransfer5 (e : Loc p) : e.w.IsThetaFrobCongruent e.v.σ := fun x m => (valuation_lt_one_iff7 e _).1 ((e.v.fr x).2 ((e.hMemIff14 x).1 m))

def ψ (q : PrimesAwayFromP p) : HasBoundedProjectiveCoords p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def localPreimage (q : PrimesAwayFromP p) : Submonoid (SquareMatrix D.n (HasBoundedProjectiveCoords p)) := (U D.L _).comap (ψ q).mapMatrix
theorem mem_localPreimage_iff : auxWidth p α ∈ localPreimage D q ↔ ratMatrixToComplex α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.CompletionExtension.nonempty_ringEquiv_complex q.1.1
  have e : (ψ q).mapMatrix (auxWidth p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [localPreimage, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (unipotent_map ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (unipotent_map ι.toRingHom h)⟩
theorem mem_of_mul_mem_right (h : b ∈ localPreimage D q) (h' : a * b ∈ localPreimage D q) : a ∈ localPreimage D q := mem_unipotent_of_mul_mem h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem ratIndicator (q : PrimesAwayFromP p) : ∃ χ : HasBoundedProjectiveCoords p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ localPreimage D q :=
  let ⟨ι⟩ := E.CompletionExtension.nonempty_ringEquiv_complex q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (unipotent_map ι.toRingHom h)⟩
theorem stepIndex (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) {C : D.ThetaFamilyData} (g : DominatesLogIterates D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : PrimesAwayFromP p),
    (∀ a, isAutomorphismMatrix D.L a → a ^ N ∈ localPreimage D q) ∧ ∃ cl : SquareMatrix D.n (HasBoundedProjectiveCoords p) → Fin N, ∀ a b, isAutomorphismMatrix D.L a → isAutomorphismMatrix D.L b → cl a = cl b → a * b⁻¹ ∈ localPreimage D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.model_bound_of_growth_and_coordinates
  rw [← hP] at e
  obtain ⟨N, hPos13, h1, cl, h2⟩ := hkLe3 _ _ _ σ
  refine ⟨N, hPos13, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := ratIndicator (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : SquareMatrix D.n (HasBoundedProjectiveCoords p) →+* SquareMatrix D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(powAct P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, isAutomorphismMatrix D.L a → isAutomorphismMatrix g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (isHom_intMatrixToReal χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ FiniteGrowthAlgebra.G g.H₀ ⊤ ⊤ → a ∈ localPreimage D q := fun a h => let ⟨_, m, k⟩ := intertwine_unipotent_of_section P.mul_inv e (G_le_U coordStepRel_spec σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def SupportedAtPlace (q : PrimesAwayFromP p) (u : SquareMatrix D.n ℚ_[q.1.1]) (τ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem map_eval_one (q : PrimesAwayFromP p) : (1 : SquareMatrix D.n (HasBoundedProjectiveCoords p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem map_eval_mul (q : PrimesAwayFromP p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem SupportedAtPlace.mul {u u'} (h : SupportedAtPlace q u τ) (h' : SupportedAtPlace q u' τ') : SupportedAtPlace q (u * u') (τ * τ') :=
  ⟨by rw [map_eval_mul, h.1, h'.1], fun q' n => by rw [map_eval_mul, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem exists_supported_lift (u : SquareMatrix D.n ℚ_[q.1.1]) : ∃ τ, SupportedAtPlace q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : SquareMatrix D.n (HasBoundedProjectiveCoords p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (map_eval_one q')⟩
theorem density_sub_one_of_trivial (h : τ.map (· q) = 1) (hrZeroCond : 0 ≤ r) : densityProperty q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (map_eval_one q).symm) i j))).trans_le hrZeroCond

variable [Fact p.Prime]
theorem pow_mem7 (h : a ∈ LinearGroup D p) (j : ℕ) : a ^ j ∈ LinearGroup D p := by
  induction j with
  | zero => rw [pow_zero]; exact mem_gen_of_mem_closure one_mem6
  | succ j ih => rw [pow_succ]; exact gen_mul_mem ih h
theorem automorphism_acts_on_chart (hkLe3 : Wiring2) {C : D.ThetaFamilyData} (e : Environment D C p) (h : ratMatrixToComplex α ∈ U D.L ℂ) {c : normProduct.GaussianRayAgreement e.w C e.s M} {x y E} (on : c.On2 x y E) :
    ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E := by
  have g2 : U e.s.L ℂ ≤ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := e.hH.2.1 ▸ U_le_G2 hkLe3 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) (e.hH.2.1 ▸ e.hH.1.killingMatrix2) f1 f2
  exact (intertwine_unipotent_of_section s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem exists_frobenius_conjugate_point {C : D.ThetaFamilyData} (e : Environment D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.GaloisCompatibleData e.v.σ y y' u ∧
    Siegel2.NonzeroScalarProportional (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.exists_iterated_contraction.fix _ (.inl (hTransfer5 e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem isAutomorphism_of_mem_generators (h : a ∈ LinearGroup D p) : isAutomorphismMatrix D.L a := by
  refine ⟨⟨⟨a, _, gen_mul_inv h3 h, gen_inv_mul h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine harm.mul (isHom_intMatrixToReal (diagonalRatCastHom p) h1.2.1.1) (homogeneous_trans fun i => eq_of_congruent_all_levels fact_prime h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := congruentMod_iff_entry_bounds.1 e q
  have a1 := e.symm.computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (entry_bound_one_of_mem_closure h2) (density_ad_single one_entries_norm_le_one one_pos.le i)
  have a2 := density_ad_single e (norm_nonneg _) i
  rw [one_mulVec, show auxWidth p (castMap2 γ) * _ = _ from isHom_intMatrixToReal (diagonalRatCastHom p) (height_of_mem_congruence g).2.1.1 _] at a1
  rw [sub_mulVec, L.ad_sub] at a2
  exact a1.trans (a2.computable_nat_mul e (norm_nonneg _) (density_ad_single (entry_bound_one_castInt γ) one_pos.le i) (entry_bound_one_of_mem_closure h2))
theorem mem_generators_of_approx (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ congruentModAwayFromP M (τ' * auxWidth p α) 1 ∧
    ∀ q, densityProperty q 1 (auxWidth p α⁻¹ * τ)) : τ ∈ LinearGroup D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : SquareMatrix D.n (HasBoundedProjectiveCoords p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, auxWidth p α₀⁻¹ * τ, a1, by rw [← mul_assoc, padic_mul_inv_of_admissible a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, b1, b2, hFinalCondition⟩ := h (3 * M) (by positivity)
  have t : ∀ q : PrimesAwayFromP p, densityProperty q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (auxWidth p (α₀⁻¹ * α) - auxWidth p α₀⁻¹ * τ) := fun q => by
    have := (entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 b2 q) (norm_nonneg _) (a3 q) one_entries_norm_le_one
    rwa [e, mul_one, ← adelic_map_mul] at this
  have k := isogeny_trans (admissible_inv a1) b1
  obtain ⟨γ, g, e'⟩ := exists_congruence_of_height k (c₀.mul_left c₁) three_pos (finiteness_branch_of_auxiliary_results h3) ⟨mem_gen_of_admissible k, congruentMod_iff_entry_bounds.2 fun q => ((t q).mono
    (norm_natCast_le_of_dvd q (dvd_mul_right _ _))).trans (entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 a2 q) (norm_nonneg _) ((e _ _).trans (padic_inv_mul_of_admissible a1)) (mul_one 1) (a3 q) one_entries_norm_le_one),
    congruent_one_zero_iff.2 fun q => by
      rw [adelic_map_mul, Matrix.mul_inv_rev, padic_inv_eq_of_admissible b1, inv_eq_left_inv (padic_mul_inv_of_admissible a1), ← e]
      exact (hFinalCondition q).densityOne_mul ((congruentMod_iff_entry_bounds.1 a2 q).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one)⟩
  exact ⟨γ, g, congruentMod_iff_entry_bounds.2 fun q => e' ▸ (t q).mono (norm_natCast_le_of_dvd q (dvd_mul_left _ _))⟩
theorem exists_generator_lift (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hModelBound7 : E.SourceSlot D) {u : SquareMatrix D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ LinearGroup D p, SupportedAtPlace q u τ := by
  refine unipotent_induction2 (P := fun u => ∃ τ ∈ LinearGroup D p, SupportedAtPlace q u τ) ⟨1, mem_gen_of_mem_closure one_mem6, map_eval_one q, fun q' _ => map_eval_one q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, gen_mul_mem a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := exists_supported_lift (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := exists_supported_lift (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := eq_of_congruent_all_levels fact_prime h3 fun M _ => congruentMod_iff_entry_bounds.2 fun q' => density_sub_one_of_trivial (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, hBPos, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, mem_generators_of_approx h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := exists_coprime_same_norm q.1.2 m
  have o := pos_self_pairing q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', hAPairCondition, hAPairRelation⟩, hAlphaCondition⟩, a7⟩ := approximate_nilpotent_ad_exp D q.1.1 M' Z hModelBound7 m' c' z _ (div_pos o hBPos)
  have k := absoluteHeight_iff.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, hom_inv a1 a3, ⟨A, hAPairCondition⟩, A', hAPairRelation⟩
  have s : densityProperty q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * auxWidth p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ hBPos.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact densityProperty.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) hBPos.le (div_pos o hBPos).le
  refine ⟨_, α, wittAdditionPullback fact_prime q j, k, congruentMod_iff_entry_bounds.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (norm_natCast_le_of_dvd q (dvd_mul_right _ _))
  · have := (density_sub_one_of_trivial (t'.2 q' c) (norm_nonneg _)).computable_nat_mul (b := auxWidth p α) (b' := auxWidth p 1) (fun i j => (congruentMod_of_eqv q.1.2 hAlphaCondition i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((density_sub_one_of_trivial (t'.2 q' c) le_rfl).entry_bound_one_of_close one_pos.le one_entries_norm_le_one)
      (by rw [adelic_map_one]; exact one_entries_norm_le_one)
    rwa [adelic_map_one, mul_one] at this
  · exact c ▸ bound_of_mul_eq_one s o.le ((norm_natCast_le_of_dvd q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, padic_inv_mul_of_admissible k])
  · exact ((entry_bound_of_admissible (admissible_inv k)).mono (by
      rw [Nat.cast_pow, norm_pow, hNormLeR q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).densityOne_mul
      ((density_sub_one_of_trivial (t.2 q' c) le_rfl).entry_bound_one_of_close one_pos.le one_entries_norm_le_one)
theorem exists_congruence_lift2 {C : D.ThetaFamilyData} (e : Environment D C p) {y y' u} (h : C.GaloisCompatibleData e.v.σ y y' u) : ∃ u' ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit u u' := by
  obtain ⟨u', l⟩ := ultralimitFiltration fact_prime (fun M => auxWidth p (queryKey (u M))) fun M M' m _ d => congruentMod_of_sameValueAt fact_prime ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.exists_iterated_contraction.bounded_equiv_of_indep_specialization
  have k := padic_mem_levelSet_of_pPower d1 d2
  have : u' * (auxWidth p e.δ)⁻¹ ∈ approxClosure D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.hundred_le_lam.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.exists_iterated_contraction.hLiftCongr.1 _ _ _ (hTransfer5 e.toLoc) a1 M 0 c
    refine ⟨γ, g, congruentMod_iff_entry_bounds.2 fun q => ?_⟩
    have := ((((congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv fact_prime b) q).trans (congruentMod_iff_entry_bounds.1 (congruentMod_of_sameValueAt fact_prime a2) q)).trans (congruentMod_iff_entry_bounds.1 (l _ (by positivity)
      ((finiteness_branch_of_auxiliary_results h3).mul_left c)) q)).mono (norm_natCast_le_of_dvd q (dvd_mul_left M 3))).mul (congruent_one_zero_iff.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, adelic_map_mul, mul_assoc, gen_mul_inv h3 k.1, mul_one] at this
  have m := levelSet_mul_mem (levelSet_three_of_mem_closure h3 this) k
  rw [mul_assoc, gen_inv_mul h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem exists_homogeneous_form2 : PrimeSubsetSelection := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g), fun M m _ => congruentMod_of_sameValueAt fact_prime (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := exists_frobenius_conjugate_point e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, b1, b2⟩ := exists_congruence_lift2 h3 e m
    refine ⟨a * b, levelSet_mul_mem a1 b1, fun M m c => congruentMod_iff_entry_bounds.2 fun q => densityProperty.trans ?_ ((congruentMod_iff_entry_bounds.1 (a2 M m c) q).computable_nat_mul
      (congruentMod_iff_entry_bounds.1 (b2 M m c) q) (norm_nonneg _) (int_matrix_entries_norm_le_one _) (entry_bound_one_of_mem_levelSet b1))⟩
    have := (congruentMod_iff_entry_bounds.1 (congruentMod_of_sameValueAt fact_prime (L.sameValueAt_mul (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, castIntMatrix_mul, adelic_map_mul] at this⟩

variable (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction)
include hAlgebra2 coordStepRel_spec
theorem mem_preimage_of_close (h : a ∈ LinearGroup D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : densityProperty q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ localPreimage D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine controlled_approx_of_same_point hAlgebra2 coordStepRel_spec (L.killing_det_ne_zero D.mem) (isAutomorphism_map (ψ q) (isAutomorphism_of_mem_generators h3 h)) (pow_nonneg (pos_self_pairing q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (pos_self_pairing q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (hNormLeR t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem mem_local_of_mem_levelSet (h : k ∈ levelCongruenceSet D p 3) : k ∈ localPreimage D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  mem_preimage_of_close h3 hAlgebra2 coordStepRel_spec h.1 (j := 1) one_lt_two (by rw [pow_one]; exact congruentMod_iff_entry_bounds.1 h.2.1 _)
theorem mem_preimage_of_deep_level (h : k ∈ approxClosure D p) : k ∈ localPreimage D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (wittAdditionPullback fact_prime q 2)
  have := mul_mem (mem_localPreimage_iff.2 (mem_localPreimage_iff.1 (mem_local_of_mem_levelSet h3 hAlgebra2 coordStepRel_spec (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g))))) (mem_preimage_of_close h3 hAlgebra2 coordStepRel_spec (q := q) (j := 2)
    (gen_mul_mem (mem_gen_of_admissible (admissible_inv (height_of_mem_congruence g))) (mem_gen_of_mem_closure h)) (by have := q.1.2.two_le; omega) (by
      rw [← padic_inv_mul_of_admissible (height_of_mem_congruence g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, castGL_inv, ← one_mul ‖_‖]
      exact (entry_bound_one_castInt _).mul (congruentMod_iff_entry_bounds.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, padic_mul_inv_of_admissible (height_of_mem_congruence g), one_mul] at this
theorem mem_preimage_of_level_three (h : k ∈ levelCongruenceSet D p 3) : k ∈ localPreimage D q := by
  have := mem_local_of_mem_levelSet h3 hAlgebra2 coordStepRel_spec h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_localPreimage_iff.2 (mem_localPreimage_iff.1 (mem_of_mul_mem_right (mem_preimage_of_deep_level h3 hAlgebra2 coordStepRel_spec h2) this))) (mem_preimage_of_deep_level h3 hAlgebra2 coordStepRel_spec h2)
theorem mem_rational_iff_generators_preimage (hkLe3 : Wiring2) (hModelBound7 : E.SourceSlot D) {C : D.ThetaFamilyData} (e : Environment D C p) (q : PrimesAwayFromP p) : a ∈ e.hImageMem4 ↔ a ∈ LinearGroup D p ∧ a ∈ localPreimage D q := by
  have hk : (killingMatrix2 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.killingMatrix2
  have g1 : FiniteGrowthAlgebra.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ G_le_U coordStepRel_spec e.hH.1
  constructor
  · rintro ⟨d, α, k, k1_2, a1, rfl, h⟩
    refine ⟨gen_mul_mem (mem_gen_of_admissible a1) k1_2.1, mul_mem (mem_localPreimage_iff.2 ?_) (mem_preimage_of_level_three h3 hAlgebra2 coordStepRel_spec k1_2)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
    obtain ⟨c, m, x, E, on⟩ := e.approxData.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, hFrameCondition, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, hAdConjugation⟩ := exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) hk f1 f2
    have hAdIntertwine : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [hAdConjugation, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := intertwine_unipotent (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (hAdConjugation x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwine_pow2 (hAdIntertwine x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, hAdIntertwine x⟩) (g1 m')
    have c1 : S * E ∈ adCentralizer D.L ℂ := mem_centralizer_iff3.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact mem_U_of_idempotent hModelBound7 (projMat := 1 - S * E) (fun x => (hFrameCondition _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, commute_unipotent_of_mem c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, k1_2⟩, h⟩
    exact ⟨d, α, k, levelSet_three_of_mem_closure h3 k1_2, a1, rfl, fun _ _ _ _ _ => automorphism_acts_on_chart hkLe3 e (mem_localPreimage_iff.1 (mem_of_mul_mem_right (mem_preimage_of_deep_level h3 hAlgebra2 coordStepRel_spec k1_2) h))⟩
omit h3

theorem rational_acts_on_charts (hkLe3 : Wiring2) : forAllLargePrimeData fun {D _ p _} e _ => ∀ d α, IsBoundedIsogeny D D d α → auxWidth p α ∈ levelCongruenceSet D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.On2 x y E →
    ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => automorphism_acts_on_chart hkLe3 e (mem_localPreimage_iff.1 (mem_local_of_mem_levelSet h3 hAlgebra2 coordStepRel_spec m))⟩

theorem inner_frame_apply_eq_matrix_sum (hkLe3 : Wiring2) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : BoundedThetaSetupExists := fun D _ g s => by
  obtain ⟨N, hPos13, h⟩ := stepIndex coordStepRel_spec hkLe3 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => mem_rational_iff_generators_preimage (a := a) h3 hAlgebra2 coordStepRel_spec hkLe3 (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨isAutomorphism_of_mem_generators h3 m, (k (exists_uniform_period_probe p).some _).2 ⟨pow_mem7 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (isAutomorphism_of_mem_generators h3 m)) 3⟩⟩⟩

theorem group_compatibility_of_lifts (hkLe3 : Wiring2) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (torus_scaling_assembly : TorsionCongruenceHypothesis) : compatibleLevelsExist := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := coordStepRel_spec _ D.L (L.killing_det_ne_zero D.mem)
  obtain ⟨c', -, torus_scaling_assembly⟩ := torus_scaling_assembly D C g s
  have hModelBound7 := (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => mem_rational_iff_generators_preimage (a := a) h3 hAlgebra2 coordStepRel_spec hkLe3 hModelBound7 e q
  obtain ⟨q⟩ := exists_uniform_period_probe p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_congruence_lift2 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨mem_gen_of_mem_closure one_mem6, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m).1, (gen_mul_inv_and_inv_mem h3 m).2, fun _ => gen_mul_mem m⟩⟩
    · simp only [gi q]
      exact ⟨⟨mem_gen_of_mem_closure one_mem6, one_mem _⟩, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m.1).1, ⟨(gen_mul_inv_and_inv_mem h3 m.1).2, mem_of_mul_mem_right m.2 (by
        rw [gen_inv_mul h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨gen_mul_mem m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_mem_levelSet, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m.1).1, levelSet_inv_mem h3 m, fun _ => levelSet_mul_mem m⟩⟩
  · have u := (isAutomorphism_of_mem_generators h3 m).1
    obtain ⟨d, α, k, a1, rfl, k1_2⟩ := m
    refine ⟨d, a1.1, u, (congr_smul_zero_iff a1.1).2 fun q => ?_, (congr_smul_zero_iff a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (entry_bound_of_admissible a1).mul (entry_bound_one_of_mem_closure k1_2) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, padic_inv_eq_of_admissible a1]
      simpa only [one_mul] using (congruent_one_zero_iff.1 (levelSet_three_of_mem_closure h3 k1_2).2.2 q).mul (entry_bound_of_admissible (admissible_inv a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := binaryEquiv h3 (torus_scaling_assembly p e eg (by omega)) m
    exact ⟨d, _, a1, admissible_inv a2, by rwa [inv_eq_left_inv (padic_mul_inv_of_admissible a2)]⟩
  · obtain ⟨u, u1, huApprox⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := exists_generator_lift h3 approximate_nilpotent_ad_exp hModelBound7 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, unipotent_map (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [huApprox x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end PureShimura2.LatticeModel.B
