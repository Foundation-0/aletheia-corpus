/- Reading edition
Defines matrix equation families whose vanishing characterizes graded lattice
automorphisms and their tangent deformations, proves naturality and linearity, and builds
Frobenius-compatible étale lifts p-adically level by level.
-/

import P.PureShimura.E.EtaleModPFrobeniusLiftSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {φ : A →+* A} {u : SquareMatrix n A}

open Classical in
def agreeOff (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (g : SquareMatrix n A) : SquareMatrix n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem offDiag_eq_zero_iff : agreeOff H Λ g = 0 ↔ g ∈ TaggedSlotIndex H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem agreeOff_map (f : A →+* B) : agreeOff H Λ (g.map f) = (agreeOff H Λ g).map f := Matrix.ext fun _ _ => by simp [agreeOff, apply_ite f]
theorem single_eq_comp (f : A →+* B) (i : Fin n) : (Pi.single i 1 : Vec2 n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def groupEquations (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (A : Type) [CommRing A] (g : SquareMatrix n A) : Option (Option (Fin n)) → SquareMatrix n A
  | none => agreeOff H Λ g
  | some none => gᵀ * killingMatrix2 H.L A * g - killingMatrix2 H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem automorphism_equations_map (f : A →+* B) (s) : groupEquations H Λ B (g.map f) s = (groupEquations H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact agreeOff_map f
  · rw [groupEquations, groupEquations, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, killingMatrix_map2, transpose_map]
  · rw [groupEquations, groupEquations, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, single_eq_comp f, map_mulVec_comp3, ad_map_ringHom, ad_map_ringHom]
theorem automorphism_equations_zero_iff (γ : IsGoodRing H A) : (∀ s, groupEquations H Λ A g s = 0) ↔ isLatticeAutomorphism H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, FiniteGrowthAlgebra.homogeneous_trans fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    mem_subfamily_iff.1 (offDiag_eq_zero_iff.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.killingMatrix2
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [offDiag_eq_zero_iff.2 (mem_subfamily_iff.2 a.2), sub_eq_zero.2 (L.harm.killingMatrix2 a.1.2 (mul_nonsing_inv _ (bounded_det2 a))), sub_eq_zero.2 (a.1.2 _)]
def lieEquations (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (A : Type) [CommRing A] (g : SquareMatrix n A) : Option (Fin n) → SquareMatrix n A
  | none => agreeOff H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem tangent_equations_map (f : A →+* B) (s) : lieEquations H Λ B (g.map f) s = (lieEquations H Λ A g s).map f := by
  rcases s with _ | i
  · exact agreeOff_map f
  · rw [lieEquations, lieEquations, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, single_eq_comp f, map_mulVec_comp3,
      ad_map_ringHom, ad_map_ringHom]
theorem tangent_equations_add (s) : lieEquations H Λ A (g + g') s = lieEquations H Λ A g s + lieEquations H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [lieEquations, agreeOff, ite_add_ite]
  · simp only [lieEquations, add_mulVec, L.ad_add]; noncomm_ring
theorem tangent_equations_smul (π : A) (s) : lieEquations H Λ A (π • g) s = π • lieEquations H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [lieEquations, agreeOff]
  · simp only [lieEquations, smul_mulVec, L.ad_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem tangent_equations_zero_iff_ad (γ : IsGoodRing H A) : (∀ s, lieEquations H Λ A g s = 0) ↔ ∃ y ∈ FiniteGrowthAlgebra.supportedOn2 H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.toTaggedIndex.tripleUltrafilter fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.toTaggedIndex.apply_eq_zero_of_ad_mem (offDiag_eq_zero_iff.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [offDiag_eq_zero_iff.2 (FiniteGrowthAlgebra.ad_mem_graded_of_support a), sub_eq_zero.2 (L.ad_bracket_eq_commutator _ _)]
theorem one_add_smul_iff {π : A} (z : π * π = 0) : isLatticeAutomorphism H Λ (1 + π • g) ↔ ∀ s, lieEquations H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      lieEquations H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.ad_smul, smul_mul_smul_comm, z, zero_smul]
    rw [lieEquations, add_mulVec, one_mulVec, L.ad_add, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : SquareMatrix n A) ∈ TaggedSlotIndex H A Λ := mem_subfamily_iff.2 isLatticeAutomorphism_one.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    FiniteGrowthAlgebra.homogeneous_trans fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, mem_subfamily_iff.1 (add_mem o (offDiag_eq_zero_iff.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [offDiag_eq_zero_iff.2 ((Submodule.add_mem_iff_right _ o).1 (mem_subfamily_iff.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem ratSymp_zero : hyPolar p 0 0 g = g := by simp [hyPolar]
theorem ratSymp_one : hyPolar p k 1 g = 1 + (p : A) ^ k • g := by simp [hyPolar]
theorem lift_mod_succ_iff_tangent_vanish (P : TorsionApproximation p A) : isLatticeAutomorphism H Λ ((hyPolar p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, lieEquations H Λ _ (g.map (mk (pIdeal p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [scaled_perturbation_map, ratSymp_one, one_add_smul_iff (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [tangent_equations_smul, tangent_equations_map, tangent_equations_map, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((pow_mul_mem_span_succ_iff P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem exists_artinSchreier_step (ex : liftExists4) (el : liftingProperty) (hp : p.Prime) (γ : IsGoodRing H A) (P : TorsionApproximation p A) (l : Lift p φ) (a : isLatticeAutomorphism H Λ u) (o : tailComplementSum p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : SquareMatrix n B), ArtinSchreierExtension p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := iff_exists_smul.1 o
  rw [← ratSymp_one] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, lieEquations H Λ T (w.map y) s = 0 := fun y z s =>
    (tangent_equations_map (g := w.map (mk (pIdeal p A))) (Ideal.Quotient.lift _ y (map_eq_zero_of_mem z y)) s).trans (by
      rw [(lift_mod_succ_iff_tangent_vanish P).1 (map_ringHom2 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (lieEquations H Λ) (fun _ _ _ _ f _ => tangent_equations_map f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => iff_exists_smul.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => lift_mod_succ_iff_tangent_vanish) (fun T _ => by simpa using padic_congr_refl)
    fun F _ _ f z => ?_
  · rw [map_one9, mul_one, tangent_equations_add, h, x y z, add_zero]
  · rw [scaled_perturbation_map]; simp only [ratSymp_one, map_one9, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (tangent_equations_zero_iff_ad (γ.map f)).1 (x f z)
  choose t ht using fun i => exists_artinSchreier_root hp (y i)
  refine ⟨_, (tangent_equations_zero_iff_ad (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [ratSymp_one, z] using one_mem _⟩
  rw [map_one9, mul_one, e]
  exact (congrArg (· + _) (ad_map_ringHom (frobeniusHom hp z) t).symm).trans ((L.ad_add _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def HasCompatibleGaloisLift (H : WeightedLieData n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem exists_factorial_bound (h : FiniteGrowthAlgebra.domainAutomorphismProperties) (h' : FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity) (σ : FiniteGrowthAlgebra.Std H) : ∃ c, 0 < c ∧ isDefinedAtLevel H c ∧ HasCompatibleGaloisLift H c := by
  obtain ⟨c, c0, κ⟩ := selectByKeyOrder h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := field_isAdicComplete_maximal F; have := residueField_isAlgClosed6 F
  obtain ⟨h, b, e⟩ := a Λ F (frobeniusHom hp z) p 1 hp.two_le (bounded_descent_of_flatness (factorial_le_tensorPow (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (isLatticeAutomorphism_one (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem exists_frobenius_lift_all_levels (ex : liftExists4) (el : liftingProperty) (hp : p.Prime) (hc : c < p) (κ : isDefinedAtLevel H c) (ignoreExtra : HasCompatibleGaloisLift H c) (P : TorsionApproximation p A) (l : Lift p φ)
    (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u) (o : isFiberwiseGroupValued H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : SquareMatrix n B), ArtinSchreierExtension p H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := factorial_isUnit_of_lt_prime hp hc (base_scale_input P)
  have γ := (κ.std_properties A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (groupEquations H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ)) (fun _ _ _ _ f _ => automorphism_equations_map f) (w := 0) (mul_nonsing_inv _ (bounded_det2 a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => padic_congr_zero) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (automorphism_equations_zero_iff (γ.map y)).2 (bounded_mul4 ((automorphism_equations_zero_iff (γ.map y)).1 h) (map_ringHom2 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, ratSymp_zero, ratSymp_zero]; exact padic_congr_refl
    · rw [ratSymp_zero, zero_add, pow_one, automorphism_equations_zero_iff (γ.map (mk _))]
    have δ := κ.std_properties F (factorial_isUnit_map v f)
    obtain ⟨h, b, e⟩ := ignoreExtra _ p F hp z (factorial_isUnit_map v f) _ (inv_mem7 δ.1.toTaggedIndex (level2 δ.1 δ.2 (o.2 F f) (map_ringHom2 a f)))
    exact ⟨h, (automorphism_equations_zero_iff δ.1).2 (supported_of_mem_group δ.1.toTaggedIndex b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (bounded_det2 (map_ringHom2 a f))],
      by rw [ratSymp_zero]; exact FiniteGrowthAlgebra.G_mono le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (bounded_det2 b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := exists_artinSchreier_step ex el hp (γ.map i) b.pad b.ignoreExtra (bounded_mul4 (bounded_mul4 (map_ringHom2 b.aut ψ) (map_ringHom2 a i)) (nonsing_inv b.aut))
      (padic_congr_cancel_unit_right (bounded_det2 b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem blockCoordinates_firstOrder (h : FiniteGrowthAlgebra.domainAutomorphismProperties) (h' : FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity) (ex : liftExists4) (el : liftingProperty) : FrobeniusLiftStatement := fun _ _ _ σ => let ⟨c, c0, κ, ignoreExtra⟩ := exists_factorial_bound h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, id3, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, isLatticeAutomorphism_one, padic_congr_zero,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, padic_congr_zero⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := exists_frobenius_lift_all_levels ex el hp hc κ ignoreExtra P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.intervalProjection2, b.fin, fun Q q m => ?_, b.ignoreExtra, b.stabilizer_proj_eq_of_cond_indep, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a padic_congr_zero⟩
    obtain ⟨F, _, _, f, rfl⟩ := exists_algClosed_ker_eq Q q
    obtain ⟨f, rfl, -⟩ := b.mulVec_surjective F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
