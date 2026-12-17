/- Reading edition
Constructs the cyclotomic character and matrix actions on torsion, realizes full lattices
by period matrices and obtains finite sets controlling each Galois action modulo N.
-/

import P.Periods.A.AdelicGaloisPolarizationStatements
import P.Periods.N.NormalizedExponentialExistence
import P.AdditionalResults.A.AbelianModelPeriodPresentation
import P.AdditionalResults.T.TorsionAndRootOfUnityFields

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois Module

theorem exists_cyclotomic_character (K : ComplexSubfield) : ∃ χ : absoluteGaloisGroup K →* ProfiniteIntegers2, IsCyclotomicCharacter χ := by
  have c (N : ℕ+) := HasEnoughRootsOfUnity.natCard_rootsOfUnity AlgNumbers N
  refine ⟨MonoidHom.pi fun N => (Units.coeHom _).comp ((modularCyclotomicCharacter AlgNumbers (c N)).comp (absoluteGaloisGroup K).subtype),
    fun s N ζ h => ?_⟩
  exact modularCyclotomicCharacter.spec AlgNumbers (c N) s.1 (rootsOfUnity.mkOfPowEq ζ h).2

theorem exists_torsion_galois_representation {κ G Γ : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup G] [Monoid Γ] [DistribMulAction Γ G]
    {π : (κ → ℚ) →+ G} (ker : ∀ q, π q = 0 ↔ ∃ m : κ → ℤ, q = fun i => (m i : ℚ))
    (torsionMemRange : ∀ (N : ℕ+) P, (N : ℕ) • P = 0 → P ∈ π.range) : ∃ ρ : Γ →* Matrix κ κ ProfiniteIntegers2,
      ∀ (s : Γ) (N : ℕ+) (m m' : κ → ℤ), s • π (fun i => m i / N) = π (fun i => m' i / N) ↔
        (ρ s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have z (N : ℕ+) : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  let ν (N : ℕ+) : (κ → ℤ) →+ G := π.comp (.mk' (fun m i => m i / N) fun a b => by ext; simp [add_div])
  have eq (N : ℕ+) (m m') : ν N m = ν N m' ↔ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
    rw [← sub_eq_zero, ← map_sub, eq_comm (b := fun i => (m' i : ZMod N))]
    simp only [funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine (ker _).trans (.trans (exists_congr fun k => funext_iff.trans (forall_congr' fun i =>
      (div_eq_iff (z N)).trans ?_)) Classical.skolem.symm)
    rw [mul_comm]
    norm_cast
  choose c hc using fun (s : Γ) (N : ℕ+) (j : κ) => show ∃ m, s • ν N (Pi.single j 1) = ν N m by
    have t : (N : ℕ) • s • ν N (Pi.single j 1) = 0 := by
      rw [smul_comm, ← map_nsmul, (eq N _ 0).2 (by ext; simp), map_zero, smul_zero]
    obtain ⟨q, e⟩ := torsionMemRange N _ t
    obtain ⟨m, k⟩ := (ker _).1 ((π.map_nsmul _ _).trans (e ▸ t))
    exact ⟨m, e.symm.trans (congrArg π (funext fun i => (eq_div_iff (z N)).2 (by simpa [mul_comm] using congrFun k i)))⟩
  let r (s : Γ) : Matrix κ κ ProfiniteIntegers2 := of fun i j N => c s N j i
  have spec (s : Γ) (N : ℕ+) (m m' : κ → ℤ) : s • ν N m = ν N m' ↔
      (r s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
    have : s • ν N m = ν N (∑ j, m j • c s N j) := by
      conv_lhs => rw [pi_eq_sum_univ' m]
      simp only [map_sum, map_zsmul, Finset.smul_sum, smul_comm s, hc]
    rw [this, eq]
    exact iff_of_eq (congrArg (· = _) (funext fun i => by simp [r, mulVec, dotProduct, mul_comm]))
  have lift (N : ℕ+) (v : κ → ZMod N) : ∃ m : κ → ℤ, v = fun i => (m i : ZMod N) :=
    ⟨fun i => (v i).cast, by simp⟩
  have ext {a b : Matrix κ κ ProfiniteIntegers2} (h : ∀ (N : ℕ+) (m : κ → ℤ), a.map (· N) *ᵥ (fun i => (m i : ZMod N)) =
      b.map (· N) *ᵥ fun i => (m i : ZMod N)) : a = b := Matrix.ext fun i j => funext fun N =>
    congrFun₂ (ext_iff_mulVec.2 fun v => (lift N v).elim fun m e => e ▸ h N m) i j
  refine ⟨⟨⟨r, ext fun N m => ?_⟩, fun s t => ext fun N m => ?_⟩, spec⟩
  · rw [(spec 1 N m m).1 (one_smul _ _), Matrix.map_one _ rfl rfl, one_mulVec]
  · obtain ⟨a, ha⟩ := lift N ((r t).map (· N) *ᵥ fun i => (m i : ZMod N))
    obtain ⟨b, hb⟩ := lift N ((r s).map (· N) *ᵥ fun i => (a i : ZMod N))
    rw [show (r s * r t).map (· N) = _ from Matrix.map_mul (f := Pi.evalRingHom _ N), ← mulVec_mulVec]
    exact ((spec _ N m b).1 (by rw [mul_smul, (spec t N m a).2 ha, (spec s N a b).2 hb])).trans
      (hb.symm.trans (congrArg _ ha.symm))

theorem exists_period_matrix_of_lattice {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) [DiscreteTopology Λ]
    (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) : ∃ (P : Matrix (Fin g) (symplecticIndex g) ℂ) (j : _), IsComplexStructure P j ∧
      ∀ z, z ∈ Λ ↔ ∃ m : symplecticIndex g → ℤ, z = P *ᵥ fun i => (m i : ℂ) := by
  have : DiscreteTopology Λ.toIntSubmodule := ‹_›
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨h⟩
  let b₀ := (finBasisOfFinrankEq ℤ Λ.toIntSubmodule (n := g + g) (by
    simp [ZLattice.rank ℝ, finrank_pi_fintype, mul_two])).reindex finSumFinEquiv.symm
  let b := b₀.ofZLatticeBasis ℝ
  have v (x : symplecticIndex g → ℝ) : ((of fun k i => b i k) *ᵥ fun i => (x i : ℂ)) = b.equivFun.symm x := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨of fun k i => b i k, of fun i k => b.repr (Complex.I • b k) i, ⟨Matrix.ext fun k i => congrFun
    ((v _).trans (b.equivFun.symm_apply_apply _)) k, funext v ▸ b.equivFun.symm.bijective⟩, fun z => ?_⟩
  refine .trans (b := z ∈ Submodule.span ℤ (Set.range b)) (by rw [Basis.ofZLatticeBasis_span]; rfl)
    ((Submodule.mem_span_range_iff_exists_fun ℤ).trans (exists_congr fun m => eq_comm.trans (iff_of_eq
      (congrArg _ (funext fun k => ?_)))))
  simp [mulVec, dotProduct, mul_comm]

theorem exists_period_data_and_finite_fixers : AdelicRepresentationExists := fun K _ => by
  refine ⟨exists_cyclotomic_character K, fun A e => ⟨?_, fun g F N => ?_⟩⟩
  · obtain ⟨U, t, u, x⟩ := exists_normalized_exponential A (e.comp (algebraMap K AlgNumbers))
    obtain ⟨d, s⟩ := Hypotheses.exponential_kernel_is_lattice K (diagonalEqualizer.stepFiber.model5 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩
    obtain ⟨P, j, p, k⟩ := @exists_period_matrix_of_lattice _ u.ker d s
    have inj : Function.Injective (CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
    let w : (symplecticIndex (dim A) → ℚ) →+ _ := u.comp (P.mulVecLin.toAddMonoidHom.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft _))
    have ker (q) : w q = 0 ↔ ∃ m : _ → ℤ, q = fun i => (m i : ℚ) := (k _).trans (exists_congr fun m =>
      ⟨fun o => funext fun i => by
        exact_mod_cast congrFun (p.2.1 (a₁ := fun i => q i) (a₂ := fun i => m i) o) i, fun o => by
          subst o
          exact congrArg _ (funext fun i => by simp)⟩)
    choose τ hτ using fun q => show ∃ R : GeometricPoint2 A, CoordinateFamily.map A e rfl R = w q by
      refine Hypotheses.exists_geometric_torsion_lift (A := diagonalEqualizer.stepFiber.model5 A) (Hypotheses.torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl
        (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (q i).den_nz) ((w.map_nsmul _ _).symm.trans
          ((ker _).2 ⟨fun i => (∏ l ∈ Finset.univ.erase i, (q l).den : ℕ) * (q i).num, funext fun i => ?_⟩))
      rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), nsmul_eq_mul, Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
    let π : (symplecticIndex (dim A) → ℚ) →+ GeometricPoint2 A := .mk' τ fun a b => inj (by simp only [map_add, hτ])
    obtain ⟨ρ, hρ⟩ := exists_torsion_galois_representation (Γ := absoluteGaloisGroup K) (π := π) (fun q => by
      rw [← ker, ← hτ, map_eq_zero_iff _ inj]
      rfl) fun N R o => by
        obtain ⟨z, hz⟩ := x.surj (CoordinateFamily.map A e rfl R)
        obtain ⟨m, q⟩ := (k ((N : ℕ) • z)).1 (by rw [AddMonoidHom.mem_ker, map_nsmul, hz, ← map_nsmul, o, map_zero])
        refine ⟨fun i => m i / N, inj ((hτ _).trans (.trans (congrArg u (nsmul_right_injective N.ne_zero ?_)) hz))⟩
        beta_reduce
        rw [q, ← map_nsmul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])
    exact ⟨⟨U, t, u, P, j, π, ρ, rfl, x, p, k, hτ, hρ⟩⟩
  · have inj : Function.Injective (CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
    refine (Hypotheses.GeometricPointStabilizers.exists_common_finite_support (Hypotheses.GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (diagonalEqualizer.stepFiber.model5 A) N.ne_zero)).imp fun Z h s f =>
      ext_iff_mulVec.2 fun v => ?_
    have := (F.torsionSmulIff s N (fun i => (v i).cast) _).1 (h s f _ (show (N : ℕ) • F.torsion _ = 0 from inj (by
      rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
      exact ⟨fun i => (v i).cast, congrArg _ (funext fun i => by simp [mul_div_cancel₀, -ZMod.intCast_cast])⟩)))
    simpa using this

end PeriodLatticeRealization
