/- Reading edition
Constructs an injective additive map from modular coordinates onto points killed by N and
proves compatibility with the group action and reduction across levels.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.Periods.C.CyclotomicAndPeriodGaloisActions

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.ModularTorsionCoordinates
open Matrix PeriodLatticeRealization AbelianVarietyGalois

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g : ℕ} (F : UniformizationData A e g)

theorem torsion_eq_iff_mod_eq (N : ℕ+) (m m' : symplecticIndex g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.torsionSmulIff 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def tau2 (N : ℕ+) : (symplecticIndex g → ZMod N) →+ AbelianVarietyGalois.GeometricPoint2 A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((torsion_eq_iff_mod_eq F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem torsion_coordinates_of_int (N : ℕ+) (m : symplecticIndex g → ℤ) : tau2 F N (fun i => m i) = F.torsion fun i => m i / N :=
  (torsion_eq_iff_mod_eq F N _ m).2 (funext fun i => by simp)

theorem torsion_coordinates_injective (N : ℕ+) : Function.Injective (tau2 F N) := fun a b h => by simpa using (torsion_eq_iff_mod_eq F N _ _).1 h

theorem smul_torsion_coordinates (s : AbelianVarietyGalois.absoluteGaloisGroup K) (N : ℕ+) (p : symplecticIndex g → ZMod N) : s • tau2 F N p = tau2 F N ((F.law s).map (· N) *ᵥ p) :=
  (F.torsionSmulIff s N _ _).2 (by simp)

theorem exists_coordinates_of_nsmul_eq_zero (N : ℕ+) (R : AbelianVarietyGalois.GeometricPoint2 A) (o : (N : ℕ) • R = 0) : ∃ p, tau2 F N p = R := by
  have inj : Function.Injective (CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
  obtain ⟨z, hz⟩ := F.uniformization2.surj (CoordinateFamily.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [torsion_coordinates_of_int, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem action_entry_compatible (s : AbelianVarietyGalois.absoluteGaloisGroup K) (i j : symplecticIndex g) : F.law s i j ∈ ProfiniteIntegers := by
  simp only [ProfiniteIntegers, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : symplecticIndex g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : symplecticIndex g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.torsionSmulIff s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.torsionSmulIff s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end TorsionPoints2.P.ModularTorsionCoordinates

open TorsionPoints2.P.ModularTorsionCoordinates CategoryTheory MonObj Multiplicative in
theorem TorsionPoints2.P.left_supplement_of_base (_ : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.RealizedLevelStructureExists := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((PeriodLatticeRealization.exists_period_data_and_finite_fixers K).2 (mollify A) e).1
  let h : Multiplicative (AbelianVarietyGalois.GeometricPoint2 (mollify A)) →* GeometricPoint2 A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : absoluteGaloisGroup K → Matrix (Siegel2.SymplecticIndex A.dim2) (Siegel2.SymplecticIndex A.dim2) ProfiniteIntegers := fun s => .of fun i j => ⟨F.law (toAbelianVarietyGaloisGroup s) i j, action_entry_compatible F _ i j⟩
  have hMapInj := Matrix.map_injective (m := Siegel2.SymplecticIndex A.dim2) (n := Siegel2.SymplecticIndex A.dim2) (f := ProfiniteIntegers.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, hMapInj (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    hMapInj ((F.law.map_mul (toAbelianVarietyGaloisGroup s) (toAbelianVarietyGaloisGroup t)).trans (Matrix.map_mul (f := ProfiniteIntegers.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (tau2 F n)), fun n => ⟨hi.comp (torsion_coordinates_injective F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg AbelianVarietyGalois.CoordinateFamily.hom (smul_torsion_coordinates F (toAbelianVarietyGaloisGroup s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg AbelianVarietyGalois.CoordinateFamily.hom (torsion_coordinates_of_int F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := exists_coordinates_of_nsmul_eq_zero F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg AbelianVarietyGalois.CoordinateFamily.hom q⟩
