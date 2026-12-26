/- Reading edition
Reduces integral matrices modulo n to describe the action on torsion. The
correspondence between uniformized homomorphisms and matrices yields the
torsion correspondence. The proof does not use its first hypothesis.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.AdditionalResults.G.GroupSchemeMapsFromGeometricPoints

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.TorsionMatrixMaps
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open PeriodLatticeRealization (UniformizationData symplecticIndex IsGeometricHom)

section
variable {α β κ : Type}

theorem reduceMod_mul8 [Fintype β] (n : ℕ+) (x : Matrix α β ProfiniteIntegers) (y : Matrix β κ ProfiniteIntegers) : reduceMod4 n (x * y) = reduceMod4 n x * reduceMod4 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype)

theorem reduceMod_intCast3 (n : ℕ+) (a : Matrix α β ℤ) : reduceMod4 n (intMatrixCast4 ProfiniteIntegers a) = intMatrixCast4 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype) _

theorem ext_of_reduceMod_mulVec [Fintype β] [DecidableEq β] {x y : Matrix α β ProfiniteIntegers} (h : ∀ n p, reduceMod4 n x *ᵥ p = reduceMod4 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem intCast_mulVec4 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (intMatrixCast4 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem smul_eq_of_left_inverse_mulVec [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : intMatrixCast4 ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : intMatrixCast4 ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← intCast_mulVec4, ← k, mulVec_mulVec, ← int_matrix_cast_mul, h, o, smul_mulVec, one_mulVec]

theorem mulVec_rat_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((intMatrixCast4 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground2} {A B : AbelianVariety2 K} {g g' : ℕ} {e : Algebraic2 →+* ℂ}

def ad (P : GeometricPoint2 A) : AbelianVarietyGalois.GeometricPoint2 (mollify A) := Additive.ofMul P

def pointsMapOfHom (f : A.toGrp ⟶ B.toGrp) : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => hom_map_mul_points f P.hom Q.hom

theorem pointsMapOfHom_regular (f : A.toGrp ⟶ B.toGrp) : IsGeometricHom (pointsMapOfHom f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem pointsMapOfHom_galois_equivariant (f : A.toGrp ⟶ B.toGrp) (s : AbelianVarietyGalois.absoluteGaloisGroup K) (P : AbelianVarietyGalois.GeometricPoint2 (mollify A)) :
    pointsMapOfHom f (s • P) = s • pointsMapOfHom f P :=
  Category.assoc (AbelianVarietyGalois.specOverMap _ (AbelianVarietyGalois.galois_comp_algebra_map s)) P.hom f.hom.hom

theorem inj : Function.Injective (AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ _) :=
  Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 (mollify A)) e rfl

variable {Φ : LevelStructure3 A g} {Φ' : LevelStructure3 B g'} {F : UniformizationData (mollify A) e g} {F' : UniformizationData (mollify B) e g'}
  {φ ψ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B)} {a : Matrix (symplecticIndex g') (symplecticIndex g) ℤ}

variable (Φ Φ' φ a) in
def matchesOnTorsion : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (intMatrixCast4 (ZMod n) a *ᵥ p)))

theorem torsion_compatible_of_uniformized (h : IsUniformizedHom F F' φ a)
    (t : ∀ (n : ℕ+) (m : symplecticIndex g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : symplecticIndex g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    matchesOnTorsion Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, mulVec_rat_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (intCast_mulVec4 (ZMod n) a m)).trans (t' n _))).symm)

theorem extendedGroupLaw (Φ : LevelStructure3 A g) (s : absoluteGaloisGroup K) (n : ℕ+) (p) :
    toAbelianVarietyGaloisGroup s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (reduceMod4 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem matrix_commutes_galois_of_torsion (h : matchesOnTorsion Φ Φ' φ a) (s : absoluteGaloisGroup K) (k : ∀ P, φ (toAbelianVarietyGaloisGroup s • P) = toAbelianVarietyGaloisGroup s • φ P) :
    intMatrixCast4 ProfiniteIntegers a * Φ.L.ρ s = Φ'.L.ρ s * intMatrixCast4 ProfiniteIntegers a := ext_of_reduceMod_mulVec fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [extendedGroupLaw, h, h, extendedGroupLaw] at this
  have : intMatrixCast4 (ZMod n) a *ᵥ reduceMod4 n (Φ.L.ρ s) *ᵥ p = reduceMod4 n (Φ'.L.ρ s) *ᵥ intMatrixCast4 (ZMod n) a *ᵥ p := (Φ'.tEmbedding n).1 this
  rw [reduceMod_mul8, reduceMod_mul8, reduceMod_intCast3, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem hom_ext_of_torsion_agree (Φ : LevelStructure3 A g) (h : IsGeometricHom φ) (k : IsGeometricHom ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  PeriodLatticeRealization.geometric_hom_ext_on_torsion h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.tEmbedding ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem galois_equivariant_of_matrix_commute (p : IsGeometricHom φ) (h : matchesOnTorsion Φ Φ' φ a) (c : ∀ s, intMatrixCast4 ProfiniteIntegers a * Φ.L.ρ s = Φ'.L.ρ s * intMatrixCast4 ProfiniteIntegers a)
    (s : AbelianVarietyGalois.absoluteGaloisGroup K) (P : AbelianVarietyGalois.GeometricPoint2 (mollify A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', toAbelianVarietyGaloisGroup s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := hom_ext_of_torsion_agree Φ (Hypotheses.GaloisDescent2.isAlgebraic_galois_conjugate p (toAbelianVarietyGaloisGroup s)⁻¹) p fun n q => by
    change (toAbelianVarietyGaloisGroup s)⁻¹ • φ ((toAbelianVarietyGaloisGroup s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, extendedGroupLaw, h, h, extendedGroupLaw, mulVec_mulVec, mulVec_mulVec, ← reduceMod_intCast3, ← reduceMod_mul8, ← reduceMod_mul8, c]
  have : (toAbelianVarietyGaloisGroup s)⁻¹ • φ ((toAbelianVarietyGaloisGroup s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem kernel_killed_by_degree (h : IsUniformizedHom F F' φ a) {δ : ℕ} (i : HasScaledLeftInverse a δ) {P : AbelianVarietyGalois.GeometricPoint2 (mollify A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.uniformization2.surj (AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl P)
  obtain ⟨x, rfl⟩ := F.periodLattice4.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : intMatrixCast4 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.periodLattice4.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (smul_eq_of_left_inverse_mulVec ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end TorsionPoints2.P.TorsionMatrixMaps

open TorsionPoints2.P.TorsionMatrixMaps CategoryTheory in
theorem TorsionPoints2.P.right_combined_supplement_proof (_ : TorsionPoints2.ProfiniteIntegerLaws) (lin : TorsionPoints2.UniformizedHomMatrixCorrespondence) : TorsionPoints2.TorsionHomDuality := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, exists_mul_hom NumberFieldHeights4.Algebraic2⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (pointsMapOfHom_regular f)
    have m := torsion_compatible_of_uniformized r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => matrix_commutes_galois_of_torsion m s (pointsMapOfHom_galois_equivariant f _)⟩, m, fun δ i P hP => ?_⟩
    exact kernel_killed_by_degree r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := torsion_compatible_of_uniformized r t t'
    obtain ⟨f, hf⟩ := Hypotheses.CommutantGeneratedBound.exists_model_morphism_of_galois_algebraic (A := diagonalEqualizer.stepFiber.model5 (mollify A)) (B := diagonalEqualizer.stepFiber.model5 (mollify B)) (φ := φ)
      ⟨p, galois_equivariant_of_matrix_commute p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := exists_hom_of_points NumberFieldHeights4.Algebraic2 (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : AbelianVarietyGalois.GeometricPoint2 (mollify A))).symm.trans ((congrArg AbelianVarietyGalois.CoordinateFamily.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : AbelianVarietyGalois.GeometricPoint2 (mollify B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := hom_ext_of_torsion_agree Φ (pointsMapOfHom_regular f) (pointsMapOfHom_regular f') fun n q => (h n q).trans (h' n q).symm
    exact grp_hom_ext (Hypotheses.CommutantGeneratedBound.ext4 (A := diagonalEqualizer.stepFiber.model5 (mollify A)) (B := diagonalEqualizer.stepFiber.model5 (mollify B)) fun P => DFunLike.congr_fun this P)
