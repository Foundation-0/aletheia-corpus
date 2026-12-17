/- Reading edition
Relates geometric homomorphisms to integral matrices intertwining complex structures,
describes their torsion action and uses Galois compatibility to obtain isomorphisms.
-/

import P.Periods.L.LinearLiftsOfGeometricHomomorphisms

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois diagonalEqualizer.stepFiber CategoryTheory

variable {K : ComplexSubfield} {A B : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g g' : ℕ}

abbrev IsGeometricHom (φ : GeometricPoint2 A →+ GeometricPoint2 B) : Prop := Hypotheses.IsAlgebraicPointMap (A := model5 A) (B := model5 B) φ

private theorem map_injective11 : Function.Injective (CoordinateFamily.map A e rfl : GeometricPoint2 A →+ _) := Hypotheses.map_injective_of_field (model5 A) e rfl

namespace UniformizationData

private theorem exists_analytic_lift (F : UniformizationData A e g) (F' : UniformizationData B e g') {φ : GeometricPoint2 A →+ GeometricPoint2 B}
    (h : IsGeometricHom φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, CoordinateFamily.map A e rfl P = F.exp z →
      CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := exists_linear_lift_of_geometric_hom (A := model5 A) (B := model5 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
    ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩
  exact ⟨T, fun P z p => (Hypotheses.GeometricBaseChange.ext_map_eq_map h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_hom_of_exp_kernel [NumberField K] (F : UniformizationData A e g) (F' : UniformizationData B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : GeometricPoint2 A →+ GeometricPoint2 B, IsGeometricHom φ ∧
      ∀ P z, CoordinateFamily.map A e rfl P = F.exp z → CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact exists_geometric_hom_of_kernel_map (A := model5 A) (B := model5 B) (u := F.exp) (u' := F'.exp)
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩ ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩ k

variable (F : UniformizationData A e g) (F' : UniformizationData B e g) {a a' : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} {φ φ' : GeometricPoint2 A →+ GeometricPoint2 B}

def RepresentsTorsionMap (φ : GeometricPoint2 A →+ GeometricPoint2 B) (a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem represents_torsion_of_period_map {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, CoordinateFamily.map A e rfl P = F.exp z → CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : RepresentsTorsionMap F F' φ a :=
  fun q => map_injective11 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_hom_of_complex_intertwiner [NumberField K] (h : IntertwinesComplex F.complex F'.complex a) :
    ∃ φ, IsGeometricHom φ ∧ RepresentsTorsionMap F F' φ a := by
  obtain ⟨T, hT⟩ := (intertwiner_iff_period_matrix_map F.periodLattice4 F'.periodLattice4).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_exp_kernel F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, represents_torsion_of_period_map F F' hT k⟩

theorem exists_intertwiner_of_hom (h : IsGeometricHom φ) : ∃ a, IntertwinesComplex F.complex F'.complex a ∧ RepresentsTorsionMap F F' φ a := by
  obtain ⟨T, k⟩ := exists_analytic_lift F F' h
  choose c hc using fun l : symplecticIndex g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (intertwiner_iff_period_matrix_map F.periodLattice4 F'.periodLattice4).2 ⟨T, hT⟩, represents_torsion_of_period_map F F' hT k⟩

theorem exists_torsion_coordinates {P : GeometricPoint2 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : symplecticIndex g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.uniformization2.surj (CoordinateFamily.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, map_injective11 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem galois_compat_iff_torsion_action (h : RepresentsTorsionMap F F' φ a) (h' : RepresentsTorsionMap F F' φ' a') (s : absoluteGaloisGroup K) :
    IntertwinesGalois (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : symplecticIndex g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (N : ℚ) (m : symplecticIndex g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (N : ℕ+) (m : symplecticIndex g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → ProfiniteIntegers2)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (symplecticIndex g) (symplecticIndex g) ProfiniteIntegers2), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : symplecticIndex g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → ProfiniteIntegers2)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → ProfiniteIntegers2) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.torsionSmulIff s N m n).2 (funext hn).symm, h, h', div, div, F'.torsionSmulIff, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem left_inverse_of_matrix_left_inverse {b : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} {ψ : GeometricPoint2 B →+ GeometricPoint2 A} (p : IsGeometricHom φ)
    (q : IsGeometricHom ψ) (h : RepresentsTorsionMap F F' φ a) (k : RepresentsTorsionMap F' F ψ b) (one : b * a = 1) (P : GeometricPoint2 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (geometric_hom_ext_on_torsion (q.comp p) (Hypotheses.isAlgebraicPointMap_id _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end UniformizationData

open UniformizationData in
theorem galois_descent_of_period_matrices : TateIsogenyStatement := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_hom_of_complex_intertwiner F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_intertwiner_of_hom F' (Hypotheses.GaloisDescent2.isAlgebraic_galois_conjugate p s)
    exact ⟨a', l', (galois_compat_iff_torsion_action h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_hom_of_complex_intertwiner F (a := b) (by
    rw [IntertwinesComplex, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : absoluteGaloisGroup K) P, φ (s • P) = s • φ P := fun s P => by
    have := geometric_hom_ext_on_torsion (Hypotheses.GaloisDescent2.isAlgebraic_galois_conjugate p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (galois_compat_iff_torsion_action h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := left_inverse_of_matrix_left_inverse p q h k left
  have two := left_inverse_of_matrix_left_inverse q p k h right
  have hSmulComm : ∀ (s : absoluteGaloisGroup K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := Hypotheses.CommutantGeneratedBound.exists_model_morphism_of_galois_algebraic (A := model5 A) (B := model5 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := Hypotheses.CommutantGeneratedBound.exists_model_morphism_of_galois_algebraic (A := model5 B) (B := model5 A) (φ := ψ) ⟨q, hSmulComm⟩
  refine ⟨⟨f, f', Hypotheses.CommutantGeneratedBound.ext4 (A := model5 A) (B := model5 A) fun P => ?_,
    Hypotheses.CommutantGeneratedBound.ext4 (A := model5 B) (B := model5 B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end PeriodLatticeRealization
