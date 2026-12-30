import PCurvature.Units.Diagonal.LinearTerms
import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.TameSeries.Main

noncomputable section
namespace PCurvatureTheory.Diag.Theta
open MvPolynomial Finset
open scoped PowerSeries
variable {p k : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] [Algebra ℂ_[p] R]
  (ρ : R →ₐ[ℂ_[p]] Module.End ℂ_[p] (MvPolynomial ι ℂ_[p]))

def arrays (X : Type) [Index X] : Subalgebra ℂ_[p] (X → R) where
  carrier := {F | GeoOp fun x => ρ (F x)}
  mul_mem' h h' := Set.mem_ofPred.2 <| (h.out.mul h'.out).congr (by simp)
  add_mem' h h' := Set.mem_ofPred.2 <| (h.out.add h'.out).congr (by simp)
  algebraMap_mem' c := Set.mem_ofPred.2 <|
    (GeoOp.smul (c := fun _ : X => c) (by fun_prop) .one).congr (by simp [Algebra.algebraMap_eq_smul_one])

variable {ρ} in
theorem mem_arrays {X : Type} [Index X] {F : X → R} : F ∈ arrays ρ X ↔ GeoOp fun x => ρ (F x) := .rfl

variable {ρ} in
theorem det_mem {X : Type} [Index X] {M : X → Matrix κ κ R} (h : ∀ a b, (M · a b) ∈ arrays ρ X) : (fun x => (M x).det) ∈ arrays ρ X := by
  convert sum_mem (t := univ) fun (σ : Equiv.Perm κ) _ => zsmul_mem (prod_mem (t := univ) fun a _ => h (σ a) a) σ.sign using 1
  ext x; simp [Matrix.det_apply']

theorem map_mem {f : ℂ_[p]⟦X⟧} (h : GeoSeries f) : GeoOp fun n : ℕ => ρ (PowerSeries.coeff n (f.map (algebraMap ℂ_[p] R))) :=
  (GeoOp.smul h .one).congr (by simp [Algebra.algebraMap_eq_smul_one])

def series : Subsemiring R⟦X⟧ where
  carrier := {f | GeoOp fun n : ℕ => ρ (PowerSeries.coeff n f)}
  zero_mem' := by simpa using map_mem ρ .zero
  one_mem' := by simpa using map_mem ρ .one
  add_mem' h h' := Set.mem_ofPred.2 <| (h.out.add h'.out).congr (by simp)
  mul_mem' {f g} h h' := Set.mem_ofPred.2 <| (GeoOp.sum_antidiagonal (a := fun n : ℕ => n) (F := fun _ x => ρ (PowerSeries.coeff x.1 f) * ρ (PowerSeries.coeff x.2 g))
    (by fun_prop) ((h.out.comp (φ := fun z : ℕ × ℕ × ℕ => z.2.1) (by fun_prop)).mul (h'.out.comp (φ := fun z : ℕ × ℕ × ℕ => z.2.2) (by fun_prop)))).congr (by simp [PowerSeries.coeff_mul])

variable {ρ}

theorem mem_series {f : R⟦X⟧} : f ∈ series ρ ↔ GeoOp fun n : ℕ => ρ (PowerSeries.coeff n f) := .rfl

theorem expand_mem {f : R⟦X⟧} (h : f ∈ series ρ) : f.expand p (NeZero.ne p) ∈ series ρ :=
  mem_series.2 <| (GeoOp.expand (mem_series.1 h) (NeZero.ne p)).congr (by simp [PowerSeries.coeff_expand, apply_ite ρ])

theorem derivative_mem {f : R⟦X⟧} (h : f ∈ series ρ) : PowerSeries.derivative f ∈ series ρ :=
  mem_series.2 <| (GeoOp.smul (c := fun n : ℕ => ((n + 1 : ℕ) : ℂ_[p])) (by fun_prop) ((mem_series.1 h).comp (φ := fun n : ℕ => n + 1) (by fun_prop))).congr fun n => by
    rw [← map_smul, PowerSeries.coeff_derivative, Algebra.smul_def, mul_comm]; simp

theorem pair_pow_mem {θ : Matrix (Fin k) (Fin k) R⟦X⟧} (h : ∀ a b, θ a b ∈ series ρ) (b : Fin k) :
    (fun N => (dworkPi p ^ (b + 1 : ℕ))⁻¹ ^ N • pair θ (ell R b ^ N)) ∈ arrays ρ ℕ := by
  have h1 : Tame (coeToMvPowerSeries.ringHom (ell ℂ_[p] b)) := by
    simp only [ell, esymm, map_mul, map_pow, map_neg, map_one, map_sum, map_prod]
    exact (Tame.one.neg.pow _).mul (.sum _ fun _ => .prod _ fun i => by simpa using Tame.X i)
  have h2 : Geo fun z : ℕ × (Fin k →₀ ℕ) => (ell ℂ_[p] b ^ z.1).coeff z.2 := by simpa [Tame, ← MvPolynomial.coe_pow] using h1
  have h3 := det_mem (ρ := ρ) (M := fun z : ℕ × (Fin k →₀ ℕ) => .of fun a b => PowerSeries.coeff (z.2 a) (θ a b))
    fun a b => mem_arrays.2 ((mem_series.1 (h a b)).comp (φ := fun z : ℕ × (Fin k →₀ ℕ) => z.2 a) (by fun_prop))
  have h4 : Geo fun z : ℕ × (Fin k →₀ ℕ) => ∏ a, ((z.2 a).factorial : ℂ_[p]) / dworkPi p ^ z.2 a := by fun_prop
  refine mem_arrays.2 <| (GeoOp.sum_of_support (F := fun N e => ((ell ℂ_[p] b ^ N).coeff e * ∏ a, ((e a).factorial : ℂ_[p]) / dworkPi p ^ e a) •
    ρ (Matrix.of fun a b => PowerSeries.coeff (e a) (θ a b)).det) (.smul (h2.mul h4) h3) (fun N => (ell ℂ_[p] b ^ N).support)
    fun N e he => by simp [notMem_support_iff.1 he]).congr fun N => ?_
  conv_rhs => rw [← map_ell (algebraMap ℂ_[p] R)]; beta_reduce; rw [← map_pow, (ell ℂ_[p] b ^ N).as_sum]
  simp only [map_sum, smul_sum, map_monomial, pair_monomial, ← map_smul]
  refine sum_congr rfl fun e he => congrArg ρ ?_
  have hd : ∑ a, e a = (b + 1 : ℕ) * N := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using (isHomogeneous_ell b).pow N (mem_support_iff.1 he)
  have := Matrix.det_mul_column (fun a => ((e a).factorial : R)) (.of fun a b => PowerSeries.coeff (e a) (θ a b))
  simp only [Matrix.of_apply] at this
  rw [this, prod_div_distrib, prod_pow_eq_pow_sum, hd, pow_mul, inv_pow]
  simp only [Algebra.smul_def, div_eq_mul_inv, map_mul, map_prod, map_natCast]; ring

theorem pair_mem {θ : Matrix (Fin k) (Fin k) R⟦X⟧} (h : ∀ a b, θ a b ∈ series ρ) (b : Fin k) (K : MvPolynomial (Fin k) ℂ_[p]) :
    (fun N => (dworkPi p ^ (b + 1 : ℕ))⁻¹ ^ N • pair θ (K.map (algebraMap ℂ_[p] R) * ell R b ^ N)) ∈ arrays ρ ℕ := by
  induction K using MvPolynomial.induction_on generalizing θ with
  | C c =>
    convert Subalgebra.smul_mem _ (pair_pow_mem h b) c using 2 with N
    rw [map_C, C_mul', map_smul, algebraMap_smul, smul_comm]; rfl
  | add K L hK hL => convert add_mem (hK h) (hL h) using 2; simp [add_mul]
  | mul_X K a ih =>
    convert ih (θ := θ.updateRow a fun b => PowerSeries.derivative (θ a b)) (fun x y => by
      rw [Matrix.updateRow_apply]; split_ifs; exacts [derivative_mem (h ..), h ..]) using 3 with N
    rw [map_mul (MvPolynomial.map _), map_X, mul_right_comm, pair_mul_X θ (c := fun _ : Unit => 1) (v := fun _ b => PowerSeries.derivative (θ a b))] <;> simp

theorem lagrange_geo {f : R⟦X⟧} (hf : f ∈ series ρ) {J : ℕ → R} (hJ : J ∈ arrays ρ ℕ) (c d : ℕ) :
    Geo fun n : ℕ => ∑ N ∈ range (c * (2 * n + d) + c), (-1) ^ N * ((c * (2 * n + d) + c).choose (N + 1) : ℂ_[p]) *
      (ρ (PowerSeries.coeff n f * J N) 1).coeff (Finsupp.equivFunOnFinite.symm fun _ => N) := by
  have := (((mem_series.1 hf).comp (φ := fun z : ℕ × ℕ => z.1) (by fun_prop)).mul ((mem_arrays.1 hJ).comp (φ := fun z : ℕ × ℕ => z.2)
    (by fun_prop))).coeff 1 (b := fun z => Finsupp.equivFunOnFinite.symm fun _ => z.2) (by fun_prop)
  simp only [map_mul]
  exact Geo.sum_range (by fun_prop) (Geo.mul (by fun_prop) this)

theorem lin_geo {g A : Matrix κ κ ℂ_[p]⟦X⟧} (hg : ∀ a b, GeoSeries (g a b)) (hA : ∀ a b, GeoSeries (A a b)) (a b) : GeoSeries (lin p g A a b) := by
  have (x y : κ) : GeoSeries (up p A x y) := by
    change GeoSeries (PowerSeries.expand p (NeZero.ne p) (A x y))
    rw [PowerSeries.expand_apply]
    exact geoSeries_iff.2 ((hA x y).subst ((Tame.X ()).pow p) (by rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (NeZero.ne p)]) :)
  exact (GeoSeries.matrix_mul hg hA a b).sub (((GeoSeries.mul (natCast_mem (GeoSeries.ring p) p) (GeoSeries.X.pow _))).mul (.matrix_mul this hg a b))

theorem term_geo {s : ℕ} (D : Nodes p s) (j ν) (a b : Fin k) : GeoSeries (term D j ν a b) := by
  rw [term, Matrix.of_apply]; split_ifs; swap; exact .zero
  refine .of_mul (q := Polynomial.taylor (D.c j) D.lead) (by simpa using D.unit j) ?_
  rw [Polynomial.map_taylor, Nodes.basis, Nodes.expand, mul_left_comm, ← Nodes.point, PowerSeries.mul_inv_cancel, mul_one]
  · exact .coe _
  · simpa [Nodes.point, Polynomial.aeval_algebraMap_apply] using ((D.unit j).map (algebraMap ℤ_[p] ℂ_[p])).ne_zero

end PCurvatureTheory.Diag.Theta
