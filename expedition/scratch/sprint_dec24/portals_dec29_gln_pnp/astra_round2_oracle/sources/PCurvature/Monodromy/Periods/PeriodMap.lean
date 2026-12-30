import PCurvature.Monodromy.Periods.Forms

noncomputable section
namespace PCurvatureTheory.Monodromy.Periods
open Matrix Polynomial
variable {F r : Type} [Field F] [Fintype r] [DecidableEq r] {P : Finset ℂ} {M v : Cochain P (Matrix r r ℂ)} {Y : Chart P → ℂ → Matrix r r ℂ}

theorem exists_map {S : Sys ℂ r} (h : S.Frames M Y) : ∃ (m : ℕ) (per : Matrix r r ℂ[X] →ₗ[ℂ] _ ⧸ coboundaries M),
    (∀ B v, (form (S.q ^ (m + 1)) B, v) ∈ periods S M Y → per B = (coboundaries M).mkQ v) ∧
      ∀ n B v, (form (S.q ^ (n + 1)) B, v) ∈ periods S M Y → (coboundaries M).mkQ v ∈ LinearMap.range per := by
  choose p hp using fun m => exists_mem_periods h (m + 1)
  have eq (m B v) (hv : (form (S.q ^ (m + 1)) B, v) ∈ periods S M Y) : (coboundaries M).mkQ (p m B) = (coboundaries M).mkQ v :=
    (Submodule.Quotient.eq _).2 (sub_mem_coboundaries h (hp m B) hv)
  let per (m) : Matrix r r ℂ[X] →ₗ[ℂ] _ ⧸ coboundaries M :=
    { toFun B := (coboundaries M).mkQ (p m B)
      map_add' B B' := by rw [← map_add]; exact eq _ _ _ (by simpa using (periods S M Y).add_mem (hp m B) (hp m B'))
      map_smul' c B := by rw [RingHom.id_apply, ← map_smul]; exact eq _ _ _ (by simpa using (periods S M Y).smul_mem c (hp m B)) }
  have mem {m n} (le : n ≤ m) (B v) (hv : (form (S.q ^ (n + 1)) B, v) ∈ periods S M Y) : (coboundaries M).mkQ v ∈ LinearMap.range (per m) := by
    obtain ⟨d, rfl⟩ := exists_add_of_le le
    exact ⟨S.q ^ d • B, eq _ _ _ (by rwa [form_raise])⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance
    ⟨fun m => LinearMap.range (per m), by rintro n m le _ ⟨B, rfl⟩; exact mem le _ _ (hp n B)⟩
  exact ⟨m, per m, eq m, fun n B v hv => (hm (m + n) (by omega)).ge (mem (by omega) B v hv)⟩

theorem span_eq_top (ι : F →+* ℂ) : Submodule.span ℂ (Set.range fun B : Matrix r r F[X] => B.map (Polynomial.map ι)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun B => ?_
  rw [matrix_eq_sum_single B]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  induction B a b using Polynomial.induction_on' with
  | add p q hp hq => rw [single_add]; exact add_mem hp hq
  | monomial n c =>
    have : single a b (monomial n c) = c • (single a b (monomial n (1 : F))).map (Polynomial.map ι) :=
      Matrix.ext fun i j => by by_cases e : a = i ∧ b = j <;> simp [single_apply, e, smul_monomial]
    exact this ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨_, rfl⟩)

omit [Fintype r] [DecidableEq r] in
theorem raise_map (ι : F →+* ℂ) (S : Sys F r) (m : ℕ) : (raise S m).map ι = raise (S.map ι) m := by
  simp only [raise, Sys.scale, Sys.map, Sys.mk.injEq]
  exact ⟨by simp, Matrix.ext fun _ _ => by simp⟩

open scoped Matrix.Norms.Operator in
theorem mem_of_exact (ι : F →+* ℂ) {S : Sys F r} (h : (S.map ι).Frames M Y) {m : ℕ} {B f : Matrix r r F[X]} {g : F[X]} (hg : g ≠ 0)
    (hv : (form ((S.map ι).q ^ (m + 1)) (B.map (Polynomial.map ι)), v) ∈ periods (S.map ι) M Y)
    (e : g ^ 2 • B = (raise S m).q • (g • f.map derivative - derivative g • f) + g • (f * (raise S m).A - (raise S m).A * f)) :
    v ∈ coboundaries M := by
  refine mem_coboundaries h hv (f.map (Polynomial.map ι)) (g := g.map ι) (by simpa) fun z hq hz =>
    ((((g.map ι).hasDerivAt z).inv hz).smul (hasDerivAt_eval (f.map (Polynomial.map ι)) z)).congr_deriv ?_
  let φ := (evalRingHom z).comp (mapRingHom ι)
  let ev : Matrix r r F[X] →+* Matrix r r ℂ := φ.mapMatrix
  have sm (p : F[X]) (X) : ev (p • X) = φ p • ev X := by ext; simp [ev]
  have d : ((f.map (Polynomial.map ι)).map derivative).map (eval z) = ev (f.map derivative) := by ext; simp [ev, φ]
  change φ S.q ≠ 0 at hq
  change φ g ≠ 0 at hz
  replace e := congrArg ev e
  simp only [raise, Sys.scale, map_add, map_sub, map_mul, map_pow, sm] at e
  rw [d, form_apply (_ ^ _), eval_pow, derivative_map]
  change (φ g)⁻¹ • ev (f.map derivative) + (-φ (derivative g) / φ g ^ 2) • ev f =
    (φ S.q ^ (m + 1))⁻¹ • ev B + ((φ S.q)⁻¹ • ev S.A) * ((φ g)⁻¹ • ev f) - ((φ g)⁻¹ • ev f) * ((φ S.q)⁻¹ • ev S.A)
  rw [(eq_inv_smul_iff₀ (pow_ne_zero 2 hz)).2 e]
  simp only [smul_mul_assoc, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

end PCurvatureTheory.Monodromy.Periods
