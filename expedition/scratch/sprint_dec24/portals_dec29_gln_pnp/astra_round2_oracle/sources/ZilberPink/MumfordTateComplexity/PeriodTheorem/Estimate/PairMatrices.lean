import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Casts

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ap {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ vc x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (vc x) (vc y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (vc x)) (i, j)

omit [DecidableEq ι] in
theorem vc_ap (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : vc (qr (ap P x)) = qr P *ᵥ vc (qr x) := by
  ext p
  simp [vc, qr, ap, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem intMatrixToRat_ap (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : zq (ap P x) = ap (zq P) (zq x) := by
  ext i j
  simp [vc, zq, ap, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem ap_smul (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : ap (c • P) x = c • ap P x := by
  ext i j
  exact congrFun (smul_mulVec c P (vc x)) (i, j)

omit [DecidableEq ι] in
theorem clear_den (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = zq z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def bl {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem ap_eq_sum_bl_mul (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    ap P x i' j' = ∑ j, (bl P j' j * x) i' j := by
  simp only [ap, bl, vc, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem bl_comm_of_bd_comm {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : bd J * P = P * bd J) (j' j : ι) :
    J * bl P j' j = bl P j' j * J := by
  ext i' i
  simpa [bd, bl, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem e4 (d5 : D5) (r1 : R1) (e1 : E1) : E4 := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C pol hE X0 hJ env => ?_⟩
  obtain ⟨W, ⟨⟨w1, w2, -⟩, -⟩, eW⟩ := env.least
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := e1 _ _ W X ((d5 ι E J 0).2.1 pol) ((d5 ι E J 0).2.2.1 hE) (fun p q => by
    rw [bd, blockDiagonal_apply]
    split_ifs
    exacts [hJ _ _, abs_zero.trans_le X0]) w1 w2
  obtain ⟨e, Q, e0, hQ⟩ := clear_den P
  have fix : ∀ x ∈ C, ap P x = x := fun x hx => qr_inj (Matrix.ext fun i j =>
    congrFun ((vc_ap P x).trans (p2 _ ((eW _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • ap P (zq z) = zq (ap Q z) := fun z => by rw [intMatrixToRat_ap, ← hQ, ap_smul]
  refine ⟨ap P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((eW _).1 (vc_ap P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := p3 (vc (qr x)) (vc (qr y))
    rw [← vc_ap, ← vc_ap, om_bd_vc_eq_trace d5, om_bd_vc_eq_trace d5] at this
    exact_mod_cast this
  · convert p5 (a, b) (i, j)
    simp [ap, vc, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : bd J * qr (zq Q) = qr (zq Q) * bd J := by
      have : qr (zq Q) = (e : ℝ) • qr P := by
        rw [← hQ]
        ext p q
        simp [qr]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show bd J * qr P = _ from p4]
    have q1 : ap Q 1 = (e : ℤ) • 1 := eq_of_zq_eq (by rw [← int, cast_smul_compat, intMatrixToRat_one, fix 1 C.one_mem, Int.cast_natCast])
    have dv : ∀ i j, (e : ℤ) * N ∣ (ap Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * bl Q j l) i l := by
        rw [show (e : ℤ) • u = u * ap Q 1 by rw [q1, Matrix.mul_smul, mul_one], mul_apply]
        simp only [ap_eq_sum_bl_mul, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, ap_eq_sum_bl_mul, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (bl Q j l) (bl_comm_of_bd_comm c1 j l) i l)
    choose m hm using dv
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← cast_smul_compat]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end MumfordTateComplexity
