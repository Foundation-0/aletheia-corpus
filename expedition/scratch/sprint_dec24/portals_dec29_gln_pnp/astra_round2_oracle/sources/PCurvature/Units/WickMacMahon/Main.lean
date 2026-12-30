import PCurvature.Units.WickMacMahon.WickSeries

namespace PCurvatureTheory.Diag.Action
open Wick Finset
open scoped Nat
variable {k s p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)]

theorem mem_rankOne {S : Type*} [CommRing S] [Algebra ℚ S] (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S) (N : ℕ) :
    ((rem L N).coeff k, grad L N) ∈ rankOne L := by
  obtain h | h := lt_or_ge N k
  · simpa [rem_small L h.le, h.ne'] using show (0, 0) ∈ rankOne L from zero_mem _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Submodule.smul_mem_iff _ (show (n ! : ℚ) ≠ 0 by positivity), Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul S, Prod.smul_mk]
  convert moments_mem L n using 2
  · exact (master L n).1.symm
  · cases n
    · simp [rem_small L le_rfl]
    · simp [(master L _).2, smul_smul, Nat.factorial_succ, add_assoc]

open Polynomial Matrix in
theorem tame_res {B : Matrix (Fin s) (Fin s) ℤ_[p]} (hB : IsUnit B.det) (i j) : Tame (ι := Unit) (res (B.map (algebraMap _ ℂ_[p])) i j) := by
  let A : Matrix _ _ ℤ_[p][X] := (X : ℤ_[p][X]) • (1 : Matrix _ _ ℤ_[p]).map C + B.map C
  let f := coeToPowerSeries.ringHom.comp (mapRingHom (algebraMap ℤ_[p] ℂ_[p]))
  have h0 : IsUnit (A.det.coeff 0) := by rwa [coeff_det_X_add_C_zero]
  have e : res (B.map (algebraMap _ ℂ_[p])) = (f.mapMatrix A)⁻¹ := by
    rw [res]; congr 1; ext a b : 1; by_cases h : a = b <;> simp [A, f, h]
  have hu : IsUnit (f.mapMatrix A).det := by
    rw [← f.map_det, PowerSeries.isUnit_iff_constantCoeff]
    simpa [f, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0.map (algebraMap _ ℂ_[p])
  refine tame_rational h0 (P := A.adjugate i j) ?_
  change (f A.det • res _) i j = f.mapMatrix A.adjugate i j
  rw [e, f.map_det, f.map_adjugate, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]

theorem geo_shift {ι : Type} [Fintype ι] {F : ℕ × ℕ → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} (k : ℕ) (h0 : ∀ N e, N < k → F (N, e) = 0)
    (h : GeoOp fun z : ℕ × ℕ => F (k + z.1, z.2)) : GeoOp F := by
  refine (GeoOp.sum_range (F := fun (z : ℕ × ℕ) n => if k + n = z.1 then F (k + n, z.2) else 0) (Lin.id.fst.add (.const 1))
    (.ite (by fun_prop) (h.comp (Lin.id.snd.prodMk Lin.id.fst.snd)) .zero)).congr fun ⟨N, e⟩ => ?_
  obtain h | h := lt_or_ge N k
  · exact (sum_eq_zero fun n _ => ite_eq_right (by simp only; omega)).trans (h0 N e h).symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    simp

open MvPolynomial in
theorem geo_top (γ : Fin s → ℤ_[p]) {B : Matrix (Fin s) (Fin s) ℤ_[p]} (hB : IsUnit B.det) :
    GeoOp fun z : ℕ × ℕ => (z.1.factorial : ℂ_[p])⁻¹ • op (PowerSeries.coeff z.2
      ((rem (lax (k + 1) (dworkPi p) (algebraMap _ ℂ_[p] ∘ γ) (res (B.map (algebraMap _ ℂ_[p])))) z.1).coeff k)) := by
  have hρ := tame_res hB
  generalize res (B.map (algebraMap _ ℂ_[p])) = ρ at hρ
  let J := Fin (k + 1) × Fin (k + 1) × Option (Fin s × Fin s × Bool)
  let μ (z : J) : Fin (k + 1) ⊕ Fin (k + 1) →₀ ℕ := .single (.inl z.2.1) 1 + .single (.inr z.1) 1
  let m (z : J) : (Fin (k + 1) × Fin s) ⊕ (Fin (k + 1) × Fin s) →₀ ℕ :=
    z.2.2.elim 0 fun t => .single (.inl (z.2.1, t.1)) 1 + if t.2.2 then .single (.inr (z.1, t.2.1)) 1 else 0
  let r (z : J) : PowerSeries ℂ_[p] :=
    z.2.2.elim (.C (algebraMap ℤ_[p] _ (if (z.1 : ℕ) = z.2.1 + 1 then 1 else 0))) fun t =>
      .C (algebraMap _ _ (if t.2.2 then 1 else if z.1 = 0 then γ t.2.1 else 0)) * ρ t.2.1 t.1
  have hr : ∀ z, Tame (ι := Unit) (r z) := by
    rintro ⟨a, b, _ | t⟩
    exacts [.C _, .mul (.C _) (hρ _ _)]
  have e : ∑ j, monomial (μ j) (PowerSeries.C (monomial (m j) (dworkPi p / dworkPi p ^ ∑ i, m j (.inr i))) * (r j).map C) =
      form (lax (k + 1) (dworkPi p) (algebraMap _ ℂ_[p] ∘ γ) ρ) := by
    rw [form, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun b _ => ?_)
    simp only [μ, X, monomial_mul_monomial, C_mul_monomial, mul_one, ← map_sum]
    congr 1
    simp only [Fintype.sum_option, lax, Matrix.add_apply, Matrix.mul_apply, sum_mul]
    congr 1
    · simp [m, r, twist]; split_ifs <;> simp
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun j _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => ?_))
    simp [m, r, create, loweringSymbolMatrix, Finsupp.single_apply, dworkPi_ne_zero, monomial_single_add, ← C_mul_X_eq_monomial]
    split_ifs <;> simp <;> ring
  have h := geo_wick μ m r hr (by simp [μ, Finsupp.single_apply]) k
  rw [e] at h
  refine geo_shift k (fun N e hN => by simp [rem_small _ hN.le, hN.ne']) (h.congr fun z => ?_)
  simp [top_eq, map_rat_smul, mul_smul, ← Rat.cast_smul_eq_qsmul ℂ_[p] (_ : ℚ) (op _)]

end PCurvatureTheory.Diag.Action
