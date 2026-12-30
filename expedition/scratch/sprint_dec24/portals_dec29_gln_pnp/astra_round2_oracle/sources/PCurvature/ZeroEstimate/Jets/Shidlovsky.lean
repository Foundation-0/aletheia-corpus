import PCurvature.Basic.GaugeTransformation

noncomputable section

namespace PCurvatureTheory

open Polynomial Matrix
open scoped PowerSeries

variable {K ι ν : Type*} [Field K] [Fintype ι]

namespace Zero.Jets

def theta (q : K[X]) : Derivation K K⟦X⟧ K⟦X⟧ := (q : K⟦X⟧) • PowerSeries.derivative (R := K)

theorem theta_apply (q : K[X]) (y : K⟦X⟧) : theta q y = q * PowerSeries.derivative y := rfl

theorem iterate_sum (q : K[X]) (k : ℕ) (s : Finset ν) (c : ν → K) (y : ν → K⟦X⟧) :
    (theta q)^[k] (∑ i ∈ s, c i • y i) = ∑ i ∈ s, c i • (theta q)^[k] (y i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul]

theorem dvd_iterate (q : K[X]) {n k : ℕ} {y : K⟦X⟧} (h : PowerSeries.X ^ (n + k) ∣ y) : PowerSeries.X ^ n ∣ (theta q)^[k] y := by
  induction k generalizing y with
  | zero => exact h
  | succ k ih =>
    refine ih (y := theta q y) (Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_) (q : K⟦X⟧))
    change PowerSeries.coeff m (PowerSeries.derivative y) = 0
    rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.1 h _ (by omega), zero_mul]

def step (S : Sys K ι) (h : ι → K[X]) (j : ι) : K[X] := S.q * derivative (h j) + ∑ i, h i * S.A i j

theorem coe_sum (s : Finset ν) (p : ν → K[X]) : ((∑ i ∈ s, p i : K[X]) : K⟦X⟧) = ∑ i ∈ s, (p i : K⟦X⟧) :=
  map_sum coeToPowerSeries.ringHom p s

theorem theta_row (S : Sys K ι) (h : ι → K[X]) (y : ι → K⟦X⟧) : theta S.q (∑ i, (h i : K⟦X⟧) * y i) =
    ∑ i, (step S h i : K⟦X⟧) * y i + ∑ i, (h i : K⟦X⟧) * (theta S.q (y i) - ∑ j, (S.A i j : K⟦X⟧) * y j) := by
  simp only [map_sum, Derivation.leibniz, step, Polynomial.coe_add, Polynomial.coe_mul, coe_sum, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [theta_apply, PowerSeries.derivative_coe, mul_comm (y _), mul_assoc]
  ring

variable [DecidableEq ι]

theorem natDegree_step (S : Sys K ι) {h : ι → K[X]} {M : ℕ} (hM : ∀ i, (h i).natDegree ≤ M) (k : ℕ) (i : ι) :
    ((step S)^[k] h i).natDegree ≤ M + k * S.deg := by
  induction k generalizing i with
  | zero => simpa using hM i
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, ← add_assoc]
    refine natDegree_add_le_of_degree_le ?_ (natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le_of_le (ih j) (S.natDegree_A_lt j i).le)
    rw [mul_comm]
    exact natDegree_mul_le_of_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (ih i))) S.natDegree_q_lt.le

theorem natDegree_det_le {P : Matrix ι ι K[X]} {M : ℕ} (h : ∀ i j, (P i j).natDegree ≤ M) : P.det.natDegree ≤ Fintype.card ι * M := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => h _ _

variable [CharZero K]

theorem iterate_row (S : Sys K ι) (h : ι → K[X]) (j : ι) (k : ℕ) :
    (theta S.q)^[k] (∑ i, (h i : K⟦X⟧) * S.fund i j) = ∑ i, ((step S)^[k] h i : K⟦X⟧) * S.fund i j := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, theta_row]
    simpa [theta_apply, Sys.solves_iff.1 S.solves_fund] using ih _

theorem constantCoeff_iterate_row (S : Sys K ι) (h : ι → K[X]) (j : ι) (k : ℕ) :
    PowerSeries.constantCoeff ((theta S.q)^[k] (∑ i, (h i : K⟦X⟧) * S.fund i j)) = ((step S)^[k] h j).coeff 0 := by
  simp [iterate_row, S.constantCoeff_fund_apply, one_apply]

theorem dvd_of_iterate {q : K[X]} (hq : IsUnit (q : K⟦X⟧)) {W : ℕ} {y : K⟦X⟧}
    (h : ∀ k < W, PowerSeries.constantCoeff ((theta q)^[k] y) = 0) : PowerSeries.X ^ W ∣ y := by
  induction W generalizing y with
  | zero => simp
  | succ W ih =>
    have := ih (y := theta q y) fun k hk => h (k + 1) (by omega)
    rw [theta_apply, hq.dvd_mul_left] at this
    rw [PowerSeries.X_pow_dvd_iff] at this ⊢
    rintro (_ | m) hm
    · simpa using h 0 hm
    · simpa [PowerSeries.coeff_derivative, Nat.cast_add_one_ne_zero] using this m (by omega)

theorem wronski {q : K[X]} (hq : q ≠ 0) {g : ν → K⟦X⟧} (hg : LinearIndependent K g) (s : Finset ν) (a : ν → K⟦X⟧)
    (h : ∀ k < s.card, ∑ j ∈ s, (theta q)^[k] (g j) * a j = 0) : ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.induction generalizing a with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    suffices h0 : a i = 0 from Finset.forall_mem_insert .. |>.2 ⟨h0, ih a fun k hk => by simpa [hi, h0] using h k (by omega)⟩
    by_contra h0
    have hb := ih (fun j => a i * theta q (a j) - theta q (a i) * a j) fun k hk => by
      have : ∑ j ∈ insert i s, (theta q)^[k] (g j) * (a i * theta q (a j) - theta q (a i) * a j) =
          a i * (theta q (∑ j ∈ insert i s, (theta q)^[k] (g j) * a j) - ∑ j ∈ insert i s, (theta q)^[k + 1] (g j) * a j) -
            theta q (a i) * ∑ j ∈ insert i s, (theta q)^[k] (g j) * a j := by
        simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Function.iterate_succ_apply', Derivation.leibniz, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h k (by omega), h (k + 1) (by omega), Finset.sum_insert hi, map_zero] at this
      linear_combination this
    have hc : ∀ j ∈ insert i s, ∃ c, a j = a i * PowerSeries.C c := Finset.forall_mem_insert .. |>.2 ⟨⟨1, by simp⟩, fun j hj =>
      Tameness.exists_const h0 (mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.2 hq) (by
        have := hb j hj
        simp only [theta_apply] at this
        linear_combination this))⟩
    choose! c hc using hc
    have : a i * ∑ j ∈ insert i s, c j • g j = 0 := by
      rw [← h 0 (by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hc j hj, PowerSeries.smul_eq_C_mul, Function.iterate_zero_apply]; ring
    have := linearIndependent_iff'.1 hg _ c ((mul_eq_zero.1 this).resolve_left h0) i (by simp)
    exact h0 (by simpa [this] using hc i (by simp))

end Zero.Jets

open Zero.Jets

variable [DecidableEq ι] [CharZero K]

theorem Sys.shidlovsky (S : Sys K ι) {y : ι → K⟦X⟧} (hy : ∀ i, (S.q : K⟦X⟧) * PowerSeries.derivative (y i) = ∑ j, (S.A i j : K⟦X⟧) * y j)
    {h : ι → K[X]} {M : ℕ} (hM : ∀ i, (h i).natDegree ≤ M)
    (hd : PowerSeries.X ^ (Fintype.card ι * (M + Fintype.card ι * S.deg + 1)) ∣ ∑ i, (h i : K⟦X⟧) * y i) : ∑ i, (h i : K⟦X⟧) * y i = 0 := by
  classical
  let f (j : ι) := ∑ i, (h i : K⟦X⟧) * S.fund i j
  have hf : ∑ i, (h i : K⟦X⟧) * y i ∈ Submodule.span K (Set.range f) := by
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun j => PowerSeries.constantCoeff (y j), ?_⟩
    simp only [f, Finset.smul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have : y i = ∑ j, S.fund i j * PowerSeries.C (PowerSeries.constantCoeff (y j)) :=
      congrFun₂ (Sys.Solves.eq_fund_mul (S := S) (Y := .of fun i (_ : Unit) => y i) (Sys.solves_iff.2 fun i _ => hy i)) i ()
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.smul_eq_C_mul]; ring
  obtain ⟨ν, a, ha, hs, hg⟩ := exists_linearIndependent' K f
  have := Fintype.ofInjective a ha
  have hν := Fintype.card_le_of_injective a ha
  let o := Fintype.equivFin ν
  let G : Matrix ν ν K⟦X⟧ := .of fun k j => (theta S.q)^[o k] (f (a j))
  let P : Matrix ν ι K[X] := .of fun k => (step S)^[o k] h
  have hG : G.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun j => wronski S.q_ne_zero hg .univ v (fun k hk => ?_) j (by simp))
    simpa [G, mulVec, dotProduct] using congrFun e (o.symm ⟨k, hk⟩)
  have comb (z) (hz : z ∈ Submodule.span K (Set.range f)) : ∃ c : ν → K, ∑ j, c j • f (a j) = z :=
    (Submodule.mem_span_range_iff_exists_fun K).1 (hs.ge hz)
  have hGc (c : ν → K) (k) : (theta S.q)^[o k] (∑ j, c j • f (a j)) = (G *ᵥ fun j => PowerSeries.C (c j)) k := by
    rw [iterate_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.smul_eq_C_mul, mul_comm]; rfl
  choose c hc using fun j => comb (f j) (Submodule.subset_span ⟨j, rfl⟩)
  have hc1 (j k) : c (a j) k = (1 : Matrix ν ν K) k j :=
    Fintype.linearIndependent_iffₛ.1 hg (c (a j)) (fun k => (1 : Matrix ν ν K) k j) (by simp [hc, one_apply]) k
  obtain ⟨Z, hZ⟩ := S.isUnit_fund.exists_right_inv
  have hZ0 (i j) : PowerSeries.constantCoeff (Z i j) = if i = j then 1 else 0 := by
    simpa [mul_apply, S.constantCoeff_fund_apply, one_apply] using congrArg PowerSeries.constantCoeff (congrFun₂ hZ i j)
  let E : Matrix ν ι K⟦X⟧ := .of fun k j => PowerSeries.C (c j k)
  have hP : P.map (fun p : K[X] => (p : K⟦X⟧)) * S.fund = G * E :=
    Matrix.ext fun k j => (iterate_row S h j (o k)).symm.trans (by have := hGc (c j) k; rwa [hc] at this)
  have hdet : ((P.submatrix id a).det : K⟦X⟧) = G.det * ((E * Z).submatrix id a).det := by
    have : P.map (fun p : K[X] => (p : K⟦X⟧)) = G * (E * Z) := by rw [← Matrix.mul_assoc, ← hP, Matrix.mul_assoc, hZ, Matrix.mul_one]
    rw [← det_mul]
    exact (RingHom.map_det coeToPowerSeries.ringHom (P.submatrix id a)).trans (congrArg (fun Q => (Q.submatrix id a).det) this)
  have hu : PowerSeries.constantCoeff ((E * Z).submatrix id a).det = 1 := by
    rw [RingHom.map_det, ← det_one (n := ν)]
    congr 1
    ext k j
    simp [E, mul_apply, hZ0, hc1]
  obtain ⟨v, hv⟩ := comb _ hf
  rw [← hv] at hd ⊢
  refine Finset.sum_eq_zero fun j _ => smul_eq_zero_of_left (not_not.1 fun hj => ?_) _
  have hdvd : PowerSeries.X ^ (Fintype.card ι * (M + Fintype.card ι * S.deg) + 1) ∣ G.det := by
    have : G.det * PowerSeries.C (v j) = (G.adjugate *ᵥ G *ᵥ fun j => PowerSeries.C (v j)) j := by simp [adjugate_mul, smul_mulVec]
    rw [← ((Ne.isUnit hj).map PowerSeries.C).dvd_mul_right, this]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    rw [← hGc]
    exact dvd_iterate _ ((pow_dvd_pow _ (by have := (o k).2; rw [mul_add_one]; omega)).trans hd)
  have hdeg : (P.submatrix id a).det.natDegree ≤ Fintype.card ι * (M + Fintype.card ι * S.deg) :=
    (natDegree_det_le fun k i => (natDegree_step S hM (o k) (a i)).trans (by have := (o k).2; gcongr; omega)).trans (Nat.mul_le_mul_right _ hν)
  have h0 := PowerSeries.X_pow_dvd_iff.1 (hdvd.trans (Dvd.intro _ hdet.symm)) _ (Nat.lt_succ_of_le hdeg)
  rw [Polynomial.coeff_coe, coeff_natDegree, leadingCoeff_eq_zero] at h0
  rw [h0, Polynomial.coe_zero, zero_eq_mul] at hdet
  simp [hdet.resolve_left hG] at hu

theorem shidlovsky {q : K[X]} (hq : q.coeff 0 ≠ 0) {y : ι → K⟦X⟧} (hy : ∀ i, (q : K⟦X⟧) * PowerSeries.derivative (y i) ∈ Submodule.span K[X] (Set.range y)) :
    ∃ C, ∀ (M : ℕ) (h : ι → K[X]), (∀ i, (h i).natDegree ≤ M) → PowerSeries.X ^ (Fintype.card ι * M + C) ∣ ∑ i, (h i : K⟦X⟧) * y i →
      ∑ i, (h i : K⟦X⟧) * y i = 0 := by
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (hy i)
  let S : Sys K ι := ⟨q, .of A, hq.isUnit⟩
  refine ⟨Fintype.card ι * (Fintype.card ι * S.deg + 1), fun M h hM hd => S.shidlovsky (fun i => ?_) hM (by rwa [add_assoc, mul_add])⟩
  simpa only [S, of_apply, Fund.poly_smul] using (hA i).symm

theorem independent_jets {q : K[X]} (hq : q.coeff 0 ≠ 0) {y : ι → K⟦X⟧} (hy : ∀ i, (q : K⟦X⟧) * PowerSeries.derivative (y i) ∈ Submodule.span K[X] (Set.range y))
    (h : LinearIndependent K[X] y) : ∃ C, ∀ M W, C * M ≤ W →
      LinearIndependent K fun (x : ι × Fin M) (o : Fin W) => PowerSeries.constantCoeff ((theta q)^[o] (PowerSeries.X ^ (x.2 : ℕ) * y x.1)) := by
  obtain ⟨C, hC⟩ := shidlovsky hq hy
  refine ⟨Fintype.card ι + C, fun M W hW => Fintype.linearIndependent_iff.2 fun c hc x => ?_⟩
  let p (i : ι) : K[X] := ∑ j : Fin M, c (i, j) • X ^ (j : ℕ)
  have e : ∑ i, (p i : K⟦X⟧) * y i = ∑ x : ι × Fin M, c x • (PowerSeries.X ^ (x.2 : ℕ) * y x.1) := by
    simp [p, coe_sum, Fintype.sum_prod_type, Finset.sum_mul]
  have := hC M p (fun i => natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (by simp)) <|
    dvd_of_iterate (q := q) (by simpa [PowerSeries.isUnit_iff_constantCoeff]) fun k hk => by
      rw [e, iterate_sum, map_sum]
      simpa using congrFun hc ⟨k, by have := Nat.le_mul_of_pos_right C x.2.pos; rw [add_mul] at hW; omega⟩
  have := Fintype.linearIndependent_iff.1 h p (by simpa only [Fund.poly_smul]) x.1
  simpa [p, coeff_X_pow, Fin.val_inj] using congrArg (coeff · x.2) this

end PCurvatureTheory
