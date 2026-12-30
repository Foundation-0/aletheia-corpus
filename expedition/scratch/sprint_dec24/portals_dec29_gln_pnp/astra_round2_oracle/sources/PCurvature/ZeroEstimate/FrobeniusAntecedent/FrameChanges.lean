import PCurvature.Basic.Operations
import PCurvature.ZeroEstimate.FrobeniusAntecedent.HasseDerivatives

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open Polynomial Matrix
open scoped PowerSeries
variable {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] {D D' M M' p : ℕ}
set_option linter.unusedSectionVars false

def up : Matrix ι ι R[X] →+* Matrix ι ι R⟦X⟧ := coeToPowerSeries.ringHom.mapMatrix

@[simp] theorem up_apply (H : Matrix ι ι R[X]) (a b : ι) : up H a b = H a b := rfl

theorem up_smul (g : R[X]) (H : Matrix ι ι R[X]) : up (g • H) = (g : R⟦X⟧) • up H := by ext a b : 2; simp

def ex (hp : p ≠ 0) : Matrix ι ι R⟦X⟧ →+* Matrix ι ι R⟦X⟧ := (PowerSeries.expand p hp).toRingHom.mapMatrix

@[simp] theorem ex_apply (hp : p ≠ 0) (Y : Matrix ι ι R⟦X⟧) (a b : ι) : ex hp Y a b = PowerSeries.expand p hp (Y a b) := rfl

theorem ex_smul (hp : p ≠ 0) (g : R⟦X⟧) (Y : Matrix ι ι R⟦X⟧) : ex hp (g • Y) = PowerSeries.expand p hp g • ex hp Y := by ext a b : 2; simp

theorem ex_up (hp : p ≠ 0) (H : Matrix ι ι R[X]) : ex hp (up H) = up (H.map (expand R p)) := by ext a b : 2; simp [Fund.coe_expand p hp]

def Deg (H : Matrix ι ι R[X]) (D : ℕ) : Prop := ∀ a b, (H a b).natDegree ≤ D

namespace Deg
variable {H K : Matrix ι ι R[X]}

theorem mono (h : Deg H D) (le : D ≤ D') : Deg H D' := fun a b => (h a b).trans le

theorem add (h : Deg H D) (k : Deg K D) : Deg (H + K) D := fun a b => natDegree_add_le_of_degree_le (h a b) (k a b)

theorem smul {g : R[X]} (hg : g.natDegree ≤ D) (h : Deg H D') : Deg (g • H) (D + D') := fun a b => natDegree_mul_le_of_le hg (h a b)

theorem mul (h : Deg H D) (k : Deg K D') : Deg (H * K) (D + D') := fun a b =>
  natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le_of_le (h a c) (k c b)

theorem map (h : Deg H D) (f : R →+* R') : Deg (H.map (Polynomial.map f)) D := fun a b => natDegree_map_le.trans (h a b)

theorem expand (h : Deg H D) (p : ℕ) : Deg (H.map (expand R p)) (D * p) := fun a b =>
  (natDegree_expand p _).trans_le (Nat.mul_le_mul_right p (h a b))

theorem det (h : Deg H D) : H.det.natDegree ≤ Fintype.card ι * D := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ => h _ _

theorem adjugate (h : Deg H D) : Deg H.adjugate (Fintype.card ι * D) := fun a b => by
  rw [adjugate_apply]
  refine det fun c d => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h c d]

end Deg

def Over (Y : Matrix ι ι R⟦X⟧) (D M : ℕ) (Z : Matrix ι ι R⟦X⟧) : Prop := ∃ H E, Deg H D ∧ Z = up H * Y + (PowerSeries.X ^ M : R⟦X⟧) • E

variable {Y Z U : Matrix ι ι R⟦X⟧}

theorem over_iff : Over Y D M Z ↔ ∃ H, Deg H D ∧ ∀ a b, PowerSeries.X ^ M ∣ Z a b - (up (R := R) H * Y : Matrix ι ι R⟦X⟧) a b := by
  refine exists_congr fun H => ⟨fun ⟨E, h, e⟩ => ⟨h, fun a b => by simp [e]⟩, fun ⟨h, e⟩ => ?_⟩
  choose E e using e
  exact ⟨.of E, h, by ext a b : 2; simp [← e]⟩

theorem det_zero {H : Matrix ι ι R[X]} {E : Matrix ι ι R⟦X⟧} (e : Z = up H * Y + (PowerSeries.X ^ M : R⟦X⟧) • E) (hM : M ≠ 0)
    (hY : Y.map (PowerSeries.constantCoeff (R := R)) = 1) (hZ : Z.map (PowerSeries.constantCoeff (R := R)) = 1) : H.det.coeff 0 = 1 := by
  have : Z.map (PowerSeries.constantCoeff (R := R)) = constantCoeff.mapMatrix H * Y.map (PowerSeries.constantCoeff (R := R)) := by
    ext a b; simp [e, mul_apply, hM]
  rw [hY, hZ, mul_one] at this
  rw [← constantCoeff_apply, RingHom.map_det, ← this, det_one]

namespace Over

theorem mono (h : Over Y D M Z) (hD : D ≤ D') (hM : M' ≤ M) : Over Y D' M' Z := by
  obtain ⟨H, h, e⟩ := over_iff.1 h
  exact over_iff.2 ⟨H, h.mono hD, fun a b => (pow_dvd_pow _ hM).trans (e a b)⟩

theorem congr (h : Over Y D M Z) (k : ∀ a b, PowerSeries.X ^ M ∣ U a b - Z a b) : Over Y D M U := by
  obtain ⟨H, h, e⟩ := over_iff.1 h
  exact over_iff.2 ⟨H, h, fun a b => by simpa using (k a b).add (e a b)⟩

theorem sum {α : Type*} {s : Finset α} {Z : α → Matrix ι ι R⟦X⟧} (h : ∀ i ∈ s, Over Y D M (Z i)) : Over Y D M (∑ i ∈ s, Z i) := by
  refine Finset.sum_induction _ _ ?_ ⟨0, 0, fun a b => by simp, by simp⟩ h
  rintro _ _ ⟨H, E, h, rfl⟩ ⟨K, G, k, rfl⟩
  exact ⟨H + K, E + G, h.add k, by rw [map_add, add_mul, smul_add, add_add_add_comm]⟩

theorem trans (h : Over Y D M Z) (k : Over Z D' M U) : Over Y (D' + D) M U := by
  obtain ⟨H, E, h, rfl⟩ := h
  obtain ⟨K, G, k, rfl⟩ := k
  exact ⟨K * H, up K * E + G, k.mul h, by rw [map_mul, mul_add, mul_assoc, Matrix.mul_smul, smul_add, add_assoc]⟩

theorem mul {K : Matrix ι ι R[X]} (h : Over Y D M Z) (k : Deg K D') : Over Y (D' + D) M (up K * Z) := h.trans ⟨K, 0, k, by simp⟩

theorem smul {g : R[X]} (h : Over Y D M Z) (hg : g.natDegree ≤ D') : Over Y (D' + D) M ((g : R⟦X⟧) • Z) := by
  obtain ⟨H, E, h, rfl⟩ := h
  exact ⟨g • H, (g : R⟦X⟧) • E, h.smul hg, by rw [up_smul, Matrix.smul_mul, smul_add, smul_comm]⟩

theorem scale (h : Over Y D M Z) (g : R⟦X⟧) : Over (g • Y) D M (g • Z) := by
  obtain ⟨H, E, h, rfl⟩ := h
  exact ⟨H, g • E, h, by rw [Matrix.mul_smul, smul_add, smul_comm]⟩

theorem map (h : Over Y D M Z) (f : R →+* R') : Over (Y.map (PowerSeries.map f)) D M (Z.map (PowerSeries.map f)) := by
  obtain ⟨H, E, h, rfl⟩ := h
  exact ⟨_, E.map (PowerSeries.map f), h.map f, by ext a b : 2; simp [mul_apply]⟩

theorem symm (h : Over Y D M Z) (hM : M ≠ 0) (hY : Y.map (PowerSeries.constantCoeff (R := R)) = 1) (hZ : Z.map (PowerSeries.constantCoeff (R := R)) = 1) :
    ∃ Δ : R[X], Δ.coeff 0 = 1 ∧ Δ.natDegree ≤ Fintype.card ι * D ∧ Over Z (Fintype.card ι * D) M ((Δ : R⟦X⟧) • Y) := by
  obtain ⟨H, E, h, e⟩ := h
  refine ⟨H.det, det_zero e hM hY hZ, h.det, _, -(up H.adjugate * E), h.adjugate, ?_⟩
  rw [e, mul_add, ← mul_assoc, ← map_mul, adjugate_mul, up_smul]
  simp

theorem hasse {Q : R⟦X⟧} (h : Over Y D (M + p) Z) (hY : ∀ i ≤ p, Over Y D' M (Q • Y.map (hasse i))) : Over Y (D + D') M (Q • Z.map (hasse p)) := by
  obtain ⟨H, h, e⟩ := over_iff.1 h
  refine (sum fun x (hx : x ∈ Finset.antidiagonal p) => (hY x.2 (by rw [Finset.mem_antidiagonal] at hx; omega)).mul (K := H.map (hasseDeriv x.1))
    fun a b => (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (h a b))).congr fun a b => ?_
  convert (dvd_hasse (e a b) le_rfl).mul_left Q using 1
  simp only [Matrix.sum_apply, mul_apply, Matrix.smul_apply, map_apply, up_apply, smul_eq_mul, map_sub, map_sum, hasse_mul, hasse_coe, mul_sub,
    Finset.mul_sum, mul_left_comm Q]
  rw [Finset.sum_comm]

theorem _root_.PCurvatureTheory.Zero.Antecedent.contract_le (hp : p ≠ 0) {g : R[X]} (h : g.natDegree ≤ D * p) : (g.contract p).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  exact fun n hn => (coeff_contract hp _ _).trans (h _ (Nat.mul_lt_mul_of_pos_right hn hp.bot_lt))

theorem psi {hp : p ≠ 0} (h : Over (ex hp Y) (D * p) (M * p) Z) : Over Y D M (Z.map (psi p)) := by
  obtain ⟨H, E, h, rfl⟩ := h
  refine ⟨H.map (contract p), E.map (Antecedent.psi p), fun a b => contract_le hp (h a b), ?_⟩
  ext a b : 2
  have := psi_mul_expand hp (E a b) (PowerSeries.X ^ M)
  rw [map_pow, PowerSeries.expand_X, ← pow_mul', mul_comm, mul_comm _ (_ ^ M)] at this
  simp [mul_apply, psi_mul_expand, psi_coe hp, this]

end Over
end PCurvatureTheory.Zero.Antecedent
