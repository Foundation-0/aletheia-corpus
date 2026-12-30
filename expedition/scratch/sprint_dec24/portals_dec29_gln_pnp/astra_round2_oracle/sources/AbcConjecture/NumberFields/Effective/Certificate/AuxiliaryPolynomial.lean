import AbcConjecture.NumberFields.Effective.Certificate.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Cert.CertificateElimination
open AbcNumberFields.E.Cert

open WittJetsTheory WittJetsTheory.AuxP in
theorem auxOf : AuxOf := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_kernel (A := Mon n m) (C := Option (Fin q) × Cond p n m l c T)
    (k := k) (fun a => a.wt (jetSigmaWeight p)) (fun cc => lev p n m l c T cc.2) hx0 hx1
    (by rw [tsum_lev]; simpa [mass] using hx)
    (fun cc a' => mat p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => mat_le _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * mat p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * mat p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨poly u, poly_ne hu0, poly_supported u, ?_, fun b i => up_of (hsome b) i,
    fun b e i0 i => weightGe_act_chart (B' b) e i0 i (lo_of (hsome b) i),
    fun b e i0 => pole_of (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_emb_of_mem (poly_supported u) hd
  have hup : ∀ i, a.wt (jetTowerWeight p i) ≤ (l + c) * T := fun i => by
    have := up_of hnone i (emb a) (by rwa [act_one, ev_uni])
    rwa [weight_emb] at this
  rw [weight_emb, wt_wdeg_eq_sum_jetTowerWeight]
  calc ∑ i, a.wt (jetTowerWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hup i
    _ = n * ((l + c) * T) := by simp

open AbcFoundations.WittJets.WittPolynomials in
theorem auxiliaryElementOf_holds : AuxiliaryElementOf := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (AuxiliaryOrder.frame' (WittVector p K))
  obtain ⟨Q, rfl⟩ := AuxiliaryOrder.exists_rename hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_polynomialClass.2 ⟨fun i => mem_dLe.2 fun a ha => ?_, ?_⟩⟩
  · have hup := hP.up 0 i
    rw [show AuxiliaryOrder.frame' (WittVector p K) 0 = 1 from rfl, WittJetsTheory.act_one, WittJetsTheory.ev_uni] at hup
    have hinj : Function.Injective fun v : Var (constDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hup _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [AuxiliaryOrder.deg_towerIndicator_eq_weight_div, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he her
    refine mem_valGe.2 fun I a ha => ?_
    have h := AuxiliaryOrder.le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (her.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [AuxiliaryOrder.deg_one_eq, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end AbcNumberFields.E.Cert.CertificateElimination
