import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

namespace PairUnipotentOfTori

theorem tendsNear_smul_smul {p : ℕ} {L : Type} [RkLat L] {e f : ℕ → ValuePreservingAut L} {x : ℕ → Fil L} {y z : Fil L}
    (h : TendsNear p (fun D => e D • x D) y) (h' : TendsNear p (fun D => f D • y) z) :
    TendsNear p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : Kb p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : Kb p) * WittVector.teichmuller p (-1 : Kb p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : Witt p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : Kb p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (Kb p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem rootUnit_neg_one (D : ℕ) : rootUnit D (-1 : (Kb p)ˣ) = -1 :=
  Units.ext (by simp [rootUnit])

variable {W : ResData p} {n : ℕ}

theorem ofUnit_unipotent_eq_prod_tori (L : ZMod (p ^ n) → Lvl W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (Kb p)ˣ) :
    ofUnit (torusConjUnipotent L D w (rootLetter D (u : Kb p))) =
      ofUnit ((L 0).tor p D (rootUnit D u⁻¹)) * ofUnit ((L (w * 2⁻¹)).tor p D (rootUnit D (-1))) *
        ofUnit ((L 0).tor p D (rootUnit D (-1))) * ofUnit ((L 0).tor p D (rootUnit D u)) := by
  have h : rootLetter D (u : Kb p) ≠ 0 := (rootUnit D u).ne_zero
  have hu : Units.mk0 (rootLetter D (u : Kb p)) h = rootUnit D u := Units.ext rfl
  have hi : rootUnit D u⁻¹ = (rootUnit D u)⁻¹ := map_inv (Units.map _) u
  unfold torusConjUnipotent
  simp only [h, ↓reduceDIte]
  rw [hu, uw, hi, rootUnit_neg_one]
  simp only [map_mul, map_inv, mul_assoc]

end PairUnipotentOfTori

open PairUnipotentOfTori in
theorem pairUnipotentOfTori : PairUnipotentOfTori := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : rootLetter D (0 : Kb p) = 0 := map_zero _
    beta_reduce
    simp only [root, torusConjUnipotent_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact Near.refl _ le_rfl
  · set u := Units.mk0 t ht
    have step := tendsNear_smul_smul (tendsNear_smul_smul (tendsNear_smul_smul (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : Kb p) from rfl, ofUnit_unipotent_eq_prod_tori, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame (pairRow (y + WittVector.teichmuller p t * (w.val : Witt p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [pairRow] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [pairRow]
      · simp only [pairRow, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, teichmuller_neg_one hp]
        rw [show (u : Kb p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : Witt p) ^ n ∣ (w.val : Witt p) - 2 * ((w * 2⁻¹).val : Witt p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (Witt p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT

end AbcNumberFields.DegreeFree.Continued
