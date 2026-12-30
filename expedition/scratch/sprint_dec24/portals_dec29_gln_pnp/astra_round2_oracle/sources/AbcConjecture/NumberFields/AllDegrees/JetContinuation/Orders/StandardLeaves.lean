import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.LeafOrdersIntegerReduction

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace StandardLeavesOf
variable {p : ℕ} [Fact p.Prime]

theorem isFrame_pairRow [NeZero p] (y : Witt p) : IsFrame (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

end StandardLeavesOf

open StandardLeavesOf in
theorem standardLeavesOf : StandardLeavesOf := by
  intro lim rows levels tori p _ _ W _ D S U lam m hU hI ok o ho ξ ξ' ι Za c t hξ hξ' hred hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine rows p W D S U lam m hU hI ok o ho ξ ξ' hξ hξ' _ _ hunif (isFrame_pairRow _) fun k => ?_
    cases k
    · exact ⟨1, by simp [pairRow]⟩
    · refine ⟨0, ?_⟩
      simp only [pairRow, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hco : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (Kb p)ˣ := Units.mk0 t ht
  set X := fm ι (eA 1 : AA p m)
  set V := pairVars Za X 0 with hV
  set V' : Bool → NameSampleSpace → ZMod (p ^ (o + 1)) := fun b ω => JetTheory.red p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with he'
  set w0 : Matrix Unit Bool (Witt p) := pairRow ((p : Witt p) ^ c) with hw0
  have hunif' : Unif fun ω b => V' b ω := unif_red_pi hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNd⟩, N', hN', hN'u, hN'd⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ ξ' ι Za hξ hξ' hred hunif
  obtain ⟨C, hC⟩ := tori p W D S U lam m hU hI ok o ho ι c u Za N N' hco hred hunif hNu hNd hN'u hN'd
  have hint : ξ' V' w0 e' = ξ V w0 e :=
    rows p W D S U lam m hU hI ok o ho ξ ξ' hξ hξ' V w0 hunif (isFrame_pairRow _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, pairRow]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, pairRow]⟩
  have hy : ξ' V' w0 e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1 : L false = 1 := rfl
    have hrow : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : Witt p)) = w0 := by
      ext _ b
      cases b <;> simp [hL, hw0, pairRow]
    have hY := LeafOrdersBase.unif_comb hunif' L hL1
    rw [← hrow, LeafOrdersBase.int_row hξ'.2 hunif' L hL1, he', S.comb_single ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, pairVars, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [JetTheory.red_add hle, JetTheory.red_mul hle, JetTheory.red_eq_cast hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (Kb p)ˣ) : Kb p) = t := rfl
  have hx : TendsNear p (fun D => ofUnit (N.tor p D (rootUnit D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : TendsNear p (fun D => ofUnit (N.tor p D (rootUnit D u)) • ξ V w0 e) (ξ V (scaleColumn true u w0) e) :=
      hN.2 w0 e u (isFrame_pairRow _)
    have hsc : scaleColumn true u w0 = pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [scaleColumn, hw0, pairRow, htu, mul_comm]
    rw [hsc, ← hint, hy] at h
    exact h
  have hx' : TendsNear p (fun D => ofUnit (N'.tor p D (rootUnit D u⁻¹)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ' V' (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : TendsNear p (fun D => ofUnit (N'.tor p D (rootUnit D u⁻¹)) • ξ' V' w0 e')
        (ξ' V' (scaleColumn false u⁻¹ w0) e') :=
      hN'.2 w0 e' u⁻¹ (isFrame_pairRow _)
    have hfr : IsFrame (scaleColumn false u⁻¹ w0) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [scaleColumn, hw0, pairRow, htu, ht] at this
    have hunit : ξ' V' (Matrix.of fun α l => WittVector.teichmuller p t * scaleColumn false u⁻¹ w0 α l) e' =
        ξ' V' (scaleColumn false u⁻¹ w0) e' := hξ'.2.unit V' (scaleColumn false u⁻¹ w0) e' (fun _ => WittVector.teichmuller p t) hunif' hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have hrow : (Matrix.of fun α l => WittVector.teichmuller p t * scaleColumn false u⁻¹ w0 α l) =
        pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [scaleColumn, hw0, pairRow, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [scaleColumn, hw0, pairRow, mul_comm]
    rw [← hunit, hrow, hy] at h
    exact h
  exact LeafOrdersBase.eq_of_tendsNear lim hx' hx ⟨C, hC⟩

end AbcNumberFields.DegreeFree.Continued
