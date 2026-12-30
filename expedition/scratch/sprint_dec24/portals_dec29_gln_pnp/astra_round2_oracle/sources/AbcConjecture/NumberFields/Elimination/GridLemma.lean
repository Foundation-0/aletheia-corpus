import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private theorem towerVar_injective {d n : ℕ} (l : Fin d) : Function.Injective (towerVar (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjj : j = j' := congrArg (fun v : Var (constDepth d n) => v.1.2) h
  subst hjj
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem tw_mapDomain {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : Mon (constDepth 1 n)) :
    tw p (mapDomain (towerVar l) J) l' = if l' = l then tw p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [tw]
  | add J J' hJ hJ' =>
    rw [mapDomain_add]
    simp only [tw, map_add] at hJ hJ' ⊢
    rw [hJ, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, tw, tw, Finsupp.weight_single, Finsupp.weight_single]
    have hv : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [towerVar, h, hv]
    · simp [towerVar, h, Ne.symm h]

private theorem tw_eq_zero {d n : ℕ} (p : ℕ) (l : Fin d) (b : Mon (constDepth d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : tw p b l = 0 := by
  rw [tw, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hv => by simp [hb v hv]

private theorem deg_eq_sum_tw {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : Mon (constDepth d n)) :
    deg p 1 a = ∑ l, (tw p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [deg_eq_tw]
  simp

theorem gridAllOf : GridAllOf := by
  intro tc g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hgrid
  by_contra hQ0
  have hdeg : ∀ (z : Fin d → ℤ) a, a ∈ (tr _ K (auxiliaryPoint p K z) Q).support → deg p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := tw_tr ha
    refine le_trans ?_ (mem_dLe.1 hQ q hq)
    rw [deg_eq_sum_tw, deg_eq_sum_tw]
    gcongr with l
    exact_mod_cast hle l
  have twadd : ∀ (x y : Mon (constDepth d n)) l, tw p (x + y) l = tw p x l + tw p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ gridBound d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (tr _ K (auxiliaryPoint p K z) Q).support,
        ∀ l ∈ S, (tw p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : auxiliaryPoint p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [auxiliaryPoint]
      rw [h0, tr_zero, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hQ0
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hzB, hz0, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := tr _ K (auxiliaryPoint p K z) Q with hP
      set b : Mon (constDepth d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : Mon (constDepth 1 n) := a.comapDomain (towerVar l) (towerVar_injective l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hv => by
        rw [hb, Finsupp.support_filter] at hv
        exact (Finset.mem_filter.1 hv).2
      have hab : a = b + mapDomain (towerVar l) I := by
        ext v
        by_cases hv : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (towerVar l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hv.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : Var (constDepth d n) => v.1.1 ≠ l) a (not_not.2 hv),
            zero_add, mapDomain_apply_of_injective (towerVar_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : Var (constDepth d n) => v.1.1 ≠ l) a hv,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hv (congrArg (fun v : Var (constDepth d n) => v.1.1) hw).symm
      obtain ⟨c, hc, htr⟩ := tc p K d n l b hbl
      have hJl : ∀ J : Mon (constDepth 1 n), tw p (mapDomain (towerVar l) J) l = tw p J 0 := fun J => by
        rw [tw_mapDomain]
        simp
      have hJo : ∀ (J : Mon (constDepth 1 n)) (l' : Fin d), l' ≠ l → tw p (mapDomain (towerVar l) J) l' = 0 :=
        fun J l' h => by
          rw [tw_mapDomain]
          simp [h]
      have hcP : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weightedDegreeLE p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_dLe.2 fun J hJ => ?_
        have hJ' : b + mapDomain (towerVar l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hJ
        have h1 := hdeg z _ hJ'
        rw [deg_eq_sum_tw] at h1
        rw [deg_eq_sum_tw, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (tw p (b + mapDomain (towerVar l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [twadd, tw_eq_zero p l b hbl, hJl, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : gridBound 1 n (d * M) = gridBound d n M := by
        simp only [gridBound]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound 1 n (d * M)) ∧
          c P ∉ indGt _ K (auxiliaryPoint p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hcP (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hω0 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hω0, indGt, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_dGt, ← htr] at hnot
      push Not at hnot
      obtain ⟨J, hJ, hJθ⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (towerVar l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hil : i = l
        · rw [hil, Pi.add_apply, Pi.single_eq_same, hz0 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hil, add_zero]
          exact hzB i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hz0 i hi.2]
      · have e : auxiliaryPoint p K (z + Pi.single l (ω 0)) = auxiliaryPoint p K (Pi.single l (ω 0)) + auxiliaryPoint p K z := by
          funext i
          simp [auxiliaryPoint, add_comm]
        rw [e, tr_add, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hJ
      · rw [twadd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, tw_eq_zero p l b hbl, zero_add, hJl]
          rw [deg_eq_sum_tw, Fin.sum_univ_one] at hJθ
          exact hJθ
        · have hne : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => tw p x l') hab
          simp only [twadd, hJo _ l' hne, add_zero] at e
          rw [hJo _ l' hne, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hzB, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < deg p 1 a := mem_dGt.1 (hgrid z hzB) a ha
  rw [deg_eq_sum_tw] at h2
  have h3 : ∑ l, (tw p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end AbcNumberFields.Elimination
