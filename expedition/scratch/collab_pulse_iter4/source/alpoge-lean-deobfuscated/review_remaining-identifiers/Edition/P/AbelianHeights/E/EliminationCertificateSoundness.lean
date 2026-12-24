/- Reading edition
Proves arithmetic and validity facts about sparse certificate lists, including
concatenation of combinations, variable and degree checks from supports, then deduces
soundness of the computational elimination certificate checker.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem exists_list_zip_of_forall_exists {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := exists_list_zip_of_forall_exists P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem combine_take_drop_eq_append {n : ℕ}
    (hAddRelation : ∀ p q : SparsePoly, (SparsePoly.add p q).toMvPolynomial2 n = p.toMvPolynomial2 n + q.toMvPolynomial2 n)
    (hListSum2 : ∀ l : List (SparsePoly × SparsePoly),
      (SparsePoly.sumProducts l).toMvPolynomial2 n = (l.map fun x => x.1.toMvPolynomial2 n * x.2.toMvPolynomial2 n).sum)
    (cs l₁ l₂ : List SparsePoly) (h : cs.length = l₁.length + l₂.length) :
    (SparsePoly.add (SparsePoly.sumProducts ((cs.take l₁.length).zip l₁))
        (SparsePoly.sumProducts ((cs.drop l₁.length).zip l₂))).toMvPolynomial2 n =
      (SparsePoly.sumProducts (cs.zip (l₁ ++ l₂))).toMvPolynomial2 n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [hAddRelation, hListSum2, hListSum2, hListSum2, hz, List.map_append, List.sum_append]

private theorem vars_check_of_support {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : SparsePoly}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (hVarsOk : ∀ v ∈ f.vars, ok v = true) : SparsePoly.usesOnlyAllowed m ok c = true := by
  simp only [SparsePoly.usesOnlyAllowed, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (hVarsOk ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem lastDegree_lt_of_support {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : SparsePoly} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem otherVar_check_of_mem {n : ℕ} (s : PrimitiveElementChart n) (sc : ChartCertificate2)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (hWitness : s.isBaseVariable v) :
    sc.isFreeIndex n v = true := by
  obtain ⟨hl, ho⟩ := hWitness
  have hvNe : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [ChartCertificate2.isFreeIndex, hvNe, hvo]

private theorem otherOrLast_check_of_mem {n : ℕ} (s : PrimitiveElementChart n) (sc : ChartCertificate2)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (hWitness : s.isBaseOrLastVariable v) :
    (sc.isFreeIndex n v || v == n) = true := by
  by_cases hLast14 : v = Fin.last n
  · subst hLast14
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (otherVar_check_of_mem s sc hs v ⟨hLast14, hWitness⟩)

theorem elimination_certificate_sound : CheckedCertificateFromValidChart := by
  intro hIntegralBound existsBoundedLattice hSmooth n ρ fieldArith hI
  obtain ⟨hRep, hComposite⟩ := existsBoundedLattice hIntegralBound
  obtain ⟨hAddRelation, hsub, hmul, heightBoundPow, -, hMap, hpd, hSubstEq, hTruncEq, hListSum2, hSumBound, -, -, -⟩ := hIntegralBound
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hq3⟩, ⟨hLeft, hRight⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    hSmooth n (ρ.map (SparsePoly.toMvPolynomial2 n)) (fieldArith.map (SparsePoly.toMvPolynomial2 n)) hI
  obtain ⟨homogenizeMonic, hlv, hrv, hrd, hWeightEq, hNormV, hDSpec, hBezout⟩ := hF
  choose code map_list_append hLocal18 using hRep
  have hls : ∀ p : SparsePoly, (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4) p).toMvPolynomial2 n =
      substituteLastLinearForm s.coefficients4 (p.toMvPolynomial2 (n + 1)) := by
    intro p
    rw [hSubstEq n _ p (List.length_ofFn ..)]
    simp [substituteLastLinearForm]
  have hG : (SparsePoly.add (SparsePoly.mul (code (n + 1) s.leading)
      (SparsePoly.pow (SparsePoly.coord3 n) s.degree)) (code (n + 1) s.remainder)).toMvPolynomial2 (n + 1) =
      s.mainEquation := by
    rw [hAddRelation, hmul, heightBoundPow, hMap (n + 1) n n.lt_succ_self, map_list_append, map_list_append]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List SparsePoly,
      E = SparsePoly.add (SparsePoly.mul (code (n + 1) s.leading)
        (SparsePoly.pow (SparsePoly.coord3 n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.numerator8 x))).map
          fun x => SparsePoly.sub2 (SparsePoly.mul (code (n + 1) s.denominator) (SparsePoly.coord3 x.1))
            x.2 := ⟨_, rfl⟩
  have hMapEq : E.map (SparsePoly.toMvPolynomial2 (n + 1)) =
      s.mainEquation :: s.others.toList.map s.coordinateEquation := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, hMap (n + 1) x (Nat.lt_succ_of_lt x.isLt), map_list_append,
      PrimitiveElementChart.coordinateEquation]
    rfl
  have hSpanEq : Ideal.span s.equations = Ideal.ofList (E.map (SparsePoly.toMvPolynomial2 (n + 1))) := by
    rw [hMapEq]
    congr 1
    ext p
    simp [PrimitiveElementChart.equations]
  have hMemEqns : ∀ e ∈ E, e.toMvPolynomial2 (n + 1) ∈ s.equations := by
    intro e he
    have h : e.toMvPolynomial2 (n + 1) ∈ E.map (SparsePoly.toMvPolynomial2 (n + 1)) := List.mem_map_of_mem he
    rw [hMapEq] at h
    simpa [PrimitiveElementChart.equations] using h
  obtain ⟨M, hMSpec, hM⟩ := exists_list_zip_of_forall_exists (fun (f : SparsePoly) (cs : List SparsePoly) =>
      cs.length = E.length ∧
        (SparsePoly.sumProducts (cs.zip E)).toMvPolynomial2 (n + 1) =
          (SparsePoly.mul (code (n + 1) Δ) f).toMvPolynomial2 (n + 1))
      (ρ.map (SparsePoly.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine hComposite (n + 1) E _ ?_
        rw [← hSpanEq, hmul, map_list_append, hTruncEq]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨listPair, hListSpec, hC⟩ := exists_list_zip_of_forall_exists
      (fun (e : SparsePoly) (cf : List SparsePoly × List SparsePoly) =>
        cf.1.length = ρ.length ∧ cf.2.length = fieldArith.length ∧
          (SparsePoly.mul (SparsePoly.pow (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4)
              (code (n + 1) Δ)) N)
            (SparsePoly.pow (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4) e) N)).toMvPolynomial2 n =
          (SparsePoly.add (SparsePoly.sumProducts (cf.1.zip ρ))
            (SparsePoly.sumProducts (cf.2.zip fieldArith))).toMvPolynomial2 n)
      E (by
        intro e he
        obtain ⟨cs, hcs, hCoeffsSpec⟩ := hComposite n (ρ ++ fieldArith)
          ((SparsePoly.mul (SparsePoly.pow (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4)
              (code (n + 1) Δ)) N)
            (SparsePoly.pow (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4) e) N)).toMvPolynomial2 n) (by
            rw [hmul, heightBoundPow, heightBoundPow, hls, hls, map_list_append, List.map_append]
            exact hcov _ (hMemEqns e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [combine_take_drop_eq_append (hAddRelation n) (hListSum2 n) cs ρ fieldArith hcs, hCoeffsSpec])
  obtain ⟨sc, hscDef⟩ : ∃ sc : ChartCertificate2, sc = ⟨List.ofFn s.coefficients4,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.numerator8 x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.offset21, code (n + 1) s.denominator5),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) hLeft), M, N, listPair⟩ :=
    ⟨_, rfl⟩
  have hEqns : sc.equations n = E := by
    rw [hscDef, hE]
    rfl
  have hMainEq : (sc.mainEquation n).toMvPolynomial2 (n + 1) = s.mainEquation := by
    rw [hscDef]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [hscDef]
    change (SparsePoly.substituteLinearForm n (List.ofFn s.coefficients4) (code (n + 1) Δ)).toMvPolynomial2 n ∉ _
    rw [hls, map_list_append, List.map_append]
    exact hnot
  rw [hscDef] at hEqns hMainEq ⊢
  simp only [ChartCertificate2.check, hEqns, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    homogenizeMonic, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hMSpec, List.length_map], ?_,
    hListSpec, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact vars_check_of_support (hLocal18 _ _) _ fun v hWitness =>
      otherVar_check_of_mem s _ rfl v (hlv v hWitness)
  · exact vars_check_of_support (hLocal18 _ _) _ fun v hWitness =>
      otherOrLast_check_of_mem s _ rfl v (hrv v hWitness)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (lastDegree_lt_of_support (hLocal18 _ _) hrd t ht)
  · exact vars_check_of_support (hLocal18 _ _) _ fun v hWitness =>
      otherVar_check_of_mem s _ rfl v (hWeightEq v hWitness)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact vars_check_of_support (hLocal18 _ _) _ fun v hWitness =>
      otherOrLast_check_of_mem s _ rfl v (hNormV x (Finset.mem_toList.1 hx) v hWitness)
  · exact vars_check_of_support (hLocal18 _ _) _ fun v hWitness =>
      otherVar_check_of_mem s _ rfl v (hDSpec v hWitness)
  · rw [hSumBound, hAddRelation, hmul, hmul, hpd (n + 1) n n.lt_succ_self, hMainEq, map_list_append, map_list_append, map_list_append]
    exact hBezout
  · rw [hSumBound, hmul, map_list_append, map_list_append, map_list_append]
    exact hq₁.symm
  · rw [hSumBound, hmul, map_list_append, map_list_append, map_list_append]
    exact hq₂.symm
  · rw [hSumBound, hmul, map_list_append, map_list_append, map_list_append]
    exact hq3.symm
  · rw [hSumBound, hmul, hmul, heightBoundPow, hpd (n + 1) n n.lt_succ_self, hMainEq, map_list_append, map_list_append, map_list_append,
      List.length_map, Finset.length_toList]
    exact hRight.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, hSumBound]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (hSumBound _ _ _).2 h3⟩

end ArithmeticCore.AbelianHeights2
