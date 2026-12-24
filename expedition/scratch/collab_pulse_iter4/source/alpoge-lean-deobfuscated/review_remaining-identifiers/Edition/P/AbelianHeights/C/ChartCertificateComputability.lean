/- Reading edition
Shows that every field projection of a chart certificate record is primitive recursive and
that its shape, identity, membership and cover checks and its size are computable,
assuming the sparse polynomial operations are computable.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
public import P.AbelianHeights.L.ListComputabilityLemmas

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open SparsePoly Computability2

private theorem primrec_equivTuple : Primrec ChartCertificate2.equivTuple :=
  Primrec.of_equiv (e := ChartCertificate2.equivTuple)

private theorem primrec_certificate_tail : Primrec fun s : ChartCertificate2 => (ChartCertificate2.equivTuple s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp primrec_equivTuple)

private theorem primrec_linearForm : Primrec ChartCertificate2.coefficients4 :=
  (Primrec.fst.comp primrec_equivTuple).of_eq fun _ => rfl

private theorem primrec_others : Primrec ChartCertificate2.others :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_equivTuple)).of_eq fun _ => rfl

private theorem primrec_degree : Primrec ChartCertificate2.degree :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_certificate_tail))).of_eq fun _ => rfl

private theorem primrec_leading : Primrec ChartCertificate2.leading :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_certificate_tail)))).of_eq fun _ => rfl

private theorem primrec_remainder : Primrec ChartCertificate2.remainder :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail))))).of_eq fun _ => rfl

private theorem primrec_denominator : Primrec ChartCertificate2.denominator :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail)))))).of_eq fun _ => rfl

private theorem primrec_second_ingredient : Primrec ChartCertificate2.relations3 :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_certificate_tail))))))).of_eq fun _ => rfl

private theorem primrec_delta : Primrec ChartCertificate2.delta :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail)))))))).of_eq fun _ => rfl

private theorem primrec_discriminant : Primrec ChartCertificate2.discriminant :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail))))))))).of_eq fun _ => rfl

private theorem primrec_bezout_pair : Primrec ChartCertificate2.derivationLaw :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_certificate_tail)))))))))).of_eq fun _ => rfl

private theorem primrec_quotient_witnesses : Primrec ChartCertificate2.coeffs16 :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail))))))))))).of_eq fun _ => rfl

private theorem primrec_membership : Primrec ChartCertificate2.membership :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_certificate_tail)))))))))))).of_eq fun _ => rfl

private theorem primrec_coverSize : Primrec ChartCertificate2.coverSize :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_fst_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_certificate_tail))))))))))))).of_eq fun _ => rfl

private theorem primrec_cover : Primrec ChartCertificate2.cover :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp (primrec_snd_ofDenumerable.comp
    (primrec_snd_ofDenumerable.comp (primrec_certificate_tail))))))))))))).of_eq fun _ => rfl

private theorem allowed_eq_not_mem_cons (n : ℕ) (s : ChartCertificate2) :
    s.isFreeIndex n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [ChartCertificate2.isFreeIndex, hi]

private theorem allowed_or_eq_eq_not_mem_filter (n : ℕ) (s : ChartCertificate2) :
    (fun i => s.isFreeIndex n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [ChartCertificate2.isFreeIndex]
  · simp [ChartCertificate2.isFreeIndex, hi]

private theorem computable_usesOnlyAllowed_base (h : sparsePolyOpsComputable) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → ChartCertificate2} {F : α → SparsePoly} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => usesOnlyAllowed (N a + 1) ((S a).isFreeIndex (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (primrec_others.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [allowed_eq_not_mem_cons]

private theorem computable_usesOnlyAllowed_with_last (h : sparsePolyOpsComputable) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → ChartCertificate2} {F : α → SparsePoly} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => usesOnlyAllowed (N a + 1) (fun i => (S a).isFreeIndex (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hFilterComp : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (primrec_others.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (hFilterComp.pair hF))).of_eq fun a => ?_
  simp only [allowed_or_eq_eq_not_mem_filter]

private theorem computable_mainEquation (h : sparsePolyOpsComputable) :
    Computable fun p : ℕ × ChartCertificate2 => p.2.mainEquation p.1 := by
  obtain ⟨hAddRelation, -, hmul, hPred3, -, hCompB, -⟩ := h
  exact hAddRelation.comp (hmul.comp (primrec_leading.to_comp.comp Computable.snd)
    (hPred3.comp (hCompB.comp Computable.fst) (primrec_degree.to_comp.comp Computable.snd)))
    (primrec_remainder.to_comp.comp Computable.snd)

private theorem computable_equations2 (h : sparsePolyOpsComputable) :
    Computable fun p : ℕ × ChartCertificate2 => p.2.equations p.1 := by
  have hG := computable_mainEquation h
  obtain ⟨hAddRelation, hneg, hmul, -, -, hCompB, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × ChartCertificate2) (x : ℕ × SparsePoly) =>
      sub2 (mul p.2.denominator (coord3 x.1)) x.2 :=
    hAddRelation.comp (hmul.comp (primrec_denominator.to_comp.comp (Computable.snd.comp Computable.fst))
      (hCompB.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computable_list_map3
    (primrec_list_zip2.to_comp.comp (primrec_others.to_comp.comp Computable.snd)
      (primrec_second_ingredient.to_comp.comp Computable.snd)) hg)

private theorem computable_shape_checks (h : sparsePolyOpsComputable) :
    Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly =>
      (x.2.1.coefficients4.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.relations3.length == x.2.1.others.length &&
        usesOnlyAllowed (x.1 + 1) (x.2.1.isFreeIndex x.1) x.2.1.leading &&
        usesOnlyAllowed (x.1 + 1) (fun i => x.2.1.isFreeIndex x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        usesOnlyAllowed (x.1 + 1) (x.2.1.isFreeIndex x.1) x.2.1.denominator &&
        x.2.1.relations3.all (usesOnlyAllowed (x.1 + 1) fun i => x.2.1.isFreeIndex x.1 i || i == x.1) &&
        usesOnlyAllowed (x.1 + 1) (x.2.1.isFreeIndex x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and
    (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_linearForm.to_comp.comp hs)) hn
  · exact computable_decide_nodup.comp (primrec_others.to_comp.comp hs)
  · exact computable_list_all
      (p := fun (x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly) (i : ℕ) => decide (i < x.1))
      (primrec_others.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (primrec_degree.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_second_ingredient.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (primrec_others.to_comp.comp hs))
  · exact computable_usesOnlyAllowed_base h hn hs (primrec_leading.to_comp.comp hs)
  · exact computable_usesOnlyAllowed_with_last h hn hs (primrec_remainder.to_comp.comp hs)
  · exact computable_list_all (p := fun (x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (primrec_remainder.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (primrec_degree.to_comp.comp (hs.comp Computable.fst)))
  · exact computable_usesOnlyAllowed_base h hn hs (primrec_denominator.to_comp.comp hs)
  · exact computable_list_all (primrec_second_ingredient.to_comp.comp hs)
      (computable_usesOnlyAllowed_with_last h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computable_usesOnlyAllowed_base h hn hs (primrec_discriminant.to_comp.comp hs)

private theorem computable_identity_checks (h : sparsePolyOpsComputable) :
    Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly =>
      (polyEqCheck (x.1 + 1) (add (mul x.2.1.derivationLaw.1 (x.2.1.mainEquation x.1))
          (mul x.2.1.derivationLaw.2 (pderiv2 x.1 (x.2.1.mainEquation x.1)))) x.2.1.discriminant &&
        polyEqCheck (x.1 + 1) (mul x.2.1.leading x.2.1.coeffs16.1) x.2.1.delta &&
        polyEqCheck (x.1 + 1) (mul x.2.1.denominator x.2.1.coeffs16.2.1) x.2.1.delta &&
        polyEqCheck (x.1 + 1) (mul x.2.1.discriminant x.2.1.coeffs16.2.2.1) x.2.1.delta &&
        polyEqCheck (x.1 + 1) (mul (mul (pderiv2 x.1 (x.2.1.mainEquation x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.coeffs16.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (computable_mainEquation h).comp (hn.pair hs)
  obtain ⟨hAddRelation, -, hmul, hPred3, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have hComp := primrec_delta.to_comp.comp hs
  have hq := primrec_quotient_witnesses.to_comp.comp hs
  have hCompG := hpd.comp hn hG
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((hAddRelation.comp
      (hmul.comp (Computable.fst.comp (primrec_bezout_pair.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (primrec_bezout_pair.to_comp.comp hs)) hCompG)).pair
      (primrec_discriminant.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_leading.to_comp.comp hs)
      (Computable.fst.comp hq)).pair hComp))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_denominator.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair hComp))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_discriminant.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair hComp))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp hCompG
      (hPred3.comp (primrec_denominator.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (primrec_others.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair hComp))).of_eq
      fun _ => rfl

private theorem computable_membership_check (h : sparsePolyOpsComputable) :
    Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            polyEqCheck (x.1 + 1) (mul x.2.1.delta y.1) (sumProducts (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_equations2 h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, hCompProp, hComp33, -, heq, -⟩ := h
  have hCompTwo : Computable₂ fun (x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly)
      (p : SparsePoly) => trunc x.1 p := by
    have hT := hCompProp.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have hCompR := computable_list_map3 hρ hCompTwo
  have hRange : Computable₂ fun (x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly)
      (y : SparsePoly × List SparsePoly) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        polyEqCheck (x.1 + 1) (mul x.2.1.delta y.1) (sumProducts (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computable_bool_and (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (primrec_delta.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (hComp33.comp (primrec_list_zip2.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_membership.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computable_list_all
      (primrec_list_zip2.to_comp.comp hCompR (primrec_membership.to_comp.comp hs)) hRange).of_eq
      fun _ => rfl

private theorem computable_cover_check (h : sparsePolyOpsComputable) :
    Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            polyEqCheck x.1 (mul (pow (substituteLinearForm x.1 x.2.1.coefficients4 x.2.1.delta) x.2.1.coverSize)
                    (pow (substituteLinearForm x.1 x.2.1.coefficients4 y.1) x.2.1.coverSize))
              (add (sumProducts (y.2.1.zip x.2.2.1)) (sumProducts (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_equations2 h).comp (hn.pair hs)
  obtain ⟨hAddRelation, -, hmul, hPred3, -, -, -, -, hComp33, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly) ×
      (SparsePoly × (List SparsePoly × List SparsePoly)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly) ×
      (SparsePoly × (List SparsePoly × List SparsePoly)) => q.2 := Computable.snd
  have hCompAll : ∀ {F : (ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly) ×
      (SparsePoly × (List SparsePoly × List SparsePoly)) → SparsePoly}, Computable F →
      Computable fun q => substituteLinearForm q.1.1 q.1.2.1.coefficients4 (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((primrec_linearForm.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := primrec_coverSize.to_comp.comp (hs.comp hx)
  have hRange : Computable₂ fun (x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly)
      (y : SparsePoly × (List SparsePoly × List SparsePoly)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        polyEqCheck x.1 (mul (pow (substituteLinearForm x.1 x.2.1.coefficients4 x.2.1.delta) x.2.1.coverSize)
                (pow (substituteLinearForm x.1 x.2.1.coefficients4 y.1) x.2.1.coverSize))
          (add (sumProducts (y.2.1.zip x.2.2.1)) (sumProducts (y.2.2.zip x.2.2.2)))) := by
    have hT := computable_bool_and (computable_bool_and
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (hPred3.comp (hCompAll (primrec_delta.to_comp.comp (hs.comp hx))) hce)
          (hPred3.comp (hCompAll (Computable.fst.comp hy)) hce)).pair
        (hAddRelation.comp
          (hComp33.comp (primrec_list_zip2.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (hComp33.comp (primrec_list_zip2.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_cover.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computable_list_all
      (primrec_list_zip2.to_comp.comp heqs (primrec_cover.to_comp.comp hs)) hRange).of_eq
      fun _ => rfl

private theorem computable_check (h : sparsePolyOpsComputable) :
    Computable fun x : ℕ × ChartCertificate2 × List SparsePoly × List SparsePoly =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := computable_shape_checks h
  have hB := computable_identity_checks h
  have hC := computable_membership_check h
  have hD := computable_cover_check h
  refine (computable_bool_and (computable_bool_and (computable_bool_and hA hB) hC) hD).of_eq fun x => ?_
  simp only [ChartCertificate2.check, Bool.and_assoc]

private theorem computable_size2 (h : sparsePolyOpsComputable) :
    Computable fun p : ℕ × ChartCertificate2 => p.2.size p.1 := by
  have heqs := computable_equations2 h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computable_list_sum (computable_list_map3 (g := fun (_ : ℕ × ChartCertificate2) (z : ℤ) =>
    z.natAbs) (primrec_linearForm.to_comp.comp Computable.snd)
    (primrec_int_nat_abs.to_comp.comp Computable.snd))
  have hp := computable_list_sum (computable_list_map3
    (g := fun (p : ℕ × ChartCertificate2) (q : SparsePoly) => SparsePoly.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (primrec_delta.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem chart_certificate_computable : computableFromOps := by
  intro h
  have hLeftProp := computable_check h
  have hRightProp := computable_size2 h
  obtain ⟨hAddRelation, -, -, -, hconst, -, -, -, hComp33, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [checkCover]
    have hn : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List SparsePoly × CoverCertificate => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List SparsePoly × CoverCertificate) (s : ChartCertificate2) =>
        s.substitutedDelta y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((primrec_linearForm.to_comp.comp Computable.snd).pair
          (primrec_delta.to_comp.comp Computable.snd)))
      exact hT
    have hCompS := computable_list_map3 hS hg
    have hRange : Computable₂ fun (y : ℕ × List SparsePoly × CoverCertificate) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (ChartCertificate2.substitutedDelta y.1)).take t) := by
      have hT := hLeftProp.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (hCompS.comp Computable.fst)))))
      exact hT
    refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((hAddRelation.comp (hComp33.comp (primrec_list_zip2.to_comp.comp hA hρ))
        (hComp33.comp (primrec_list_zip2.to_comp.comp hB hCompS))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computable_list_all (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) hRange).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × CoverCertificate => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × CoverCertificate) (s : ChartCertificate2) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × CoverCertificate) × ChartCertificate2 => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := hRightProp.comp hp
      exact hT
    have hsum := computable_list_sum (computable_list_map3 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end ArithmeticCore.AbelianHeights2
