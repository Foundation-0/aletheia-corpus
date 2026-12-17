/- Reading edition
Constructs finite lists of certificate candidates, converts their forms into polynomial
encodings, and derives computable encoding search from computability of the certificate
predicates.
-/

import P.Periods.C.ComputableStandardCertificateTests

namespace PeriodLatticeRealization.ComputableFormRepresentationBound

open Transcendence.K AbelianVarietyGalois Computable2.tailComplementSum Computable2.ComputableAlg IntermediateField

abbrev EquationEncoding : Type := (ℕ × ℕ) × (List ℕ × List (List AlgNumbers) × List AlgNumbers) × List (List AlgNumbers) × List AlgNumbers × List (List AlgNumbers)

noncomputable def decodeCertificate (g : ℕ) (x : EquationEncoding) : ThetaCertificate g x.1.1 x.1.2 :=
  certificateOfLists g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def candidateList (g k m j T d : ℕ) (S : List AlgNumbers) : List EquationEncoding := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  listsOfLength (listsOfLength S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ listsOfLength S (8 ^ g * 8 ^ g)) ×ˢ
    listsOfLength (listsOfLength S T) m ×ˢ listsOfLength S m ×ˢ listsOfLength (listsOfLength S (m ^ d)) j

noncomputable def decodePolynomialTerms (d m : ℕ) (Q : List AlgNumbers) : List (AlgNumbers × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (digit3 m c))

theorem certificate_valid {g n : ℕ} {x : EquationEncoding} {K : ComplexSubfield} (l : x.2.2.2.1.length = x.1.2) (v : (decodeCertificate g x).IsValidCertificate2 K n)
    (A : AbelianVariety3 K) (h : (decodeCertificate g x).PresentsVariety A) :
    QuotientRepresentation (x.2.2.2.1, x.2.2.2.2.map (decodePolynomialTerms (relationDegree2 g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.hLattice10.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((forall_equiv_iff_forall_range finFunctionFinEquiv).1 (List.forall_mem_map.1 v.hLattice10.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → AlgNumbers), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → AlgNumbers), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [decodePolynomialTerms, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [digit_fin_function_equiv]
    simp [realize2]

theorem mem_search_list {g k m n : ℕ} {K : ComplexSubfield} {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K n) {S : List AlgNumbers}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.equations3, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ candidateList g k m c.equations3.length ((16 * k * certificateDenominator g k) ^ g * (16 * k * certificateDenominator g k) ^ g)
      (relationDegree2 g (16 * k)) S ∧ decodeCertificate g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → AlgNumbers} (o : ∀ b, w b ∈ S) : ∃ u ∈ listsOfLength S t, realize2 e u = w :=
    exists_list_realizing e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by simp [certificateDenominator, relationDegree2, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := exists_list_realizing (torsionIndexEquiv _ _) [] fun l => r (torsionIndexEquiv _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (torsionIndexEquiv g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [PiIExponential.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := exists_list_realizing (.refl _) [] fun i => r (torsionIndexEquiv _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.equations3) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (torsionIndexEquiv g k a : ℕ) = x, W, ν), V, O,
    c.equations3.map f), ?_, ?_⟩
  · simp only [candidateList, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact mem_listsOfLength_iff.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [decodeCertificate, certificateOfLists, ThetaCertificate.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computable_list_product {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  list_flat_map h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable AlgNumbers] {g k m j T d : α → ℕ}

theorem computable_certificate_candidates {S : α → List AlgNumbers} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => candidateList (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computable_list_product (prepend (const []) (pair2 hk hm)) (computable_list_product (computable_list_product
    (list_sublists_reverse_order (computable_torsion_index_range hg hk)) (computable_list_product (computable_listsOfLength (computable_listsOfLength hS (mul N N)) hT)
      (computable_listsOfLength hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computable_list_product
        (computable_listsOfLength (computable_listsOfLength hS hT) hm) (computable_list_product (computable_listsOfLength hS hm)
          (computable_listsOfLength (computable_listsOfLength hS (pow hm hd)) hj))))).of_eq fun _ => (candidateList.eq_1 ..).symm

theorem computable_encode_forms {F : α → List (List AlgNumbers)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (decodePolynomialTerms (d a) (m a)) := by
  have := pow hm hd
  unfold decodePolynomialTerms
  refine map hF (map (computable_list_range4 (this.comp .fst)) ?_)
  fun_prop

end ComputableFormRepresentationBound

open ComputableFormRepresentationBound AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

theorem encoding_search_of_computable_preds (h : ∀ [Primcodable AlgNumbers], fieldOpsComputable → ComputableCertificatePredicates) : HasComputableEncodingSearch := by
  intro _ c
  classical
  have : ComputableArith := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := Computable2.GaloisConjugacy.exists_computable_bounded_root_enum
  have π : Computable fun x : ((AlgNumbers × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := toPaired (snd .fst)
  have T := pow (mul (mul (const 16) (toPaired .snd)) (computable_certificate_denominator π (toPaired .snd))) π
  have H := computable_list_range4 (add (snd (Computable.snd (α := AlgNumbers × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_list_flatMap (computable_list_product H (computable_list_product H H)) (computable_certificate_candidates π
    (toPaired .snd) (toPaired (snd .snd)) (snd (snd .snd)) (mul T T) (computable_relation_degree π (toPaired .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((AlgNumbers × ℕ) × ℕ × ℕ) × EquationEncoding => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((AlgNumbers × ℕ) × ℕ × ℕ) × EquationEncoding => (decodeCertificate x.1.2.1 x.2).IsValidCertificate2 ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    computablePred_standard_certificate (h c) (toPaired (snd .fst)) (toPaired (toPaired .snd)) (snd (toPaired .snd)) (snd (toPaired .fst)) (toPaired (toPaired x))
      (toPaired (snd (toPaired x))) (toPaired (snd x)) (snd (snd (snd x))) (snd (snd (toPaired x))) (toPaired (snd (snd x))) (toPaired (toPaired .fst))
  refine ⟨_, computable_list_map4 (computable_list_filter L (pred_and v (pred_eq (list_length2 (toPaired (snd (snd x)))) (snd (toPaired .snd)))))
    (pair2 (toPaired (snd (snd x))) (computable_encode_forms (computable_relation_degree (toPaired (snd .fst))
      (toPaired (toPaired .snd))) (snd (toPaired .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, certificate_valid l v⟩
  · obtain ⟨y, p, rfl⟩ := mem_search_list v fun z q => (s H z).2 (o.2 z q)
    have l := (Computable2.ComputableAlg.mem_listsOfLength_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      certificate_valid l v⟩

end PeriodLatticeRealization
