module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.EffSharp.Adjunction.EtaleRelativeOf (paramSplit coeff_subst paramSplit_coeff_eq_zero
  bounded_paramSplit_coeff sum_eq_sum_off linearRelation aeval_linearRelation linearRelation_ne_zero exists_kernel)
open Fintype (card)

namespace EtaleParameters

def jacobianOff {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem exists_derivations {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (jacobianOff T q).det else 0 := by
  refine ⟨fun k => ∑ l, (jacobianOff T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (jacobianOff T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (jacobianOff T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [jacobianOff, mul_comm] using h
  · simpa [jacobianOff, mul_comm, hkj, Ne.symm hkj] using h

theorem aeval_det_ne_zero {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : EtaleAt T q x) :
    aeval x (jacobianOff T q).det ≠ 0 := by
  intro hdet
  set M := (jacobianOff T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdet, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_off T _ fun l hl => by simp [w, hl]]
    have hvi := congrFun hv ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, jacobianOff, Matrix.of_apply,
      Pi.zero_apply] at hvi
    rw [← hvi]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def piece {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def pieceProd {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, piece T ρ h j ^ (β j : ℕ)

theorem bounded_pieceProd {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded g (ρ i)) (hh : Bounded g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (pieceProd T ρ h β) := by
  have hgen : ∀ j, Bounded g (piece T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact BoundedLaws.bounded_mono hg (BoundedLaws.bounded_X _)
  have := BoundedLaws.bounded_prod Finset.univ (fun j => piece T ρ h j ^ (β j : ℕ)) fun j _ =>
    BoundedLaws.bounded_mono (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (BoundedLaws.bounded_pow (hgen j) (β j : ℕ))
  simpa [pieceProd] using this

theorem subst_pieceProd {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (pieceProd T ρ h β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) j ^ (β j : ℕ) := by
  simp only [subst, pieceProd, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [piece]

def relation {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ} (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem bounded_relation {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded b (y β)) :
    Bounded (b + card J * D + card (J → Fin (D + 1))) (relation y) := by
  have hmon : ∀ β : J → Fin (D + 1), Bounded (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := BoundedLaws.bounded_prod (σ := π ⊕ J) Finset.univ (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      BoundedLaws.bounded_mono (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (BoundedLaws.bounded_pow (BoundedLaws.bounded_X (Sum.inr j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := BoundedLaws.bounded_sum Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => BoundedLaws.bounded_mul (BoundedLaws.bounded_rename (hy β) _) (hmon β)
  simpa [relation] using this

theorem subst_relation {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    subst p (relation y) = linearRelation fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (linearRelation _), aeval_linearRelation]
  simp only [relation, map_sum, map_mul, map_prod, map_pow, subst, aeval_rename, aeval_X, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def regroup {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def lowestPart {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename regroup V)).coeff β

theorem map_subst_sumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) : MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename regroup V)) = sumAlgEquiv κ N O (subst p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ =>
    simp only [subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [regroup]

theorem subst_lowestPart {π N O κ : Type} [CommRing κ] (p : π → κ) (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : subst p (lowestPart V β) = (sumAlgEquiv κ N O (subst p V)).coeff β := by
  rw [← map_subst_sumAlgEquiv, coeff_map]
  rfl

theorem eval_map_sumAlgEquiv {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem lowest_vanishes {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : EtaleAt T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hW0 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hne : W' ≠ 0 := fun h => hW0 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hmin⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hne)
  obtain ⟨Dr, hDr⟩ := exists_derivations T q
  have key := AbcNumberFields.Extra.Effective.Size.lowestCoeffVanishes (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (jacobianOff T q).det Dr (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_det_ne_zero T q x hx) hDr
    (by rw [hW', eval_map_sumAlgEquiv]; exact hW) (fun β' hβ' => hmin β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem size_le {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hfair⟩, hit⟩ := hS
  have hpow : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hfair b)
  have hself : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hpow b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hDM : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hpow g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hpow g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hpow M L _ le_rfl (by nlinarith))
  have hGM : G M ≤ G (G M) := by have := hself (G M); omega
  have hsmall : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hG2 := hmono hg₁
    have := hself (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hid : id ≤ G := fun b => by have := hself b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hid (show 4 ≤ 9 by norm_num) g).trans (hit g))

end EtaleParameters

open EtaleParameters in
theorem etaleParametersOf : EtaleParametersOf := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hρ₀ : ∀ i, Bounded (g + 1) (ρ i) := fun i => BoundedLaws.bounded_mono (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded (g + 1) h := BoundedLaws.bounded_mono (Nat.le_succ g) hh
  have hJ : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hbd : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded n (pieceProd T ρ h β) := fun β => by
    simpa [hJ] using bounded_pieceProd T ρ h (Nat.le_add_left 1 g) hρ₀ hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (paramSplit (pieceProd T ρ h β)).coeff m with hA
  have hAeval : ∀ m β, aeval p (A m β) = (subst p (pieceProd T ρ h β)).coeff m :=
    fun m β => (coeff_subst _ _ _).symm
  have hcount : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hJ]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hsum₀⟩ := exists_kernel (fun β => subst p (pieceProd T ρ h β)) n
    (fun β m i hi => by rw [coeff_subst, paramSplit_coeff_eq_zero _ m i ((hbd β).1.trans_lt hi), map_zero])
    hcount
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hsum₀
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAeval, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hsys⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => BoundedLaws.bounded_mono (Nat.le_add_left _ _) (bounded_paramSplit_coeff (hbd β) m)) hex
  have hsum : ∑ β, aeval p (y β) • subst p (pieceProd T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hsys m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAeval, mul_comm]
  have hW0 : subst p (relation y) ≠ 0 := by
    rw [subst_relation]
    exact linearRelation_ne_zero fun h0 => hβ₀ (congrFun h0 β₀)
  have hWev : aeval (Sum.elim (fun j : {i // i ∉ T} => subst p (ρ j))
      fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) (subst p (relation y)) = 0 := by
    rw [subst_relation, aeval_linearRelation, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_pieceProd]
  obtain ⟨β, hH0, hHev⟩ := lowest_vanishes T (fun i => subst p (ρ i)) x _ hx _ hW0 hWev
  refine ⟨lowestPart (relation y) β, ?_, ?_, ?_⟩
  · have hsz := size_le hS hcard hD
    have hb := BoundedLaws.bounded_coeff_sumAlgEquiv
      (BoundedLaws.bounded_rename (bounded_relation y hyb) regroup) β
    refine BoundedLaws.bounded_mono ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hJ] at hsz ⊢
    exact hsz
  · rw [subst_lowestPart]
    exact hH0
  · have hpt : (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [subst_lowestPart, hpt]
    exact hHev

end AbcNumberFields.V.Four
