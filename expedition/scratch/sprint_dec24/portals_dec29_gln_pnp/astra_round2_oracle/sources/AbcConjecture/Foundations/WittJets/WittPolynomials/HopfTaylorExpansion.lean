module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Grading
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Carry

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_X (z : Pt p ι S) (v : Var dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem ev_congr {z z' : Pt p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ev_X, ev_X]
  exact WittTaylor.truncate_eq_iff.1 (h v.1.1) v.1.2 v.2

theorem map_ev (φ : S →ₐ[K] S') (z : Pt p ι S) (Q : O K dep) :
    φ (ev K dep z Q) = ev K dep (Pt.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (Pt.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ev_X, ev_X, Pt.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem Pt.map_add (f : S →+* S') (x y : Pt p ι S) : Pt.map f (x + y) = Pt.map f x + Pt.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem Pt.map_integerPoint (f : S →+* S') (z : ι → ℤ) : Pt.map f (auxiliaryPoint p S z) = auxiliaryPoint p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_map_uni (z : Pt p ι S) (l : ι) :
    WittVector.truncate (dep l) (Pt.map (ev K dep z : O K dep →+* S) (uni p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar hj]
  exact ev_X z _

theorem ev_uni (Q : O K dep) : ev K dep (uni p dep K) Q = Q := by
  have : ev K dep (uni p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ev_X, WittTaylor.uni_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ev_zero (Q : O K dep) : ev K dep (0 : Pt p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : Pt p ι K) = aeval (0 : Var dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem truncate_integerPoint_eq_of_modEq [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (auxiliaryPoint p S z l) = WittVector.truncate n (auxiliaryPoint p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : auxiliaryPoint p S z' l = auxiliaryPoint p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [auxiliaryPoint, auxiliaryPoint, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem coeff_zero_integerPoint (z : ι → ℤ) (l : ι) : (auxiliaryPoint p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem D_apply (I : Mon dep) (Q : O K dep) : D p K I Q = (cop p dep K Q).coeff I := rfl

private theorem Pt.map_map {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : Pt p ι A) : Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := by
  funext l
  ext j
  simp only [Pt.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem Pt.map_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Pt.map f (0 : Pt p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_uni_of_X {A B : Type} [CommRing A] [CommRing B] (f : O A dep →+* O B dep)
    (hf : ∀ v, f (X v) = X v) : Pt.map f (uni p dep A) = uni p dep B := by
  funext l
  ext1 j
  rw [Pt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [WittTaylor.uni_coeff_mkVar hj, WittTaylor.uni_coeff_mkVar hj, hf]
  · simp [uni, hj]

omit [Fact p.Prime] in
private theorem ev_uni_eq_map (Q : O K dep) :
    ev K dep (uni p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (uni p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, WittTaylor.uni_coeff, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def pair (x η : Pt p ι S) : O (O K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem pair_cop (x η : Pt p ι S) (Q : O K dep) :
    pair dep K x η (cop p dep K Q) = ev K dep (x + η) Q := by
  rw [cop, map_ev, Pt.map_add, Pt.map_map]
  refine DFunLike.congr_fun (ev_congr fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, pair, aevalTower_comp_C, truncate_map_uni]
  congr 1
  refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem pair_monomial (x η : Pt p ι S) (I : Mon dep) (R : O K dep) :
    pair dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, pair, aevalTower_C]
  simp only [map_pow, aevalTower_X, ev_X]

omit [Fact p.Prime] in
private theorem pair_apply (x η : Pt p ι S) {G : O (O K dep) dep} {s : Finset (Mon dep)} (hs : G.support ⊆ s) :
    pair dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => pair_monomial x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem taylor (x η : Pt p ι S) (Q : O K dep) {s : Finset (Mon dep)} (hs : (cop p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← pair_cop, pair_apply x η hs]
  rfl

private theorem coeff_ev_add_uni (x : Pt p ι S) (I : Mon dep) (Q : O K dep) :
    (ev K dep (Pt.map (C : S →+* O S dep) x + uni p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (cop p dep K Q) =
      ev K dep (Pt.map (C : S →+* O S dep) x + uni p dep S) Q := by
    rw [cop, map_ev, Pt.map_add, Pt.map_map,
      map_uni_of_X (A := O K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_congr fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
    rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar hj]
    exact (map_C _ _).trans (congrArg C (ev_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem D_zero : D p K (0 : Mon dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (pair dep K (uni p dep K) 0 : O (O K dep) dep →+* O K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, pair, aevalTower_C, ev_uni, constantCoeff_C]
    · rw [RingHom.coe_coe, pair, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := pair_cop (uni p dep K) 0 Q
  rw [add_zero, ev_uni, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constantCoeff_D (I : Mon dep) (Q : O K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← ev_zero (p := p), ← coeff_ev_add_uni, Pt.map_zero, zero_add, ev_uni]

theorem D_mul [DecidableEq ι] (I : Mon dep) (Q R : O K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [D_apply, map_mul, coeff_mul]
  rfl

theorem tw_D [DecidableEq ι] {I a : Mon dep} {Q : O K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, tw p b = tw p a + tw p I := by
  exact WittTaylor.tw_cop ha

theorem finite_tw [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : Mon dep | tw p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : Var dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : Var dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem D_D (I J : Mon dep) (Q : O K dep) {s : Finset (Mon dep)} (hs : (cop p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : O K dep, ev K dep (Pt.map (C : O (O K dep) dep →+* O (O (O K dep) dep) dep)
      (Pt.map (C : O K dep →+* O (O K dep) dep) (uni p dep K))) R = C (C R) := fun R => by
    rw [Pt.map_map]
    have h := map_ev (IsScalarTower.toAlgHom K (O K dep) (O (O (O K dep) dep) dep)) (uni p dep K) R
    rw [ev_uni] at h
    exact h.symm
  rw [D_apply I, cop, ← coeff_ev_add_uni, Pt.map_add, add_assoc, taylor _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, coeff_ev_add_uni, ev_uni_eq_map, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_D_comm (I J : Mon dep) (R : O K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : O K dep, ev K dep (Pt.map (C : O K dep →+* O (O K dep) dep) (uni p dep K)) T = C T := fun T => by
    have h := map_ev (IsScalarTower.toAlgHom K (O K dep) (O (O K dep) dep)) (uni p dep K) T
    rw [ev_uni] at h
    exact h.symm
  rw [D_apply J, cop, add_comm, taylor _ _ R (s := insert I (cop p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, ev_uni_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, ev_uni_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem D_comp [Finite ι] [DecidableEq ι] (I J : Mon dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_tw (p := p) (tw p I + tw p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    D_D I J Q (s := (finite_tw (p := p) (tw p I + tw p J)).toFinset ∪ (cop p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := tw_D (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem D_commute (I J : Mon dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, D_D I J Q subset_rfl, D_D J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_D_comm]

theorem D_map {A : Type} [CommRing A] (f : K →+* A) (I : Mon dep) (Q : O K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := coeff_ev_add_uni (uni p dep A) I Q
  rw [ev_uni_eq_map] at h
  refine Eq.trans ?_ h
  rw [D_apply, cop, ev, ev]
  exact congrArg (fun G : O (O A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem ev_tr (y : Pt p ι K) (x : Pt p ι S) (Q : O K dep) :
    ev K dep x (tr dep K y Q) = ev K dep (Pt.map (algebraMap K S) y + x) Q := by
  rw [tr, map_ev, Pt.map_add, Pt.map_map]
  refine DFunLike.congr_fun (ev_congr fun l => ?_) Q
  have hC : (ev K dep x : O K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_map_uni, hC]

theorem tr_zero : tr dep K (0 : Pt p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [tr, Pt.map_zero, zero_add, ev_uni]
  rfl

theorem tr_add (y y' : Pt p ι K) (Q : O K dep) : tr dep K (y + y') Q = tr dep K y (tr dep K y' Q) := by
  conv_rhs => rw [tr, ev_tr]
  rw [tr, Pt.map_add, add_comm (Pt.map _ y), add_assoc]
  rfl

theorem tr_congr {y y' : Pt p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    tr dep K y = tr dep K y' := by
  refine ev_congr fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
  rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, WittTaylor.truncate_eq_iff.1 (h l) j hj]

theorem coeff_tr (y : Pt p ι K) (I : Mon dep) (Q : O K dep) :
    (tr dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact coeff_ev_add_uni y I Q

theorem tr_D (y : Pt p ι K) (I : Mon dep) (Q : O K dep) :
    tr dep K y (D p K I Q) = D p K I (tr dep K y Q) := by
  rw [D_apply I (tr dep K y Q), cop, ev_tr, tr, ← coeff_ev_add_uni, Pt.map_add, Pt.map_map, add_assoc]
  rfl

theorem tw_tr [DecidableEq ι] {y : Pt p ι K} {a : Mon dep} {Q : O K dep} (ha : a ∈ (tr dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, tw p a l ≤ tw p b l) ∧ ∀ l, y l = 0 → tw p a l = tw p b l := by
  rw [mem_support_iff, coeff_tr, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := tw_D hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : tw p c l = 0 := by
    rw [tw, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hvl : v.1.1 ≠ l := by
      rintro rfl
      refine hne ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hv)]
    simp [hvl]
  rw [e, Pi.add_apply, h0, zero_add]

theorem D_single_X [DecidableEq ι] (v u : Var dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : Var dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [D_apply, WittTaylor.coeff_single_cop_X]
  refine ⟨?_, fun h => ?_, add_mem ?_ (WittTaylor.coeff_carry_mem u _)⟩
  · rintro rfl
    rw [WittTaylor.coeff_single_carry fun h => lt_irrefl _ h.2]
    simp
  · have hne : u ≠ v := by
      rintro rfl
      simp at h
    rw [WittTaylor.coeff_single_carry fun hv => h.elim (fun h => h hv.1.symm) fun h => lt_asymm h hv.2]
    simp [hne]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem D_single_mul [DecidableEq ι] (v : Var dep) (Q R : O K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [D_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [D_zero, add_comm]

theorem D_single_eq [Finite ι] [DecidableEq ι] (v : Var dep) (Q : O K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : Var dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : Mon dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [D_apply, algHom_C]
    change (C (C c) : O (O K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [D_single_mul, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : Var dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem pderiv_eq_zero [Finite ι] [DecidableEq ι] {l : ι} {Q : O K dep}
    (h : ∀ v : Var dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : Var dep) (hv : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := D_single_eq (p := p) v Q
    rw [h v hv, Finset.sum_eq_single v, (D_single_X v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(D_single_X v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hv
        have hlev : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (WittTaylor.var_ext hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end AbcFoundations.WittJets.WittPolynomials
