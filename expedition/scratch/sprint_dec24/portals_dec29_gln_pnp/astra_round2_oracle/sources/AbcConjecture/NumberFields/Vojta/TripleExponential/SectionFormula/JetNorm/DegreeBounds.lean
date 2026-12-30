module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.Vojta.Taylor.RootLift

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.JetNormOf
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem mem_dLe_mono {x y : ℝ} (h : x ≤ y) {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K 1 x) :
    Q ∈ weightedDegreeLE p dep K 1 y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem C_mem_dLe (r : K) : (C r : O K dep) ∈ weightedDegreeLE p dep K 1 0 :=
  mem_dLe.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [deg]

theorem one_mem_dLe : (1 : O K dep) ∈ weightedDegreeLE p dep K 1 0 := by
  simpa using C_mem_dLe (p := p) (dep := dep) (1 : K)

theorem X_mem_dLe (v : Var dep) : (X v : O K dep) ∈ weightedDegreeLE p dep K 1 (dv p v) :=
  mem_dLe.2 fun a ha => by
    have e : (X v : O K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [deg, Finsupp.weight_apply]

theorem prod_pow_mem_dLe {κ : Type} (s : Finset κ) (x : κ → O K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ weightedDegreeLE p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ weightedDegreeLE p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_dLe (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact dLe_mul (dLe_pow (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_dLe {ι' : Type} {dep' : ι' → ℕ} (x : Var dep → O K dep')
    (hx : ∀ v, x v ∈ weightedDegreeLE p dep' K 1 (dv p v)) {β : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K 1 β) :
    aeval x Q ∈ weightedDegreeLE p dep' K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := dLe_mul (C_mem_dLe (p := p) (dep := dep') (Q.coeff a))
    (prod_pow_mem_dLe a.support x (fun v => a v) (fun v => dv p v) fun v _ => hx v)
  refine mem_dLe_mono ?_ h1
  have h2 := mem_dLe.1 hQ a ha
  simpa [deg, Finsupp.weight_apply, Finsupp.sum] using h2

theorem eval₂_int_mem_dLe {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → O K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ weightedDegreeLE p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ weightedDegreeLE p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (O K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := dLe_mul (C_mem_dLe (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prod_pow_mem_dLe a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine mem_dLe_mono ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem coeff_mul_mem_dLe {c c' : ℝ} {f g : Polynomial (O K dep)}
    (hf : ∀ k, f.coeff k ∈ weightedDegreeLE p dep K 1 c) (hg : ∀ k, g.coeff k ∈ weightedDegreeLE p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ weightedDegreeLE p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => dLe_mul (hf _) (hg _)

theorem coeff_prod_mem_dLe {κ : Type} (s : Finset κ) (f : κ → Polynomial (O K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ weightedDegreeLE p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ weightedDegreeLE p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact one_mem_dLe
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine mem_dLe_mono (le_of_eq (by push_cast; ring)) (coeff_mul_mem_dLe (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem coeff_det_mem_dLe {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (O K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ weightedDegreeLE p dep K 1 c) : ∀ k, A.det.coeff k ∈ weightedDegreeLE p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := coeff_prod_mem_dLe Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem coeff_charpoly_mem_dLe {m : ℕ} (M : Matrix (Fin m) (Fin m) (O K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ weightedDegreeLE p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ weightedDegreeLE p dep K 1 (m * c) :=
  coeff_det_mem_dLe M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact mem_dLe_mono hc one_mem_dLe
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def levelZeroVar {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : Var fun _ : ι => n := ⟨(i, 0), hn⟩

def mapVar {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : Var fun _ : ι => n) : Var fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem varDegree_levelZeroVar {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    dv p (levelZeroVar hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [dv, levelZeroVar]

theorem varDegree_mapVar {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : Var fun _ : ι => n) :
    dv p (mapVar f u) = dv p u := by
  simp [dv, mapVar]

theorem aeval_mulVec {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring


section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)

theorem coeff_zero_evalAt {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalAt c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (evalAt c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [evalAt, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem evalAt_ringHom {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (fun g => f (c g)) (fun i => f (x i)) P = f (evalAt c x
        P) := by
  rw [evalAt, evalAt, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem evalRoot_ringHom {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalRoot (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (evalRoot c x Θ a) := by
  rw [evalRoot, evalRoot, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (evalAt_ringHom f c x)

theorem satisfies_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : Satisfies I c) : Satisfies I fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem isPoint_map_ringHom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint 𝓜 c T Θ v) :
    IsPoint 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [evalAt_ringHom]; exact h1.map f, by rw [evalRoot_ringHom, h2, map_zero],
    fun g => by rw [evalAt_ringHom, evalRoot_ringHom, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (Kb p))

def levelZero : MvPolynomial (γ ⊕ Fin s) ℤ →+* O (Kb p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (levelZeroVar hn
      i))

variable {p n hn c}

theorem ev_levelZero {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (Kb p) (fun _ : Fin s => n) T (levelZero p n hn c P) =
      (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T P).coeff 0 := by
  rw [coeff_zero_evalAt]
  have h : (ev (Kb p) (fun _ : Fin s => n) T).toRingHom.comp (levelZero p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (Kb p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [levelZero, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact ev_X T _
  exact DFunLike.congr_fun h P

theorem eval_levelZero {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (levelZero p n hn c)).map (ev (Kb p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (evalRoot (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (Kb p) (fun _ : Fin s => n) T).toRingHom.comp (levelZero p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact ev_levelZero T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, evalRoot, ← WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
  (c : γ → WittVector p (Kb p))

def rootEquation : Polynomial (Localization.Away (levelZero p n hn c 𝓜.dl)) :=
  (𝓜.W.map (levelZero p n hn c)).map (algebraMap _ _)

theorem rootEquation_monic : (rootEquation 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem exists_universalPoint {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I) (hc : Satisfies
    I c) :
    ∃ (Tu : Pt p (Fin s) (AdjoinRoot (rootEquation 𝓜 hn c)))
      (Θu : WittVector p (AdjoinRoot (rootEquation 𝓜 hn c))) (vu : Pt p Φ (AdjoinRoot
          (rootEquation 𝓜 hn c))),
      IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) _) (c g)) Tu Θu vu ∧
      (∀ P, ev (Kb p) (fun _ : Fin s => n) Tu P =
        algebraMap _ _ (algebraMap _ (Localization.Away (levelZero p n hn c 𝓜.dl)) P)) ∧
      Θu.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (rootEquation 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (rootEquation 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (rootEquation 𝓜 hn c)
  set δ := levelZero p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (Kb p) A).injective p
  let ι : (O (Kb p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let Tu : Pt p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have hTu : ∀ P, ev (Kb p) (fun _ : Fin s => n) Tu P =
      algebraMap _ A (algebraMap (O (Kb p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (Kb p) (fun _ : Fin s => n) Tu = (IsScalarTower.toAlgHom (Kb p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (Kb p) (O (Kb p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [ev_X]
      simp [Tu, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (Kb p) A) (c g)
  have hc' : Satisfies I c' := satisfies_ringHom (WittVector.map (algebraMap (Kb p) A)) hc
  have hc0 : Satisfies I fun g => cc (c' g) := satisfies_ringHom cc hc'
  set D := evalAt c' Tu 𝓜.dl with hD
  have hDu : IsUnit (cc D) := by
    have h := ev_levelZero (hn := hn) (c := c) Tu 𝓜.dl
    rw [hTu] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have hθ0 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have hroot0 : cc (evalRoot c' Tu θ 𝓜.W) = 0 := by
    have h := eval_levelZero 𝓜 (hn := hn) (c := c) Tu θ
    have hev : (ev (Kb p) (fun _ : Fin s => n) Tu).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext hTu
    rw [hev, ← Polynomial.map_map, hθ0] at h
    rw [show cc (evalRoot c' Tu θ 𝓜.W) = (evalRoot c' Tu θ 𝓜.W).coeff 0 from rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (rootEquation 𝓜 hn c)
  have hW' : IsUnit (cc (evalRoot c' Tu θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := hDu
    have hpt := hM A (fun g => cc (c' g)) (fun i => cc (Tu i)) (cc θ)
      (fun f => evalRoot (fun g => cc (c' g)) (fun i => cc (Tu i)) (cc θ) (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [evalAt_ringHom, ← hu]; exact u.isUnit) (by rw [evalRoot_ringHom, hroot0])
      (fun f => by rw [evalAt_ringHom, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← evalRoot_ringHom]
    exact hpt.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (evalAt c' Tu)
  obtain ⟨Θu, hΘu, hΘθ⟩ := RootLift.rootLift p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact hroot0)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have hDu' : IsUnit (D.coeff 0) := hDu
  obtain ⟨u, hu⟩ := hDu
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := RootLift.rootLift p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using hDu')
  have hDy : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨Tu, Θu, fun f => y * evalRoot c' Tu Θu (𝓜.el f),
    ⟨⟨⟨D, y, hDy, by rw [mul_comm]; exact hDy⟩, rfl⟩,
      (by rw [evalRoot, ← Polynomial.eval_map]; exact hΘu),
      fun f => by rw [← mul_assoc, hDy, one_mul]⟩, hTu, ?_⟩
  rw [hΘθ 0 one_pos, hθ0]

theorem norm_ne_zero_of_generic (hδ : levelZero p n hn c 𝓜.dl ≠ 0)
    (Tu : Pt p (Fin s) (AdjoinRoot (rootEquation 𝓜 hn c)))
    (hTu : ∀ P, ev (Kb p) (fun _ : Fin s => n) Tu P =
      algebraMap _ _ (algebraMap _ (Localization.Away (levelZero p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (rootEquation 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (Kb p) Ω] (ψ : AdjoinRoot (rootEquation 𝓜 hn c) →ₐ[Kb p]
        Ω),
      Function.Injective (ev (Kb p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (Tu
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (levelZero p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (levelZero p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (rootEquation_monic 𝓜 hn c)
  have : Module.Free (Localization.Away (levelZero p n hn c 𝓜.dl)) (AdjoinRoot (rootEquation 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (levelZero p n hn c 𝓜.dl)) (AdjoinRoot (rootEquation 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (levelZero p n hn c 𝓜.dl)))
  let Sm := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (rootEquation 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (levelZero p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (levelZero p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (levelZero p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := Sm) y
  rw [hN, map_zero] at hL
  have hnu : ¬ IsUnit (algebraMap (AdjoinRoot (rootEquation 𝓜 hn c)) Sm y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (rootEquation
      𝓜 hn c)) Sm y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (Sm ⧸ m)
  let ψ : AdjoinRoot (rootEquation 𝓜 hn c) →+* Ω := (algebraMap (Sm ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (rootEquation 𝓜 hn c)) Sm))
  have hψx : ψ y = 0 := by
    change algebraMap (Sm ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (rootEquation 𝓜 hn
        c)) Sm y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (Kb p) Ω := (ψ.comp (algebraMap (Kb p) (AdjoinRoot (rootEquation 𝓜 hn
      c)))).toAlgebra
  let ψK : AdjoinRoot (rootEquation 𝓜 hn c) →ₐ[Kb p] Ω := { ψ with commutes' := fun r => rfl }
  have hev : ∀ P, ev (Kb p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (Tu i)) P =
      ψ (algebraMap _ (AdjoinRoot (rootEquation 𝓜 hn c)) (algebraMap _ (Localization.Away
          (levelZero p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← hTu]
    exact (map_ev ψK Tu P).symm
  have hinj : Function.Injective (ev (Kb p) (fun _ : Fin s => n) fun i => WittVector.map ψ (Tu i))
      := by
    have h1 : Function.Injective (algebraMap (O (Kb p) fun _ : Fin s => n) (Localization.Away
        (levelZero p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (levelZero p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (Sm ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L Sm))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (rootEquation 𝓜 hn c)) r) = ((algebraMap (Sm ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L Sm))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (levelZero p n hn c 𝓜.dl))
          (AdjoinRoot (rootEquation 𝓜 hn c)) Sm,
        ← IsScalarTower.algebraMap_apply (Localization.Away (levelZero p n hn c 𝓜.dl)) L Sm]
    intro P P' hPP
    rw [hev, hev, h4, h4] at hPP
    exact h1 (h2 (h3 hPP))
  exact hy Ω ψK hinj hψx

end Universal

end AbcNumberFields.V.Four.JetNormOf
