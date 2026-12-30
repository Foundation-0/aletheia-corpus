module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.RemovingCarries

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

abbrev vP (p j a b : ℕ) : NameSampleSpace → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pair (vE p j a) (vE p j b)
def vD (p j a b : ℕ) [Fact p.Prime] : NameSampleSpace → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (digitVectorEquiv p (j + 1)) (digitVectorEquiv p (j + 1)) ∘ vP p j a b
def negAt (W : ResData p) (j m m' : ℕ) : W.M.F :=
  negLev W (namePair p j 0 1 ∪ namePair p j m m') (vP p j 0 1) (vP p j m m')
def negInDigitChart (W : ResData p) (j m m' : ℕ) : W.M.F :=
  negLev W (namePair p j 0 1 ∪ namePair p j m m') (vD p j 0 1) (vD p j m m')
def uSeq (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • negAt W j (2 * i + 2) (2 * i + 3)
def xi₂ (W : ResData p) (j : ℕ) : W.M.F := ResidueFiltrationSum W (j + 1) (vE p j 0) ⊞₂ ResidueFiltrationSum W (j + 1) (vE p j 1)

theorem gen_pairVariable {a b : ℕ} (h : a ≠ b) : Gen (namePair p j a b) (vD p j a b) :=
  (gen_two h).bij ((digitVectorEquiv p (j + 1)).prodCongr (digitVectorEquiv p (j + 1))).bijective
theorem tens_digitSum (D : Digits W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : tens (dS D γ) (dS D γ') (vD p j a b) =
    digitSum D (j + 1) γ (vE p j a) ⊞₂ digitSum D (j + 1) γ' (vE p j b) := by
  rw [tens, dS, dS]
  congr 2 <;> exact funext fun ω => (digitVectorEquiv p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem namePair_subset {a b d : ℕ} (ha : a < d) (hb : b < d) : namePair p j a b ⊆ nms (p ^ (j + 1)) ιE d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem unif_add {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : NameSampleSpace → Γ} (h : Unif (pair e e')) :
    Unif (pair (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := unif_pair_iff.1 h
  have sh := Indep.shear u i fun z => Equiv.addRight z
  unif_pair_iff.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ Ξ' : W.M.F}
theorem Ray.keeps_carryFreeForm (R : Ray W j d Ξ Ξ') {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Fil.Keeps Ξ Ξ' (FZ W (pl 1 1 (vE p j a) (vE p j b))) := by
  obtain ⟨D⟩ := exists_digits (W := W)
  have u := (unif_pair_iff.1 (uniform_carryFreeForm one_ne_zero 1 (gen_two (p := p) (j := j) hab).unif)).1
  rw [← digitSum_one (D := D) u]
  refine R.dig D _ (fun _ => IsBoundedBorelProfile.const 1) _ u fun i hi ω ω' e => ?_
  rw [digit_comp_pl _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem Ray.keeps_digitSum_vE (R : Ray W j d Ξ Ξ') (D : Digits W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) {a : ℕ}
    (ha : a < d) : Fil.Keeps Ξ Ξ' (digitSum D (j + 1) γ (vE p j a)) :=
  R.dig D γ hγ _ (gen_carryVariable a).unif fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem Ray.near_F (R : Ray W j d Ξ Ξ') (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Near Ξ (FZ W fun ω => vE p j a ω + vE p j b ω) (FZ W (pl 1 1 (vE p j a) (vE p j b))) := by
  have g := gen_two (p := p) (j := j) hab
  have on : ∀ {Z : NameSampleSpace → ZMod (p ^ (j + 1))}, FunOf Z (vP p j a b) → LivesOn (namePair p j a b) (FZ W Z) := fun f =>
    g.livesOn ((fix_varFiltration (g.unif.1.funOf f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (funOf_comp (vP p j a b) fun x => x.1 + x.2))
    (on (funOf_comp (vP p j a b) fun x => (digitVectorEquiv p _).symm (1 • digitVectorEquiv p _ x.1 + 1 • digitVectorEquiv p _ x.2)))).trans
    (chart_F hp g.unif)

theorem Ray.near_neg (R : Ray W j d Ξ Ξ') (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : Fix (vP p j 0 1) u) (hb : Fix (vP p j 0 1) b) (kb : Fil.Keeps Ξ Ξ' b)
    (near : Near (xi₂ W j) u b) (θ : ℝ≥0) :
    Near Ξ (u ⊞₂ θ • negAt W j m m') (b ⊞₂ θ • negInDigitChart W j m m') ∧ Fil.Keeps Ξ Ξ' (b ⊞₂ θ • negInDigitChart W j m m') := by
  have g₀ := gen_two (p := p) (j := j) zero_ne_one
  have g₁ := gen_two (p := p) (j := j) hm.2.2
  have disj : Disjoint (namePair p j 0 1) (namePair p j m m') := disjoint_namePair (by omega)
  have g := g₀.pair g₁ disj
  have cone := isCone_keeps R.opp
  let A : NameSampleSpace → _ := fun ω => vP p j 0 1 ω + vP p j m m' ω
  let A' : NameSampleSpace → _ := fun ω => vD p j 0 1 ω + vD p j m m' ω
  obtain ⟨uA, -, iA⟩ := unif_pair_iff.1 (unif_add (unif_swap g.unif))
  obtain ⟨uA', -, iA'⟩ := unif_pair_iff.1 (unif_add (unif_swap ((gen_pairVariable zero_ne_one).pair (gen_pairVariable hm.2.2) disj).unif))
  simp only [add_comm (vP p j m m' _)] at uA iA
  simp only [add_comm (vD p j m m' _)] at uA' iA'
  replace iA' : Indep A' (vP p j 0 1) := iA'.mono (fun _ _ e => e) fun _ _ e =>
    ((digitVectorEquiv p (j + 1)).prodCongr (digitVectorEquiv p (j + 1))).injective e
  have eA := varFiltration_pair (W := W) (unif_parts uA).2.2
  have uB : Unif (pair (pl 1 1 (vE p j 0) (vE p j m)) (pl 1 1 (vE p j 1) (vE p j m'))) := by
    convert uA'.comp (balanced_equiv ((digitVectorEquiv p (j + 1)).symm.prodCongr (digitVectorEquiv p (j + 1)).symm)) using 1
    funext ω
    simp [pl, vD]
  have eB := varFiltration_pair (W := W) (unif_pair_iff.1 uB).2.2
  have eA' : FZ W A' = FZ W (pl 1 1 (vE p j 0) (vE p j m)) ⊞₂ FZ W (pl 1 1 (vE p j 1) (vE p j m')) := by
    rw [← eB.1]
    refine varFiltration_congr (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', pl, vD] using e
  have k₀ := R.keeps_carryFreeForm (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.keeps_carryFreeForm (a := 1) (by omega) hd.2 (by omega)
  have kA : Fil.Keeps Ξ Ξ' (θ • FZ W A') := cone.smul θ _ (eA' ▸ cone.box _ k₀ _ k₁)
  have nA : Near Ξ (FZ W A) (FZ W A') := by
    rw [eA', show FZ W A = _ from eA.1]
    exact (near_inner_le_and_near_box R.opp k₀ k₁ (R.near_F hp (by omega) hd.1 (by omega)) (R.near_F hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : Near Ξ u b := by
    rw [Near, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.livesOn hu) (g₀.livesOn hb)]
    exact near
  have n₁ : Near Ξ (u ⊞₂ θ • FZ W A) (b ⊞₂ θ • FZ W A') := (near_inner_le_and_near_box R.opp kb kA nu (near_smul nA θ)).2 (by
    rw [coneInner_smul_right, coneInner_smul_right, coneInner_comm, coneInner_comm u, N_var iA (inInvariantPolarCone_variableFiltration uA.1) (fix_varFiltration uA.1) hu,
      N_var iA' (inInvariantPolarCone_variableFiltration uA'.1) (fix_varFiltration uA'.1) hb])
  set B := Blk.names (namePair p j 0 1 ∪ namePair p j m m')
  have fA : FunOf A (pair (vP p j 0 1) (vP p j m m')) := funOf_comp (pair _ _) fun x => x.1 + x.2
  have fA' : FunOf A' (pair (vP p j 0 1) (vP p j m m')) :=
    funOf_comp (pair _ _) fun x => Prod.map (digitVectorEquiv p _) (digitVectorEquiv p _) x.1 + Prod.map (digitVectorEquiv p _) (digitVectorEquiv p _) x.2
  have ou : B.LivesOnBlock u := on_of_is g.is (hu.mono (funOf_fst _ _))
  have ob : B.LivesOnBlock b := on_of_is g.is (hb.mono (funOf_fst _ _))
  have oA : B.LivesOnBlock (FZ W A) := on_of_is g.is ((fix_varFiltration uA.1).mono fA)
  have oA' : B.LivesOnBlock (FZ W A') := on_of_is g.is ((fix_varFiltration uA'.1).mono fA')
  have kn : Fil.Keeps Ξ Ξ' (B.neg W) := by
    rw [block_names_neg_eq_negT]
    exact R.neg _ (Finset.union_subset (namePair_subset (by omega) (by omega)) (namePair_subset hd.1 hd.2))
  have kt : Fil.Keeps Ξ Ξ' (B.top W) := by
    obtain ⟨D⟩ := exists_digits (W := W)
    have kF : ∀ a < d, Fil.Keeps Ξ Ξ' (FZ W (vE p j a)) := fun a ha =>
      digitSum_one (D := D) (gen_carryVariable (p := p) (j := j) a).unif ▸ R.keeps_digitSum_vE D (fun _ => IsBoundedBorelProfile.const 1) ha
    rw [g.is.top, (varFiltration_pair (g₀.indep g₁ disj)).1, (varFiltration_pair (unif_pair_iff.1 g₀.unif).2.2).1,
      (varFiltration_pair (unif_pair_iff.1 g₁.unif).2.2).1]
    exact cone.box _ (cone.box _ (kF 0 (by omega)) _ (kF 1 (by omega))) _ (cone.box _ (kF m hd.1) _ (kF m' hd.2))
  have k₂ := cone.box _ kb _ kA
  rw [negAt, negInDigitChart, negLev, negLev, ← block_names_neg_eq_negT, box_smul_neg ou oA, box_smul_neg ob oA']
  refine ⟨(near_inner_le_and_near_box R.opp k₂ (cone.smul θ _ kn) n₁ (near_refl _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ kn)⟩
  have h₁ := inner_le_inner_add_dRay_mul_norm (x := u ⊞₂ θ • FZ W A) R.opp k₂ kt
  have h₂ : _ + _ = _ := par_top ((cone_on B).1.box _ ou _ ((cone_on B).1.smul θ _ oA))
  have h₃ : _ + _ = _ := par_top ((cone_on B).1.box _ ob _ ((cone_on B).1.smul θ _ oA'))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [coneInner_smul_right, coneInner_smul_right]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem livesOn_uSeq {u : W.M.F} (hu : Fix (vP p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    LivesOn (namePair p j 0 1 ∪ namePair p j (2 * i + 2) (2 * i + 3)) (uSeq j θ u i) :=
  (cone_livesOn _).1.box _ (((gen_two zero_ne_one).livesOn hu).mono Finset.subset_union_left) _
    ((cone_livesOn _).1.smul θ _
      (livesOn_negLev (gen_two zero_ne_one) (gen_two (by omega)) (disjoint_namePair (by omega))))

theorem upper (D : Digits W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : Fix (vP p j 0 1) u)
    (near : Near (xi₂ W j) u (digitSum D (j + 1) γ (vE p j 0) ⊞₂ digitSum D (j + 1) γ' (vE p j 1)))
    (hξ : ξ = digitSum D (j + 1) (γ - fun _ _ => θ) (vE p j 0) ⊞₂ digitSum D (j + 1) (γ' - fun _ _ => θ) (vE p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ nrm (bar (fun i => uSeq j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ nrm ξ ^ 2 + C / (N + 1) ∧
      ∀ x, LivesOn (namePair p j 0 1) x →
        dRay (xi₂ W j) x ξ ≤ dist x (bar (fun i => uSeq j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := gen_two (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := unif_pair_iff.1 g₀.unif
  have data := (negData_digitSum (n := j + 1) D hγ θ).tens (negData_digitSum (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (γ i)) → ∀ i, IsBoundedBorelProfile p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).sub measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (γ i)) → ∀ i, IsBoundedBorelProfile p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have fξ : Fix (vP p j 0 1) ξ := hξ ▸ fix_pair (isNormalPoint_digitSum (pos hγ)).eqv (isNormalPoint_digitSum (pos hγ')).eqv g₀.unif
  have eb := (two_add D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.unif).1
  rw [split, split, ← hξ, ← tens_digitSum D (γ ⊓ _)] at eb
  have hip : θ * ip ξ (FZ W (vD p j 0 1)) ≤
      ip ξ (tens (dS D (γ ⊓ fun _ _ => θ)) (dS D (γ' ⊓ fun _ _ => θ)) (vD p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (γ i)) → ∀ {L : NameSampleSpace → ZMod (p ^ (j + 1))}, Unif L →
        ip (digitSum D _ (γ - fun _ _ => θ) L) (digitSum D _ (fun _ _ => θ) L) =
          ip (digitSum D _ (γ - fun _ _ => θ) L) (digitSum D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(digitSum_add (pos hγ) (fun _ => IsBoundedBorelProfile.const θ) 1 hL).2.2, (digitSum_add (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← coneInner_smul_right, varFiltration_congr (Z := vD p j 0 1) (Z' := vP p j 0 1) (funOf_comp _ _) fun _ _ e =>
        ((digitVectorEquiv p (j + 1)).prodCongr (digitVectorEquiv p (j + 1))).injective e,
      (varFiltration_pair (unif_pair_iff.1 g₀.unif).2.2).1, smul_box, ← digitSum_const D θ u₀, ← digitSum_const D θ u₁, tens_digitSum, hξ,
      (two_add D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.unif).2,
      (two_add D (pos hγ) (pos hγ') (fun _ => IsBoundedBorelProfile.const θ) (fun _ => IsBoundedBorelProfile.const θ) g₀.unif).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨nrm (tens (dS D ((fun _ _ => θ) - γ)) (dS D ((fun _ _ => θ) - γ')) (vD p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, Ξ', R⟩ := exists_ray W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.bar (gen_pairVariable zero_ne_one) (J := fun i => namePair p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => gen_pairVariable (by omega)) (fun i => disjoint_namePair (by omega)) (fun i i' h => disjoint_namePair (by omega))
    (fξ.mono fun _ _ e => ((digitVectorEquiv p (j + 1)).prodCongr (digitVectorEquiv p (j + 1))).injective e) hip N
  rw [← eb] at b₁ b₂
  have cone := isCone_keeps R.opp
  have step := fun i => R.near_neg hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (fix_pair (isNormalPoint_digitSum hγ).eqv (isNormalPoint_digitSum hγ').eqv g₀.unif)
    (cone.box _ (R.keeps_digitSum_vE D hγ (by omega)) _ (R.keeps_digitSum_vE D hγ' (by omega))) near θ
  have d3 := nrm_bar_dRay R.opp (fun i => (step i).2) (fun i => (step i).1) N
  rw [bar_congr (v := fun i => uSeq j θ u (m + i)) fun i hi => by rw [min_eq_left hi, uSeq],
    bar_congr (u := fun i => _ ⊞₂ θ • negInDigitChart W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, dRay_nonneg _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [xi₂, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.livesOn fξ), add_assoc]
  exact (dRay_triangle _ _ _ _).trans (add_le_add (dRay_le _ _ _) ((dRay_triangle _ _ _ _).trans
    (add_le_add le_rfl ((dRay_le _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end AbcFoundations.JetTheory.CutLift
