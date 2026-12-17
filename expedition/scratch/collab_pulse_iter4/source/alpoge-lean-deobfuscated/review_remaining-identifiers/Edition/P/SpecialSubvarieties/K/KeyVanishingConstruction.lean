/- Reading edition
Collects homogeneity, closure and product-locus lemmas, then builds a nonvanishing
homogeneous polynomial that vanishes on all lower-defect subvarieties, yielding the key
vanishing witness with controlled degree.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.S.SiegelActionSpecialSetCounting
import P.AdditionalResults.C.CountableAlgebraicClosureFields

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.KeyVanishingStatement
open Siegel2 Matrix MvPolynomial Polynomial5
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem eval_smul_of_isHomogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem eval_aeval2 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem subset_of_closed {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem dimension_le_of_height_count (f : IsTrivialOn) (lv : logT g M) {W : Set (CoordinateFamily g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : HasBoundedThetaRelations K M w ω W) : complexDimension2 M W ≤ w := by
  have hFinMod := f.bounded8 g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hFinMod.ne τ (subset_of_closed hW.1 hτ))
  have e : complexDimension2 M W = _ := (f.hFieldInput _ _ _ _ _ hFinMod).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.hAdjointPairs _ _ (((f.hAnticommutators _ _ _ _ _ hFinMod).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [eval_aeval2, ← eval_smul_of_isHomogeneous hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have hApply := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.hSegment, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (thetaConstantAtLevel M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [hApply, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem rename_coeff_mem_rational {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ rationalSet) (m) :
    (rename c P).coeff m ∈ rationalSet := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem update_mem {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem effective_etale_lifting_of_growth (matrixBlock : BlockDiagonalCompat) {P : MvPolynomial (LayeredIndex (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → CoordinateFamily g}
    (h : ∀ i, τ i ∈ siegelProof g) (i : Fin j) : ∃ Q : MvPolynomial (LayeredIndex g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ siegelProof g, eval (thetaConstantAtLevel M x) Q = eval (thetaConstantAtLevel M (shiftedVertexProduct (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, thetaConstantAtLevel M (τ l) (c ∘ Sum.map (certificateBoxes l) (certificateBoxes l))) *
    X (c ∘ Sum.map (certificateBoxes i) (certificateBoxes i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [eval_aeval2]
  congr 2
  funext c
  rw [((matrixBlock g j).1 _ (update_mem h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (CoordinateFamily g)} (hV : Sub M V) {P Q : MvPolynomial (LayeredIndex g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : CoordinateFamily g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (thetaConstantAtLevel M a) P ≠ 0)
    (hQb2 : eval (thetaConstantAtLevel M b) Q ≠ 0) : ∃ x ∈ V, eval (thetaConstantAtLevel M x) P ≠ 0 ∧ eval (thetaConstantAtLevel M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (LayeredIndex g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      Closed2 (thetaForms M) {τ ∈ siegelProof g | eval (thetaConstantAtLevel M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (thetaConstantAtLevel M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (thetaConstantAtLevel M x) P = 0
    · exact Or.inl ⟨subset_of_closed hV.1 hx, e⟩
    · exact Or.inr ⟨subset_of_closed hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, hQb2 (h hb).2]

def arithmeticSubgroup (V : Set (CoordinateFamily g)) (P : MvPolynomial (LayeredIndex (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ V) ∧ eval (thetaConstantAtLevel M (shiftedVertexProduct τ)) P ≠ 0

theorem arithmeticSubgroup.mul (matrixBlock : BlockDiagonalCompat) {V : Set (CoordinateFamily g)} (hV : Sub M V) {P Q : MvPolynomial (LayeredIndex (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : arithmeticSubgroup V P) (q : arithmeticSubgroup V Q) : arithmeticSubgroup V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → CoordinateFamily g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (thetaConstantAtLevel M (shiftedVertexProduct a)) P ≠ 0 ∧ eval (thetaConstantAtLevel M (shiftedVertexProduct b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1, b2⟩ := q
      exact ⟨a, b, a1, b1, a2, b2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, b1, a2, b2, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := effective_etale_lifting_of_growth matrixBlock hP (fun i => subset_of_closed hV.1 (a1 i)) i
      obtain ⟨Q', hQNe4, hUpdate8⟩ := effective_etale_lifting_of_growth matrixBlock hQ (fun i => subset_of_closed hV.1 (b1 i)) i
      obtain ⟨x, hx, x1, hBothProp⟩ := both hV p1 hQNe4 (a1 i) (b1 i)
        (by rwa [p2 _ (subset_of_closed hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [hUpdate8 _ (subset_of_closed hV.1 (b1 i)), Function.update_eq_self])
      refine ⟨_, _, update_mem a1 i hx, update_mem b1 i hx, p2 x (subset_of_closed hV.1 hx) ▸ x1, hUpdate8 x (subset_of_closed hV.1 hx) ▸ hBothProp, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, b2, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 b2⟩

theorem exists_common_vanishing_product (matrixBlock : BlockDiagonalCompat) {V : Set (CoordinateFamily g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (CoordinateFamily (j * g))))
    (h : ∀ W ∈ t, ∃ P, CoordDual Set.univ D P ∧ arithmeticSubgroup V P ∧ ∀ T ∈ W, eval (thetaConstantAtLevel M T) P = 0) :
    ∃ (Θ : MvPolynomial (LayeredIndex (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ arithmeticSubgroup V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (thetaConstantAtLevel M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, hLast⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, b1, b2⟩, -⟩, hMem87, hWProp⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul b2,
      a3.mul matrixBlock hV a2 b2 hMem87, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [hWProp T hT, mul_zero]
    · rw [hLast W' m T hT, zero_mul]

theorem vanishingWitness_of_product (matrixBlock : BlockDiagonalCompat) {V : Set (CoordinateFamily g)} (hV : Sub M V) {Θ : MvPolynomial (LayeredIndex (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : arithmeticSubgroup V Θ) (z : ∀ W : Fin j → Set (CoordinateFamily g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      logDetDefect M (W i) < logDetDefect M V) → ∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ W i) → eval (thetaConstantAtLevel M (shiftedVertexProduct τ)) Θ = 0) : VanishingWitness M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → CoordinateFamily g, (∀ i, a i ∈ V) ∧ eval (thetaConstantAtLevel M (shiftedVertexProduct a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ logDetDefect M W < logDetDefect M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, hQNe4, hUpdate8⟩ := effective_etale_lifting_of_growth matrixBlock hΘ (fun i => subset_of_closed hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, hQNe4⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [hUpdate8 _ (subset_of_closed hV.1 (a1 i)), Function.update_eq_self]⟩, fun W hWidthBound hSub14 hMin7 x hx => by_contra fun x0 =>
          hc ⟨_, update_mem a1 i (hSub14 hx), hUpdate8 x (subset_of_closed hV.1 (hSub14 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨hWidthBound, hSub14, hMin7⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W hWidthBound hSub14 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W hWidthBound a hSub14)

theorem exists_optimal_cover (f : IsTrivialOn) (lv : logT g M) {Z P : Set (CoordinateFamily g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → complexDimension2 M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, OptimalWithin2 M Z W ∧ P ⊆ W ∧ logDetDefect M W ≤ logDetDefect M P := by
  have n1 := (f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ (f.bounded8 g M _ lv.1)).1).2.2.2.2
  have hBddAbove : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ logDetDefect M W ≤ logDetDefect M P) ∧ complexDimension2 M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) hBddAbove
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : complexDimension2 M W < complexDimension2 M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup hBddAbove ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem closure_subvariety_properties (f : IsTrivialOn) (lv : logT g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : CoordinateFamily g} (hp : p ∈ siegelProof g) :
    Sub M (F.pointClosureOver (siegelProof g) (thetaConstantAtLevel M) K p) ∧ F.pointClosureOver (siegelProof g) (thetaConstantAtLevel M) K p ⊆ pointSpecialClosure M p ∧
      ∀ W, p ∈ W → W ⊆ F.pointClosureOver (siegelProof g) (thetaConstantAtLevel M) K p → logDetDefect M W = sd p - complexDimension2 M W := by
  have hFinMod := f.bounded8 g M _ lv.1
  have sp := f.hSiegelLift g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hFinMod sp).2.1 K hK p hp
  refine ⟨((f.binaryTag _ _ _ _ _ hFinMod).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.reduction_spec g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem defect_lower_bound2 (f : IsTrivialOn) (lv : logT g M) {W : Set (CoordinateFamily g)} (hW : Sub M W) {p : CoordinateFamily g} (hp : p ∈ W) :
    (sd p : ℤ) - complexDimension2 M W ≤ logDetDefect M W := by
  have hFinMod := f.bounded8 g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.reduction_spec g M _ lv.1).2.2 p (subset_of_closed hW.1 hp)
  obtain ⟨S, s1, s2, hDimEq⟩ := Nat.sInf_mem (s := {n | ∃ S, IsSpecialSet (diagonal_equalizer_stable g M) S ∧ W ⊆ S ∧ dim (thetaForms M) S = n})
    ⟨_, _, (f.hSiegelLift g M _ lv.1 lv.2).top, subset_of_closed hW.1, rfl⟩
  have : complexDimension2 M (pointSpecialClosure M p) ≤ complexDimension2 M S := (f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ hFinMod).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [logDetDefect, sectionMassDefect, ← hDimEq, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem dimension_sum_le_period (f : IsTrivialOn) (alg : LieDomainAlgebraicityAndIrreducibility) (lv : logT g M) {V : Set (CoordinateFamily g)} {𝔩 : Lie g} {τ₀ q : CoordinateFamily g} (n : TorsionMatrixCompatibility 𝔩 τ₀)
    (hV : V ⊆ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ₀)) (hq : q ∈ lieLocus 𝔩 τ₀) :
    logDetDefect M V + complexDimension2 M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (partner q) q) ≤ sd q + hFinMod 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.domain_spec g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, b1, b2, -, hMem87⟩ := (f.hStabilizer g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.hStabilizer g q).2.1 𝔥 b1
  rw [a2, c2] at b2
  have := Nat.sInf_le (s := {n | ∃ S, IsSpecialSet (diagonal_equalizer_stable g M) S ∧ V ⊆ S ∧ dim (thetaForms M) S = n})
    ⟨_, ((f.reduction_spec g M _ lv.1).1 _).2 ⟨𝔥, q, b1, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, b2 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [logDetDefect, sectionMassDefect, sub_add_cancel]
  omega

theorem key_from_inputs_proof (f : IsTrivialOn) (alg : LieDomainAlgebraicityAndIrreducibility) : KeyFromInputs := by
  intro matrixBlock up low gen cut g j M μ δ ω R V lv oppGrading hR hM hω hj hV hUnmatchedCard deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := hasModularRealizations.countable_subfield_closure_finset ∅
    exact ⟨_, hasModularRealizations.countable_algebraic_closure_subfield (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      hasModularRealizations.is_alg_closed_algebraic_closure_subfield _⟩
  have sV := subset_of_closed hV.1
  obtain ⟨Z, hZDef⟩ : ∃ Z, Z = {T ∈ siegelProof (j * g) | ∀ P ∈ {P : MvPolynomial (LayeredIndex (j * g) M) ℂ | CoordDual rationalSet δ P ∧
    ∀ T ∈ shiftedVertexProduct '' {τ : Fin j → CoordinateFamily g | ∀ i, τ i ∈ V}, eval (thetaConstantAtLevel M T) P = 0}, eval (thetaConstantAtLevel M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨hZFinite, hThreeLePow, hCoBound⟩ := hUnmatchedCard Z ⟨_, fun P h => h.1, hZDef⟩
  have hDimBound : ∀ W, Sub M W → W ⊆ Z → complexDimension2 M W ≤ μ + j * complexDimension2 M V := fun W a b => dimension_le_of_height_count f oppGrading a (K := rationalSet) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, hDegLe34⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, hDegLe34⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (hZDef.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), hDegLe34.rename_isHomogeneous⟩, rename_coeff_mem_rational c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, TorsionMatrixCompatibility 𝔩 τ ∧ V ⊆ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ) ∧ hFinMod 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.hStabilizer g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.hStabilizer g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (arithmetic_action_one3 f.hLTwo y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, hFindEq⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv oppGrading K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun lValue τ a b => Nat.find_min' ex ⟨lValue, τ, a, b, rfl⟩)
    fun τ h => (closure_subvariety_properties f oppGrading K2 ((matrixBlock g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← hFindEq] at lo
  obtain ⟨Θ, k, t1, t2, hThetaProp, hThetaBound⟩ := exists_common_vanishing_product matrixBlock hV (E 1 R) (hZFinite.toFinset.filter fun W => shiftedVertexProduct p₀ ∉ W) fun W m => by
    obtain ⟨m1, hNotMem⟩ := Finset.mem_filter.1 m
    have hWMem := hZFinite.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W oppGrading hR hM hω hWMem.1 (hCoBound W hWMem)
    by_contra hc
    refine hNotMem (c2.superset ⟨((matrixBlock g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine vanishingWitness_of_product matrixBlock hV (t1.trans ?_) t2 hThetaProp fun W hW τ hτ => ?_
  · have : (hZFinite.toFinset.filter fun W => shiftedVertexProduct p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ hZFinite ▸ hThreeLePow).trans hω)
    exact le_E_succ_of_Le (k := 1) hR ((Le.mul (Le.pairSub (le_E_of_le 1 this)) (Le.pairSub le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv oppGrading K1 K2 fun i => (hW i).1
  have hMemV := fun i => (hW i).2.1 (h1 i).1
  have bp := ((matrixBlock g j).1 p fun i => sV (hMemV i)).1
  obtain ⟨d1, -, d2⟩ := closure_subvariety_properties f oppGrading K2 bp
  obtain ⟨W', hWidthBound, hSub14, hMin7⟩ := exists_optimal_cover f oppGrading hDimBound d1 fun T hT => hZDef.superset ⟨hT.1, fun P ⟨⟨⟨n, _, hDegLe34⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, hDegLe34, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, hMemV, rfl⟩)⟩
  refine hThetaBound W' (Finset.mem_filter.2 ⟨hZFinite.mem_toFinset.2 hWidthBound, fun m => ?_⟩) _ (hSub14 (h2 τ hτ))
  choose γ _ q hQNe4 hUpdate8 using fun i => hl (hMemV i)
  obtain ⟨γ', hγ⟩ := (matrixBlock g j).2.2 γ
  have e1 : sd (shiftedVertexProduct p) = sd (shiftedVertexProduct q) := by
    rw [funext hUpdate8, ← hγ q fun i => (hQNe4 i).1]
    exact sd_arithmetic_action f.hLTwo f.hRouting2 γ' ((matrixBlock g j).1 q fun i => (hQNe4 i).1).1
  have u := up g j 𝔩 τ₀ q n hQNe4
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (partner (q i)) (q i)) + (complexDimension2 M V + 1)) ≤
      ∑ i, (complexDimension2 M (W i) + hFinMod 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := dimension_sum_le_period f alg lv n hl (hQNe4 i)
    have b := (closure_subvariety_properties f lv K2 (sV (hMemV i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [hUpdate8 i]; exact sd_arithmetic_action f.hLTwo f.hRouting2 _ (hQNe4 i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := defect_lower_bound2 f oppGrading hWidthBound.1 m
  have b := hDimBound W' hWidthBound.1 hWidthBound.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end GrowthBounds.U.KeyVanishingStatement
