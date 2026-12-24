/- Reading edition
Collects real inequalities on dyadic scales and powers, a four-point triangle bound for
the pseudodistance, and assembles iterated estimates producing bounded-height points that
satisfy approximate relations.
-/

import P.AdditionalResults.G.GenericPropertySymmetryAndChaining
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N L W c₀ p₀ : ℕ}
theorem auxiliary_bound_le {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (hOneLeU2 : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (hXLeTwo : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem one_add_inv_pow_mul_le {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem pseudodist_four_point_le (hPseudometric : AdelicDistancePseudometric) {E D θ} (μ : AdelicMeasure E p₀ D θ) (c ψ) (a b a' b' : Fin N → Qbar) :
    μ.pairDistance c ψ a b' ≤ μ.pairDistance c ψ a b + μ.pairDistance c ψ a' b + μ.pairDistance c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := hPseudometric E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def GenericPair {Ω : Type} [Field Ω] [Algebra Qbar Ω] (P : PairRel N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  AlgIndependent ξ ∧ AlgIndependent η ∧ On2 (vanishingPolys P k) (Sum.elim ξ η)
def SharedPartner {Ω : Type} [Field Ω] [Algebra Qbar Ω] (P : PairRel N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, GenericPair P k ξ η ∧ GenericPair P k ξ η'
theorem exists_specialization_package (int : GenericIntegralityTransfer) (hq : HeightAxioms2) (hPseudometric : AdelicDistancePseudometric) (hLogRatio2 : ProximityReduction) (hDoubleCover : HeightTransfer5) (N n₀ ρ σ : ℕ) (hOneLeRho14 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : OrbitPairSetup N L W c₀ p₀) (J : Type) [Fintype J] (coordFun3 : J → w.μ.X → Qbar) (ψ : J → _) (P₀ : PairRel N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω], N ≤ W → HeightGrowthHyp w.f L W w.U → HeightGrowthHyp w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    TranscendenceDegreeBound (vanishingPolys P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, IsRationalOver w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.pairDistance (coordFun3 j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → withinBounds w.f' 0 n₀ b →
      projLogHeight (shiftedOrbit w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.pairDistance (coordFun3 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : hMulBound6 N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, GenericPair w.Dg k ξ η → denseSpecializations ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ basePoint23 η : Fin N → Ω, GenericPair w.Dg k ξ basePoint23 →
      reachWithin (SharedPartner w.Dg k) n basePoint23 η → AlgIndependent η ∧ On2 (vanishingPolys P₀ T) (Sum.elim ξ η) ∧ GenericallyHolds ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        projLogHeight b ≤ w.U + w.U ∧ ∀ j, w.μ.pairDistance (coordFun3 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, hLogRatio2⟩ := distance_bound_for_family hLogRatio2 N
  obtain ⟨c5, hDoubleCover⟩ := iterate_height_bound_of_cover hDoubleCover N
  obtain ⟨c₆, path⟩ := denseSpecializations_compose int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', hcPrimeDef⟩ : ∃ a, a = ρ + 4 + (ρ * c5 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, hk1Def⟩ : ∃ a, a = 2 * L * c5 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ coordFun3 ψ P₀ T k Ω _ _ _ hN s s' hσ hT hv cd htLeJ hJMem bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have hOneLeU2 := s.one
  have hWGeTwo : (2 : ℝ) ≤ W := by exact_mod_cast h
  have hFiltration : ∀ {t}, ρ ≤ t → filtrationScore (vanishingPolys P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (pow_le_pow_of_le h l))
  have hx : ∀ (a : Fin N → Qbar) (H : ℝ), w.U ≤ H → (∀ l, logHeightOne (a l) ≤ H) → projLogHeight a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have iterate_height_descends_steps : ∀ {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N}, HeightGrowthHyp f L W w.U → ∀ a, withinBounds f 0 L a → projLogHeight (shiftedOrbit f 0 a L) ≤ W * (W ^ c' * w.U) →
      projLogHeight (shiftedOrbit f 0 a n') ≤ w.U + w.U := fun s a o e => s.iterate_height_descends_steps (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have scaleChain : ∀ {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N}, HeightGrowthHyp f L W w.U → ∀ a, withinBounds f 0 L a → projLogHeight (shiftedOrbit f 0 a L) ≤ W * (W ^ c' * w.U) →
      Condition (iterComp f 0 n') (w.U + w.U) a := fun s a o e => s.scaleChain l' (o.le (by omega)) (iterate_height_descends_steps s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → withinBounds w.f 0 L a ∧ projLogHeight (shiftedOrbit w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, hDeltaDef⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, hGDef⟩ : ∃ x : ℝ, x = W ^ (ρ * c5) := ⟨_, rfl⟩
  have hOneLeG : 1 ≤ G := hGDef ▸ one_le_pow₀ (by linarith)
  have hWPowGeTwo : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast two_le_pow_of_one_le h hOneLeRho14
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have hXLeTwo : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans hWPowGeTwo); linarith
  have δ0 : 0 ≤ δ := by rw [hDeltaDef]; positivity
  have hDeltaBound : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := two_le_pow_of_one_le h hOneLeRho14; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, hDeltaDef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast mul_le_pow_of_le h this le_rfl (by omega)
  have n1 := fun H u => auxiliary_bound_le (H := H) (u := u) hWGeTwo hOneLeG hOneLeU2 (x := x)
  have hOneLeGW : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le hOneLeG (one_le_pow₀ (by linarith))
  have hPowBound : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) hWGeTwo 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ one_add_inv_pow_mul_le (two_le_pow_of_one_le h hOneLeRho14) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [hcPrimeDef, hGDef]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 hOneLeGW hPowBound
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) hOneLeGW
  have hQULe : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) hOneLeGW
  have hQQULe : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) hOneLeGW
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have hxUNonneg : 0 ≤ x * w.U := by positivity
  have hBoundStep := n1 _ _ (u1.trans hQULe) (by linarith) hXLeTwo le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), hPowBound, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have hChain := (H0 0).trans (H1 0 (by omega))
  clear hPowBound
  generalize (W : ℝ) ^ c' * w.U = M at iterate_height_descends_steps scaleChain H1 hChain
  have hWQQLeWM : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hWULe : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hHStep : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans hOneLeG)]
  let wittFamily : ℝ → ℝ → PairRel N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ withinBounds w.f' 0 L b ∧ (∀ l, logHeightOne (shiftedOrbit w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.pairDistance (coordFun3 j) (ψ j) a b ≤ β
  have d := s.composite_degree_bounds l'
  have d' := pow_le_pow_of_mul_le2 h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → AlgIndependent ξ → AlgIndependent η → denseSpecializations ξ η (W ^ k₁) (wittFamily t β) →
      On2 (vanishingPolys P₀ T) (Sum.elim ξ η) ∧ GenericallyHolds ξ η (W ^ k₁) fun a b => withinBounds w.f' 0 L b ∧
        (∀ l, logHeightOne (shiftedOrbit w.f' 0 b L l) ≤ x * t + G * (w.U + projLogHeight (shiftedOrbit w.f 0 a L))) ∧ (projLogHeight (shiftedOrbit w.f 0 a L) ≤ W * M →
          (∀ l, logHeightOne (shiftedOrbit w.f' 0 b L l) ≤ M) → ∀ j, w.μ.pairDistance (coordFun3 j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 hKillingBound i i' g => by
    have hAdjBound : ∀ a b, wittFamily t β a b → projLogHeight (shiftedOrbit w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.iterate_height_le_of_final_le (by linarith) l' (p.2.1.le (by omega))
      (iterate_height_descends_steps s' b p.2.1 (hAdjBound a b p)) (by omega)) fun j => (p.2.2.2 j).trans hKillingBound) (hT.trans (pow_le_pow_of_le h (by omega)))).on
    refine ⟨o, ((hDoubleCover _ _ _ L W L ρ w.U t Ω ξ η s s' (w.iterate_degree_eq (by omega)) le_rfl hOneLeRho14 (by omega) (by linarith) (hFiltration le_rfl)
      (hv.top2 i o) i (hv.eq i i' o ▸ subset_closure2 _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (pow_le_pow_of_le h (by omega)))).conj_add5 (hLogRatio2 _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J coordFun3 ψ (two_le_pow_of_one_le h (by omega))
      ((pow_le_pow_of_mul_le2 h le_rfl (by omega)).trans d.1) (w.iterate_degree_eq l') (w.hDegreeBounds.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.hScaledSum4 h (by omega)) i (fun j => (htLeJ j).imp fun B ⟨⟨A, a1, a2, a3, hAProp, hARest⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (pow_le_pow_of_le h (by omega)), hAProp.trans (pow_le_pow_of_le h (by omega)), hARest⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨scaleChain s a (dl a p.1).1 (by linarith [(dl a p.1).2]), scaleChain s' b p.2.1 (hAdjBound a b p), p.2.2.2⟩)
        (d'.trans (pow_le_pow_of_le h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, hGDef]; exact p.2.2, fun y z =>
          hDeltaDef ▸ q (scaleChain s a p.1 y) (scaleChain s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (add_le_pow_of_lt h le_rfl (mul_le_pow_of_le h cd d' le_rfl) (by omega))⟩
  have hExtend : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → GenericPair w.Dg k ξ η → denseSpecializations ξ η (W ^ k₁) (wittFamily t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (hJMem _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : GenericPair w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (hExtend ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ basePoint23 η : Fin N → Ω, GenericPair w.Dg k ξ basePoint23 → reachWithin (SharedPartner w.Dg k) n basePoint23 η →
      AlgIndependent η ∧ denseSpecializations ξ η (W ^ k₁) (wittFamily (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), GenericPair w.Dg k ξ η → AlgIndependent η ∧ denseSpecializations ξ η (W ^ k₁) (wittFamily (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, hExtend ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ basePoint23 η r (rfl | ⟨η₁, ⟨compositeMap, r', r''⟩, p⟩)
      · exact base _ ξ basePoint23 r
      obtain ⟨i, g⟩ := ih (by omega) compositeMap η₁ η r'' p
      obtain ⟨combined2, s1⟩ := e0 ξ basePoint23 r
      obtain ⟨combinedNext, s2⟩ := e0 compositeMap basePoint23 r'
      obtain ⟨hOneLeCo, hIterates⟩ := exs compositeMap η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [hDeltaBound n (by omega)]) r'.1 i g
      have hJoint := (hDoubleCover _ _ _ L W L ρ w.U w.U Ω basePoint23 compositeMap s' s (w.iterate_degree_eq (by omega)).symm le_rfl hOneLeRho14 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (hFiltration le_rfl q hq)) (hv.top2 r'.1 combinedNext).swap r.2.1
        (hv.eq r'.1 r.2.1 combinedNext ▸ subset_closure2 _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (pow_le_pow_of_le h (by omega)))).swap
      rw [← ex, ← hGDef] at hJoint
      have hPowLeSucc : W ^ k₁ ≤ W ^ (k₁ + 1) := pow_le_pow_of_le h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ basePoint23 compositeMap η _ _ _ _ (two_le_pow_of_one_le h (by omega)) (hFiltration (by omega))
        ((add_assoc _ _ _).trans_le (add_le_pow_of_lt h (add_le_pow_of_lt h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (add_le_pow_of_lt h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) hv r.1 r.2.1 r'.1 i combined2 combinedNext hOneLeCo
        (s1.mono (fun _ _ p => p) hPowLeSucc) ((s2.conj_add5 hJoint).mono (fun _ _ p => p) (add_le_pow_of_lt h le_rfl le_rfl (by omega)))
        (hIterates.mono (fun _ _ p => p) hPowLeSucc) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, hPairProp⟩, hRest⟩ => ?_) le_rfl⟩
      have hDl2 := (dl a D).2
      have hKillLe := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) hXLeTwo (hDl2.trans u4))
      have y2 := hx _ _ (u1.trans hQULe) fun l => (hPairProp.2.2 l).trans (n1 _ _ u1 (by linarith) hXLeTwo (hx _ _ u1 hKillLe))
      have hBoundEach := fun l => (hRest.2.1 l).trans (hHStep n _ y2)
      have hKillLeM := fun l => (hKillLe l).trans (show _ ≤ M by linarith)
      refine ⟨D, hRest.1, hBoundEach, fun j => (pseudodist_four_point_le hPseudometric _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) hKillLeM j
      have := p2.2.2 (by linarith) hKillLeM j
      have := hRest.2.2 (by linarith) (fun l => (hBoundEach l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ basePoint23 η r p
  obtain ⟨i, g⟩ := main n hn ξ basePoint23 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [hDeltaBound n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have hDl2 := (dl a D).2
  have hBoundEach := fun l => (p.2.1 l).trans ((hHStep n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(scaleChain s' b p.1 (hx _ M (by linarith) hBoundEach)).2.1, fun j => (p.2.2 (by linarith) hBoundEach j).trans (hDeltaBound n hn)⟩

end SupplementaryConditions.K
