/- Reading edition
Develops paired vectors and block diagonal matrices on product domains, proving algebraic
identities, congruence splitting, operator model compatibility, theta product formulas,
and closedness under matching for product theta functions.
-/

import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.Siegel.T.ThetaPeriodicityAndCongruenceTransfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module MvPolynomial PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm relImage)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : Vec2 D.n α} {x' y' : Vec2 D'.n α}
theorem paired_vector_apply_equiv (a) : prob e x x' (e a) = Sum.elim x x' a := by simp only [prob, Function.comp_apply, Equiv.symm_apply_apply]
theorem baseChangePointMap_inl (a) : prob e x x' (e (.inl a)) = x a := paired_vector_apply_equiv _
theorem baseChangePointMap_inr (a) : prob e x x' (e (.inr a)) = x' a := paired_vector_apply_equiv _
variable (e) in
theorem exists_paired_vector (u : Vec2 E.n α) : ∃ x x', u = prob e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [baseChangePointMap_inl, baseChangePointMap_inr]⟩
theorem baseChangePointMap_inj : prob e x x' = prob e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [baseChangePointMap_inl] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [baseChangePointMap_inr] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem comp_baseChangePointMap (f : α → β) : f ∘ prob e x x' = prob e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, baseChangePointMap_inl, baseChangePointMap_inr]
theorem forall_baseChangePointMap_iff (P : α → Prop) : (∀ i, P (prob e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, baseChangePointMap_inl, baseChangePointMap_inr])
end
section
variable {R : Type} [CommRing R] {x y : Vec2 D.n R} {x' y' : Vec2 D'.n R} {A A' : SquareMatrix D.n R} {B B' : SquareMatrix D'.n R}
theorem baseChangePointMap_sub : prob e x x' - prob e y y' = prob e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, baseChangePointMap_inl, baseChangePointMap_inr]
theorem baseChangePointMap_eq_zero_iff : prob e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((forall_baseChangePointMap_iff (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_diagonal_apply_equiv (a b) : shiftedVertexProduct e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [shiftedVertexProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_diagonal_mulVec_pair : shiftedVertexProduct e A B *ᵥ prob e x x' = prob e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, baseChangePointMap_inl, baseChangePointMap_inr, block_diagonal_apply_equiv, Fintype.sum_sum_type] <;> simp
theorem block_diag_mul : shiftedVertexProduct e A B * shiftedVertexProduct e A' B' = shiftedVertexProduct e (A * A') (B * B') := by
  simp only [shiftedVertexProduct, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem block_diag_one : shiftedVertexProduct e (1 : SquareMatrix D.n R) 1 = 1 := by rw [shiftedVertexProduct, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem block_diag_inj : shiftedVertexProduct e A B = shiftedVertexProduct e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem block_diag_map {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (shiftedVertexProduct e A B).map f = shiftedVertexProduct e (A.map f) (B.map f) := by
  rw [shiftedVertexProduct, shiftedVertexProduct, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem block_diag_congr_iff {N : ℕ} {A A' : SquareMatrix D.n ℤ} {B B' : SquareMatrix D'.n ℤ} : sameValueAt N (shiftedVertexProduct e A B) (shiftedVertexProduct e A' B') ↔ sameValueAt N A A' ∧ sameValueAt N B B' := by
  rw [congr_iff_reduce_eq2, congr_iff_reduce_eq2, congr_iff_reduce_eq2, block_diag_map _ (map_zero _), block_diag_map _ (map_zero _), block_diag_inj]
theorem block_diag_congr_one {N : ℕ} {A : SquareMatrix D.n ℤ} {B : SquareMatrix D'.n ℤ} (a : sameValueAt N A 1) (b : sameValueAt N B 1) : sameValueAt N (shiftedVertexProduct e A B) 1 := by
  rw [← block_diag_one (e := e)]; exact block_diag_congr_iff.2 ⟨a, b⟩
theorem congr_ad_mul_vec {N : ℕ} {A B : SquareMatrix D.n ℤ} (h : sameValueAt N A B) (a : Vec2 D.n ℤ) : sameValueAt N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  congr_iff_reduce_eq2.2 (by
    rw [adjoint_map_ringHom, adjoint_map_ringHom]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [congr_iff_reduce_eq2.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem seq_block_diag_comm (u : ℕ → SquareMatrix D.n ℤ) (v : ℕ → SquareMatrix D'.n ℤ) : smooth_hypersurfaces_result (fun N => shiftedVertexProduct e (u N) (v N)) = shiftedVertexProduct e (smooth_hypersurfaces_result u) (smooth_hypersurfaces_result v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [block_diagonal_apply_equiv]
  refine (congrArg hat (funext fun N => block_diagonal_apply_equiv (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : Vec2 D.n ℝ} {x' y' : Vec2 D'.n ℝ}
theorem arithmeticAction_baseChangePointMap {γ : IntGL E.n} {a : IntGL D.n} {b : IntGL D'.n} (h : γ.1 = shiftedVertexProduct e a.1 b.1) :
    act2 γ (prob e x x') = prob e (act2 a x) (act2 b x') := by rw [act2, h, block_diag_map _ Int.cast_zero, block_diagonal_mulVec_pair]; rfl
theorem operator_model_paired_iff (h : IsProductDatum e) {a : Vec2 D.n ℚ} {a' : Vec2 D'.n ℚ} : IsKilledByAd E (prob e x x') (prob e a a') ↔ IsKilledByAd D x a ∧ IsKilledByAd D' x' a' := by
  rw [IsKilledByAd, show countable_algebraicClosure_rat (prob e a a') = prob e (countable_algebraicClosure_rat a) (countable_algebraicClosure_rat a') from comp_baseChangePointMap Rat.cast, h.1, block_diagonal_mulVec_pair, baseChangePointMap_eq_zero_iff]; rfl
theorem theta_product_paired_apply {κ κ' : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (θ' : Vec2 D'.n ℝ → κ' → ℂ) :
    stateAt e θ θ' (prob e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [stateAt, baseChangePointMap_inl, baseChangePointMap_inr]

theorem pm (lp : productCompat) : BoundedEntries := fun D D' E e h T T' => by
  obtain ⟨l1, hLp, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.GaloisCompatibleData σ x y u ∧ T'.GaloisCompatibleData σ x' y' u' ∧ z = prob e x x' ∧ z' = prob e y y' ∧
    ∀ N, 0 < N → sameValueAt N (w N) (shiftedVertexProduct e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, hIterTwoPowAck, hIterAckFive⟩ := T.wf _ _ _ _ m
    obtain ⟨b1, b2, hIndexCard, hCostLe, hSizeLe⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, b1⟩, (h.2.1 _ _).2 ⟨a2, b2⟩, sameValueAt_trans (c 3 three_pos) (block_diag_congr_one a3 hIndexCard), fun N N' p d =>
      sameValueAt_trans (c N (Nat.pos_of_dvd_of_pos d p)) (sameValueAt_trans (block_diag_congr_iff.2 ⟨hIterTwoPowAck N N' p d, hCostLe N N' p d⟩) (sameValueAt_symm (sameValueAt_of_dvd d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := exists_paired_vector e a
    refine ⟨sameValueAt_trans (sameValueAt_mul2 (c N p) congr_refl2) (sameValueAt_trans ?_ (sameValueAt_symm (sameValueAt_mul2 (congr_ad_mul_vec (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [block_diagonal_mulVec_pair, h.1, h.1, block_diag_mul, block_diag_mul]; exact block_diag_congr_iff.2 ⟨(hIterAckFive N p a).1, (hSizeLe N p a').1⟩
    · rw [show matrixCentralizer (prob e a a') = prob e (matrixCentralizer a) (matrixCentralizer a') from comp_baseChangePointMap Int.cast] at k
      have k' := fun z s z' s' => (operator_model_paired_iff h).1 (k (prob e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (shiftedVertexProduct e (u N) (u' N) *ᵥ prob e a a' - prob e a a') i := by
        rw [block_diagonal_mulVec_pair, baseChangePointMap_sub]
        exact (forall_baseChangePointMap_iff _).2 ⟨(hIterAckFive N p a).2 fun z s => (k' z s x' b1).1, (hSizeLe N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (dvd_mulVec_sub (c N p) (prob e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := exists_paired_vector e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := baseChangePointMap_inj.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, b1, rfl, b2⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := hLp a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, b1, g⟩, (arithmeticAction_baseChangePointMap g).symm, fun N p =>
        sameValueAt_trans (c N p) (by rw [g]; exact block_diag_congr_iff.2 ⟨a2 N p, b2 N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, b1, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => congr_refl2⟩,
        (T'.one _ s' _ _).2 ⟨b, b1, rfl, fun _ _ => congr_refl2⟩, rfl, arithmeticAction_baseChangePointMap g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => shiftedVertexProduct e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => congr_refl2⟩, fun N p =>
      sameValueAt_trans (sameValueAt_mul2 congr_refl2 (c N p)) (by rw [block_diag_mul]; exact block_diag_congr_one (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := baseChangePointMap_inj.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← block_diag_mul]; exact sameValueAt_mul2 (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := exists_paired_vector e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => shiftedVertexProduct e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => congr_refl2⟩,
      sameValueAt_trans (block_diag_congr_iff.2 ⟨a', b'⟩) (sameValueAt_symm (c M p))⟩

theorem product_conj_split {T : GaloisCorrespondence2 D} {T' : GaloisCorrespondence2 D'} {P : GaloisCorrespondence2 E} (i : IsProductTriple e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : sameValueAt N (w N) (shiftedVertexProduct e (u N) (v N))) (h : P.IsConjugateAtLevel σ w N (prob e x x') (prob e y y')) : T.IsConjugateAtLevel σ u N x y ∧ T'.IsConjugateAtLevel σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := baseChangePointMap_inj.1 q
  obtain ⟨rfl, rfl⟩ := baseChangePointMap_inj.1 q'
  have := block_diag_congr_iff.1 (sameValueAt_trans (sameValueAt_symm (k N p)) (sameValueAt_trans c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem exists_conj_preimage2 (m0 : FrobeniusNorm) {T : GaloisCorrespondence2 D} {σ u} {M : ℕ} (m : T.GaloisCompatibleData σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.IsConjugateAtLevel σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem exists_twist_by_automorphism {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, NonzeroScalarProportional (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, Siegel2.CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem closed_image_under_matching {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ NonzeroScalarProportional (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : Siegel2.F.Closed2 X (coordForm θ) W) : Siegel2.F.Closed2 X (coordForm θ) (relImage R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ coordForm θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := exists_twist_by_automorphism σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem tensor_proportional {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : NonzeroScalarProportional (fun i => σ (a i)) (A *ᵥ a')) (h' : NonzeroScalarProportional (fun i => σ (b i)) (B *ᵥ b')) :
    NonzeroScalarProportional (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem componentInterval (pd : ProductDatumExists) (pm : BoundedEntries) (product_theta_base_assembly : ProductClosedSetsViaThetaProducts) (m0 : FrobeniusNorm) : hasSizeBound := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (correspondenceOfDatum C) (correspondenceOfDatum C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := product_theta_base_assembly D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine closed_image_under_matching (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (exists_conj_preimage2 m0 m p d)
  obtain ⟨s, s', rfl⟩ := exists_paired_vector e s
  obtain ⟨t, t', rfl⟩ := exists_paired_vector e t
  obtain ⟨⟨u', r1, r2⟩, v', hImageEq, hEvalFour⟩ := product_conj_split i p (c M p) r
  rw [theta_product_paired_apply, theta_product_paired_apply]
  exact tensor_proportional ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ hImageEq).1).2 t' v' hImageEq hEvalFour)

end PureShimura2.LinearGroup.SubmoduleModel
