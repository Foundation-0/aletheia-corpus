/- Reading edition
Develops root decomposition lemmas, inclusion compatibility of adjoint actions,
conjugation-stable subfields closed under joins, and shows eigenvalues of suitable
rational matrices are algebraic integers with all conjugates of modulus one.
-/

import P.PureShimura.R.RootProjectionValuationLemmas
import P.PureShimura.R.RingHomMapsOfWeightSpaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ShiftedBaseIndex
open Matrix NumberField Instances3
open L (harm ad_mul_vec_antisymm ad_smul)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

theorem encard_le_card_mul_pow_of_smul_rel {ι P V M : Type} [Fintype ι] [Fintype P] [SMul ℂ V] {S : Set M} {X : Set ℂ} {B : ℕ} (exists_root_vector_image_eq_smul : M → P → Prop) (f : M → ι → V)
    (hX : X.encard ≤ B) (a : ∀ A ∈ S, ∃ p, exists_root_vector_image_eq_smul A p) (b : ∀ A ∈ S, ∀ A' ∈ S, ∀ p, exists_root_vector_image_eq_smul A p → exists_root_vector_image_eq_smul A' p → ∀ i, ∃ χ ∈ X, f A i = χ • f A' i)
    (c : ∀ A ∈ S, ∀ A' ∈ S, f A = f A' → A = A') : S.encard ≤ (Fintype.card P * B ^ Fintype.card ι : ℕ) := by
  obtain rfl | ⟨A₀, h₀⟩ := S.eq_empty_or_nonempty
  · simp
  have : Nonempty S := ⟨⟨A₀, h₀⟩⟩
  choose p a using fun A : S => a A A.2
  choose χ m e using fun A : S => b A A.2 _ (p.invFun (p A)).2 (p A) (a A)
    ((congrArg (exists_root_vector_image_eq_smul _) (Function.invFun_eq ⟨A, rfl⟩)).mp (a _))
  have j : Function.Injective fun A : S => (p A, fun i => (⟨χ A i, m A i⟩ : X)) := fun A A' h => Subtype.ext (c A A.2 A' A'.2
    (funext fun i => by
      rw [e, e A', show p A = p A' from congrArg Prod.fst h, show χ A i = χ A' i from congrArg (fun x => (x.2 i).1) h]))
  have hXFinite := Set.finite_of_encard_le_coe hX
  have := hXFinite.to_subtype
  have := Finite.of_injective _ j
  rw [← hXFinite.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at hX
  rw [← S.toFinite.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective _ j).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := ι)]
  gcongr
theorem pow_mul_divisors_card_pow_le {m c K N : ℕ} (h : m ≤ c) (p : 0 < N) :
    m ^ m * (K * (N * N).divisors.card ^ K) ^ m ≤ (2 * N.divisors.card) ^ ((c + 3 * K) * c) := by
  have t : 1 ≤ N.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 p.ne'⟩
  have u : (N * N).divisors.card ≤ (2 * N.divisors.card) ^ 2 := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le.trans (by nlinarith)
  have v : ∀ a, a ≤ (2 * N.divisors.card) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  rw [← mul_pow, pow_mul, show c + 3 * K = c + (K + 2 * K) by ring, pow_add, pow_add, pow_mul _ 2]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul (h.trans (v c)) (Nat.mul_le_mul (v K) (Nat.pow_le_pow_left u K))) m).trans
    (Nat.pow_le_pow_right (by positivity) h)
theorem int {m M : ℕ} {h : Matrix (Fin m) (Fin m) ℚ} {H : Matrix (Fin m) (Fin m) ℤ} (z : H.map Int.cast = (M : ℚ) • h)
    {w : Fin m → ℂ} (w0 : w ≠ 0) {χ : ℂ} (e : h.map (Rat.cast : ℚ → ℂ) *ᵥ w = χ • w) : IsIntegral ℤ (M * χ) := by
  have : Submodule.span ℤ (Set.range w) ≤ (Submodule.span ℤ (Set.range w)).comap (LinearMap.mulLeft ℤ (M * χ)) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨H i, ?_⟩)
    rw [LinearMap.mulLeft_apply, mul_assoc, ← show _ = χ * w i from congrFun e i, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun z i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [zsmul_eq_mul, this, mul_assoc, map_apply]
  exact isIntegral_of_smul_mem_submodule _ (fun b => w0 (funext fun i => Submodule.span_eq_bot.1 b _ (Set.mem_range_self i)))
    (Submodule.fg_span (Set.finite_range w)) _ this
open ComplexOrder in
theorem polynomial_matrix_degree_bounds {m : ℕ} {M κ : Matrix (Fin m) (Fin m) ℂ} (p : M.PosDef) {y w : Fin m → ℂ} {μ : ℂ} {r : ℝ} (e : κ *ᵥ w = μ • M *ᵥ w)
    (u : ‖μ‖ = 1) (o : star (y - w) ⬝ᵥ κ *ᵥ w = 0) (t : star y ⬝ᵥ M *ᵥ y = r) :
    ‖star y ⬝ᵥ κ *ᵥ w‖ ≤ r ∧ (star y ⬝ᵥ κ *ᵥ w = 0 → w = 0) := by
  obtain ⟨v, rfl⟩ : ∃ v, y = v + w := ⟨y - w, by simp⟩
  have u0 : μ ≠ 0 := norm_ne_zero_iff.1 (u.trans_ne one_ne_zero)
  rw [add_sub_cancel_right, e, dotProduct_smul, smul_eq_zero, or_iff_right u0] at o
  have o' : star w ⬝ᵥ M *ᵥ v = 0 := by
    rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, p.1.eq, o, star_zero]
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, o, o', add_zero, zero_add] at t
  rw [e, dotProduct_smul, star_add, add_dotProduct, o, zero_add, norm_smul, u, one_mul, smul_eq_zero, or_iff_right u0]
  refine ⟨Complex.real_le_real.1 ?_, fun z => by_contra fun w0 => (p.dotProduct_mulVec_pos w0).ne' z⟩
  rw [Complex.norm_of_nonneg' (p.posSemidef.dotProduct_mulVec_nonneg w), ← t]
  exact le_add_of_nonneg_left (p.posSemidef.dotProduct_mulVec_nonneg v)
theorem empty2 {m : ℕ} {K : Type} [Field K] {A : Matrix (Fin m) (Fin m) K} (h : IsNilpotent A) {c : K} {w : Fin m → K} (w0 : w ≠ 0)
    (e : A *ᵥ w = c • w) : c = 0 := by
  obtain ⟨k, h⟩ := h
  have : ∀ k, (A ^ k) *ᵥ w = c ^ k • w := fun k => by
    induction k with
    | zero => simp
    | succ k p => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, p, smul_smul, pow_succ']
  exact pow_eq_zero_iff'.1 ((smul_eq_zero.1 ((this k).symm.trans (by rw [h, zero_mulVec]))).resolve_right w0) |>.1
section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {K : Type} [Field K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {a y : Vec2 n K}
  {e ε : SquareMatrix n K} {J B B' : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K}
theorem mem_hom_iff_intertwines (W : Submodule K (Vec2 n K)) (p : y - ∑ k, R.π k *ᵥ y ∈ W) (q : ∀ k, R.π k *ᵥ y ≠ 0 → R.z k ∈ W) : y ∈ W := by
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y)]
  refine add_mem p (sum_mem fun k _ => ?_)
  obtain ⟨c, h⟩ := exists_proj_eq_smul_rootVector R k y
  by_cases z : R.π k *ᵥ y = 0
  · rw [z]; exact W.zero_mem
  · rw [← h]; exact W.smul_mem c (q k z)
theorem proj_mulVec_ad_mulVec_eq_smul (t : a ∈ T) (k : Fin R.m) (y : Vec2 n K) : R.π k *ᵥ ad L K a *ᵥ y = R.α k a • R.π k *ᵥ y := by
  rw [mulVec_mulVec, proj_mul_ad_eq_smul_proj R k t, smul_mulVec]
theorem eq_zero_of_zsmul_eq_zero (k : Fin R.m) : R.α k (R.c k) = 2 := ((R.co k).2.2 k).1.trans (by rw [(R.co k).2.1]; norm_num)
theorem traceOrthogonalCenter (k : Fin R.m) : ad L K (R.z k) *ᵥ ad L K (R.z k) *ᵥ R.z (R.conjIndex2 k) = (-2 : K) • R.z k := by
  rw [ad_mul_vec_antisymm, ((R.norm_charpoly_root_le _ (R.co k).1).2 k).1, neg_smul, ← eq_zero_of_zsmul_eq_zero R k]; rfl
include R in
theorem ad_mulVec_eq_zero_of_mem_toral (t : a ∈ T) (h : ad L K a *ᵥ y ∈ T) : ad L K a *ᵥ y = 0 :=
  mem_hom_iff_intertwines R (LinearMap.ker (ad L K a).mulVecLin) ((R.norm_charpoly_root_le a t).1 _ (R.dec y).1) fun k z => show ad L K a *ᵥ R.z k = 0 by
    rw [((R.norm_charpoly_root_le a t).2 k).1, (smul_eq_zero.1 ((proj_mulVec_ad_mulVec_eq_smul R t k y).symm.trans ((R.consequence_of_common_and_shared k).2.2.2 _ h))).resolve_right z, zero_smul]
theorem card : R.m ≤ n := by
  have : LinearIndependent K R.z := Fintype.linearIndependent_iff.2 fun g h k => by
    have := congrArg (R.π k *ᵥ ·) h
    simp only [mulVec_sum, mulVec_smul, mulVec_zero] at this
    rw [Finset.sum_eq_single k (fun j _ w => by rw [(R.consequence_of_common_and_shared j).2.2.1 k w.symm, smul_zero]) (by simp), (R.consequence_of_common_and_shared k).2.1] at this
    exact (smul_eq_zero.1 this).resolve_right (R.consequence_of_common_and_shared k).1
  simpa using this.fintype_card_le_finrank
def PreservesToralSplit (e : SquareMatrix n K) : Prop := (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ k, e *ᵥ R.z k = R.z k ∨ e *ᵥ R.z k = 0
theorem idempotent_mulVec_mem (h : PreservesToralSplit R e) (W : Submodule K (Vec2 n K)) (p : ∀ s ∈ T, s ∈ W) (q : ∀ k, e *ᵥ R.z k = R.z k → R.z k ∈ W) (y : Vec2 n K) :
    e *ᵥ y ∈ W := mem_hom_iff_intertwines R (W.comap e.mulVecLin) (p _ (h.1 _ (R.dec y).1)) fun k _ => show e *ᵥ R.z k ∈ W by
  obtain w | w := h.2 k <;> rw [w]
  exacts [q k w, W.zero_mem]
theorem mul_idem_eq_of_root_agree (s : Condition L e) (z : PreservesToralSplit R e) (h : ∀ a b, B *ᵥ ad L K a *ᵥ b = ad L₁ K (B *ᵥ a) *ᵥ B *ᵥ b)
    (h' : ∀ a b, B' *ᵥ ad L K a *ᵥ b = ad L₁ K (B' *ᵥ a) *ᵥ B' *ᵥ b) (q : ∀ k, (B * e) *ᵥ R.z k = (B' * e) *ᵥ R.z k) :
    B * e = B' * e := by
  let W := LinearMap.eqLocus B.mulVecLin B'.mulVecLin
  have u : ∀ k, e *ᵥ R.z k = R.z k → B *ᵥ R.z k = B' *ᵥ R.z k := fun k w => by simpa only [← mulVec_mulVec, w] using q k
  have hAdSwap : ∀ a b, ad L K a *ᵥ b ∈ W → ad L K b *ᵥ a ∈ W := fun a b p => by rw [ad_mul_vec_antisymm]; exact neg_mem p
  have s0 : ∀ a ∈ T, ∀ k, e *ᵥ R.z k = R.z k → ad L K a *ᵥ R.z k ∈ W := fun a t k w => by
    rw [((R.norm_charpoly_root_le a t).2 k).1]; exact W.smul_mem _ (u k w)
  have i : ∀ a, (∀ b ∈ T, ad L K a *ᵥ b ∈ W) → (∀ k, e *ᵥ R.z k = R.z k → ad L K a *ᵥ R.z k ∈ W) → ∀ b, ad L K a *ᵥ e *ᵥ b ∈ W :=
    fun a => idempotent_mulVec_mem R z (W.comap (ad L K a).mulVecLin)
  have f : ∀ a b, ad L K (e *ᵥ a) *ᵥ e *ᵥ b ∈ LinearMap.range e.mulVecLin ⊓ W := fun a b => ⟨⟨ad L K (e *ᵥ a) *ᵥ b, by
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, s.2.2.1 _ (by rw [mulVec_mulVec, s.1])]⟩, i _
    (fun b t => hAdSwap _ _ (i b (fun c w => by rw [(R.norm_charpoly_root_le b t).1 c w]; exact W.zero_mem) (s0 b t) a))
    (fun k w => hAdSwap _ _ (i _ (fun b t => hAdSwap _ _ (s0 b t k w)) (fun j w' => (h _ _).trans (by
      rw [u k w, u j w']; exact (h' _ _).symm)) a)) b⟩
  obtain w | w := s.2.2.2.2 (_ ⊓ W) inf_le_left fun a y ⟨⟨b, t⟩, _⟩ => t ▸ f a b
  · obtain ⟨a, t⟩ := s.2.2.2.1
    exact (t (ext_of_mulVec2 fun b => by rw [← mulVec_mulVec, zero_mulVec]; exact w.le (f a b))).elim
  · exact ext_of_mulVec2 fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (w.ge ⟨b, rfl⟩).2
section
variable (p : IsLieEmbedding L L₁ J J' ε)
include p
theorem inv_embed_ad_mulVec_eq_ad_mulVec (y w : Vec2 m K) : J' *ᵥ ad L₁ K y *ᵥ w = ad L K (J' *ᵥ y) *ᵥ J' *ᵥ w := by rw [mulVec_mulVec, p.retract_mul_ad_eq, mulVec_mulVec]
theorem ad_mulVec_embed_eq_embed_ad_pullback (y : Vec2 m K) (a : Vec2 n K) : ad L₁ K y *ᵥ J *ᵥ a = J *ᵥ ad L K (J' *ᵥ y) *ᵥ a := by
  rw [mulVec_mulVec, ← p.embed_mul_ad_eq_ad_mul_embed, mulVec_mulVec]
theorem embed_ad_mulVec_eq_ad_embed_mulVec (a b : Vec2 n K) : J *ᵥ ad L K a *ᵥ b = ad L₁ K (J *ᵥ a) *ᵥ J *ᵥ b := by
  rw [ad_mulVec_embed_eq_embed_ad_pullback p, mulVec_mulVec a, p.a, ad_mulVec_center_eq_mul p.e, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, p.b]
theorem incl_ad_conj_mulVec (a : Vec2 n K) (w : Vec2 m K) : J' *ᵥ ad L₁ K (J *ᵥ a) *ᵥ w = ad L K a *ᵥ J' *ᵥ w := by
  rw [inv_embed_ad_mulVec_eq_ad_mulVec p, mulVec_mulVec a, p.a, ad_mulVec_center_eq_mul p.e, p.e, ← mulVec_mulVec, mulVec_mulVec w ε, p.c]
theorem hBlockEnd (a : Vec2 n K) (w : Vec2 m K) : (J *ᵥ a) ⬝ᵥ killingMatrix2 L₁ K *ᵥ w = a ⬝ᵥ killingMatrix2 L K *ᵥ J' *ᵥ w := by
  rw [mulVec_mulVec, ← p.killingMatrix2, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
end
variable [CharZero K]
theorem mem_toral_or_eq_smul_root (h : ∀ s ∈ T, ∃ c : K, ad L K s *ᵥ y = c • y) : y ∈ T ∨ ∃ j, ∃ c : K, c • R.z j = y := by
  have u : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, ad L K s *ᵥ y = R.α k s • y := fun k z s t => by
    obtain ⟨c, h⟩ := h s t
    have := proj_mulVec_ad_mulVec_eq_smul R t k y
    rw [h, mulVec_smul] at this
    rw [h, show c = R.α k s from smul_left_injective K z this]
  by_cases z : ∀ k, R.π k *ᵥ y = 0
  · exact .inl (mem_hom_iff_intertwines R T (R.dec y).1 fun k h => (h (z k)).elim)
  obtain ⟨j, z⟩ := not_forall.1 z
  have hyNe : y ≠ 0 := fun h => z (by rw [h, mulVec_zero])
  have s : ∑ k, R.π k *ᵥ y = R.π j *ᵥ y := Finset.sum_eq_single j (fun k _ h => by_contra fun w => h (R.inj _ _ fun s t =>
    smul_left_injective K hyNe ((u k w s t).symm.trans (u j z s t)))) (by simp)
  have t : R.c j ∈ T := (R.co j).1
  have := (R.norm_charpoly_root_le _ t).1 _ (R.dec y).1
  rw [s, mulVec_sub, u j z _ t, mulVec_mulVec, ad_mul_proj_eq_smul_proj R j t, smul_mulVec, ← smul_sub, eq_zero_of_zsmul_eq_zero, smul_eq_zero, sub_eq_zero] at this
  exact .inr ⟨j, (exists_proj_eq_smul_rootVector R j y).imp fun c h => h.trans (this.resolve_left two_ne_zero).symm⟩
theorem exists_root_vector_image_eq_smul (p : IsLieEmbedding L L₁ J J' ε) {g g' : SquareMatrix m K} (h : harm L₁ g') (i : g' * g = 1) (c : J * J' * g' = g' * (J * J'))
    (q : ∀ j, ad L K (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * g * J) *ᵥ a = 0) (k : Fin R.m) (w : e *ᵥ R.z k = R.z k) :
    ∃ j, ∃ c : K, g' *ᵥ J *ᵥ R.z k = c • J *ᵥ R.z j := by
  have hJConj : J *ᵥ J' *ᵥ g' *ᵥ J *ᵥ R.z k = g' *ᵥ J *ᵥ R.z k := by
    rw [mulVec_mulVec, mulVec_mulVec, c, ← mulVec_mulVec, mulVec_mulVec _ (J * J'), Matrix.mul_assoc, p.a, p.b]
  obtain t | ⟨j, c, t⟩ := mem_toral_or_eq_smul_root R (y := J' *ᵥ g' *ᵥ J *ᵥ R.z k) fun s t => by
    have : ad L K (R.z k) *ᵥ J' *ᵥ g *ᵥ J *ᵥ s ∈ Submodule.span K {R.z k} :=
      mem_hom_iff_intertwines R ((Submodule.span K {R.z k}).comap (ad L K (R.z k)).mulVecLin) (by
        rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm, ((R.norm_charpoly_root_le _ (R.dec _).1).2 k).1]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) fun j z => by
        have : ad L K (R.z j) * e = 0 := by_contra fun o => z (by simpa only [← mulVec_mulVec] using q j o s t)
        have : ad L K (R.z j) *ᵥ R.z k = 0 := by rw [← w, mulVec_mulVec, this, zero_mulVec]
        rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm, this, neg_zero]; exact zero_mem _
    obtain ⟨c, u⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨-c, by rw [← incl_ad_conj_mulVec p, show J *ᵥ s = g' *ᵥ g *ᵥ J *ᵥ s by rw [mulVec_mulVec, i, one_mulVec], ← h.monoElt, ad_mulVec_embed_eq_embed_ad_pullback p, ad_mul_vec_antisymm, ← u,
      ← neg_smul, mulVec_smul, mulVec_smul, mulVec_smul]⟩
  · have := congrArg (J' *ᵥ g' *ᵥ J *ᵥ ·) (traceOrthogonalCenter R k)
    simp only [embed_ad_mulVec_eq_ad_embed_mulVec p, h.monoElt, inv_embed_ad_mulVec_eq_ad_mulVec p, mulVec_smul] at this
    rw [ad_mulVec_eq_zero_of_mem_toral R t (this ▸ T.smul_mem _ t), eq_comm, smul_eq_zero] at this
    exact ⟨k, 0, by rw [← hJConj, this.resolve_left (by norm_num), mulVec_zero, zero_smul]⟩
  · exact ⟨j, c, by rw [← hJConj, ← t, mulVec_smul]⟩
end

abbrev powAct : ℂ ≃+* ℂ := starRingAut
def HasLocalProductExpansion (F : ComplexSubfield) : Prop := ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ F, σ (star z) = star (σ z)
theorem HasLocalProductExpansion.sup2 {F F' : ComplexSubfield} (a : HasLocalProductExpansion F) (b : HasLocalProductExpansion F') : HasLocalProductExpansion (F ⊔ F') := fun σ =>
  sup_le (c := ((σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)).toIntermediateField
    fun q => by simp) (a σ) (b σ)
theorem inv2 {F : ComplexSubfield} {a b : Type} [Fintype b] {A : Matrix a b ℂ} {w : b → ℂ} (p : entriesInField F A) (q : ∀ i, w i ∈ F) (i : a) :
    (A *ᵥ w) i ∈ F := sum_mem fun j _ => mul_mem (p i j) (q j)
theorem norm_charpoly_root_le {m M : ℕ} {L : LieLattice2 m} {F : ComplexSubfield} (st : HasLocalProductExpansion F) {h : SquareMatrix m ℚ} {H : SquareMatrix m ℤ} (z : Transfer4.queryKey H = (M : ℚ) • h) (a : harm L (hMem8 h))
    {w : Vec2 m ℂ} (w0 : w ≠ 0) (hEntriesMem3 : ∀ i, w i ∈ F) {μ χ : ℂ} (hMuNe6 : μ ≠ 0) (hChiNe2 : χ ≠ 0)
    (b : ad L ℂ w *ᵥ ad L ℂ w *ᵥ (powAct ∘ w) = μ • w) (e : hMem8 h *ᵥ w = χ • w) :
    χ ∈ F ∧ IsIntegral ℤ (M * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1 := by
  obtain ⟨k, hkNe⟩ := Function.ne_iff.1 w0
  have f : χ ∈ F := by
    rw [eq_div_of_mul_eq hkNe (show χ * w k = _ from (congrFun e k).symm)]
    exact div_mem (inv2 (fun i j => SubfieldClass.ratCast_mem F _) hEntriesMem3 k) (hEntriesMem3 k)
  have e' := comp_mulVec_eq_map_mulVec powAct (hMem8 h) w
  rw [e, complexMatrix_map_ringEquiv2, CellAssignment.comp_smul4] at e'
  have := a.monoElt w (ad L ℂ w *ᵥ (powAct ∘ w))
  rw [b, a.monoElt, mulVec_smul, e, ← e'] at this
  simp only [ad_smul, smul_mulVec, mulVec_smul, b, smul_smul] at this
  have h : χ * powAct χ = 1 := mul_left_cancel₀ (mul_ne_zero hMuNe6 hChiNe2) (by linear_combination -smul_left_injective ℂ w0 this)
  refine ⟨f, int z w0 e, fun σ => ?_⟩
  have := congrArg (‖σ ·‖) h
  simp only [map_mul, starRingAut_apply, st σ χ f, norm_mul, norm_star, map_one, norm_one] at this
  nlinarith [norm_nonneg (σ χ)]
variable {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} (s : BoundedReductionData i c q)
theorem preservesToralSplit_of_structure (structProps : structureProperties) : PreservesToralSplit s.R' i.e :=
  have := (structProps _ _ _ _ _ _ s.R' _ _ _ (L.killing_det_ne_zero D.mem) (L.killing_det_ne_zero D'.mem) s.proj2.2.2.1 s.proj2.2.2.2.2.1).2.2
  ⟨this.1, fun k => (this.2 k).1⟩
theorem finiteDimensional_sup_sup : FiniteDimensional ℚ ↥(s.L ⊔ s.L' ⊔ i.F) :=
  have := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.1
  have := s.mem_roots_map_of_eval_eq_zero.2.1.pt.2.2.1
  have := s.fl.1.1
  inferInstance
theorem intStep : HasLocalProductExpansion (s.L ⊔ s.L' ⊔ i.F) := .sup2 (.sup2 (fun σ z m => (s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.2.2 σ z m).2) fun σ z m => (s.mem_roots_map_of_eval_eq_zero.2.1.pt.2.2.2.2 σ z m).2)
  fun σ z m => by rw [(s.fl.1.2 z m σ).2, (s.fl.1.2 _ (s.fl.1.2 z m σ).1 σ).2]
include s in
theorem withTensor {a b : Type} {A : Matrix a b ℂ} (h : entriesInField i.F A) (σ : ℂ ≃+* ℂ) : (A.map σ).map powAct = A.map σ :=
  Matrix.ext fun a b => (s.fl.1.2 _ (s.fl.1.2 _ (h a b) σ).1 σ).2
end PureShimura2.PadicLevelBounds.ShiftedBaseIndex
