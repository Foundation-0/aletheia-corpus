/- Reading edition
Proves Killing orthogonality of generalized eigenspaces and root-theoretic facts for
subalgebras containing sl2 triples, combining them to derive reflection-system structure
and centralizer dimension bounds for simple subalgebras.
-/

import P.PureShimura.C.CartanWeightSl2Triples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.R
open LieAlgebra LieModule Module
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y
theorem killing_genEigen_orthogonal {x : 𝔤} {a b : ℂ} (d : a + b ≠ 0) (i j : ℕ) : ∀ z z' : 𝔤, ((toEnd ℂ 𝔤 𝔤 x - a • 1) ^ i) z = 0 →
    ((toEnd ℂ 𝔤 𝔤 x - b • 1) ^ j) z' = 0 → κ⟮z, z'⟯ = 0 := by
  induction i generalizing j with
  | zero => rintro _ _ (rfl : _ = (0 : 𝔤)) _; simp
  | succ i p =>
    induction j with
    | zero => rintro _ _ _ (rfl : _ = (0 : 𝔤)); simp
    | succ j q =>
      intro z z' u v
      have p := p (j + 1) ((toEnd ℂ 𝔤 𝔤 x - a • (1 : End ℂ 𝔤)) z) z' u v
      have q := q z ((toEnd ℂ 𝔤 𝔤 x - b • (1 : End ℂ 𝔤)) z') u v
      simp [killing_lie_left_skew] at p q
      exact (mul_eq_zero.1 (by linear_combination -p - q)).resolve_left d
theorem indicatorSum_eq_card_subtype (p : κ → Prop) [DecidablePred p] : indicatorSum p = Fintype.card {k // p k} := by
  rw [indicatorSum, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : p k <;> simp [indicator2, h]
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
omit [FiniteDimensional ℂ 𝔤] in
theorem top_killing_nondegenerate : KillingNondegenerateOn (⊤ : LieSubalgebra ℂ 𝔤) := fun _ _ a => (IsKilling.ker_killingForm_eq_bot ℂ 𝔤).le (LinearMap.ext fun y => a y trivial)
omit [FiniteDimensional ℂ 𝔤] in
theorem eq_zero_of_mem_cartan_of_central (x : 𝔤) (_ : x ∈ ⊤ ⊓ H) (a : ∀ z ∈ (⊤ : LieSubalgebra ℂ 𝔤), ⁅x, z⁆ = 0) : x = 0 := top_killing_nondegenerate x trivial fun y _ => by
  rw [killingForm_apply_apply, show ad ℂ 𝔤 x = 0 from LinearMap.ext fun z => a z trivial]; simp
def natMulGenEigenspaceSubalgebra (x : 𝔤) (c : ℂ) : LieSubalgebra ℂ 𝔤 := ⟨⨆ i : ℕ, (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace (i * c), fun {p q} a b => by
  induction a using Submodule.iSup_induction' with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [add_lie]; exact Submodule.add_mem _ u v
  | mem i p a => exact (iSup_le fun j q b => Submodule.mem_comap.2 <| Submodule.mem_iSup_of_mem (i + j) (by
      rw [Nat.cast_add, add_mul]; exact lie_mem_maxGenEigenspace_toEnd a b) :
      _ ≤ Submodule.comap (ad ℂ 𝔤 p) (⨆ i : ℕ, (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace (i * c))) b⟩
theorem killingForm_eq_zero_of_commute {x y : 𝔤} {c : ℂ} (K : ⊤ ≤ natMulGenEigenspaceSubalgebra x c) (h : ⁅x, y⁆ = 0) : κ⟮x, y⟯ = 0 := by
  refine (LinearMap.isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right (x := toEnd ℂ 𝔤 𝔤 x) (y := toEnd ℂ 𝔤 𝔤 y)
    (LinearMap.ext fun z => (leibniz_lie x y z).trans (by rw [h, zero_lie, zero_add]; rfl))
    (End.isNilpotent_iff_of_finite.2 fun z => ?_))).eq_zero
  refine Exists.imp (fun _ a => by simpa using a) ((End.mem_maxGenEigenspace _ _ _).1 ((iSup_le fun i z a => ?_ :
    _ ≤ (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace 0) (K (trivial : z ∈ ⊤))))
  by_cases q : i * c = 0
  · exact q ▸ a
  obtain ⟨l, a⟩ := (End.mem_maxGenEigenspace _ _ _).1 a
  refine top_killing_nondegenerate z trivial (fun y b => (iSup_le fun j y b => ?_ : _ ≤ LinearMap.ker (killingForm ℂ 𝔤 z)) (K b)) ▸ zero_mem _
  obtain ⟨l', b⟩ := (End.mem_maxGenEigenspace _ _ _).1 b
  refine killing_genEigen_orthogonal (fun o => q ?_) _ _ _ _ a b
  rw [← add_mul, ← Nat.cast_add, mul_eq_zero, Nat.cast_eq_zero] at o
  exact o.elim (fun o => by simp [show i = 0 by omega]) fun o => by simp [o]
theorem centralizer_killing_nondegenerate (nd : KillingNondegenerateOn 𝔥) (s : IsAdIrreducible 𝔥) {μ : 𝔤} (m : μ ∈ 𝔥) (n : μ ≠ 0) (c : ∀ v : 𝔤, ⁅μ, ⁅μ, ⁅μ, v⁆⁆⁆ = ⁅μ, v⁆) :
    KillingNondegenerateOn (matrixCentralizer (𝔥 : Set 𝔤)) := fun x a b => top_killing_nondegenerate x trivial fun y _ => by
  obtain ⟨z, hOneLeZ2, hzProp⟩ := exists_invariant_add_mem_commutatorSpan (M := 𝔤) nd.translateWitt (fun I => (s (I.toSubmodule.map 𝔥.toSubmodule.subtype) (Submodule.map_subtype_le _ _)
    (by rintro x a _ ⟨z, b, rfl⟩; exact ⟨_, I.lie_mem (x := ⟨x, a⟩) b, rfl⟩)).imp
    (fun z => eq_bot_iff.2 fun x a => Subtype.ext (z.le ⟨x, a, rfl⟩))
    fun z => eq_top_iff.2 fun x _ => let ⟨_, a, b⟩ := z x.2; Subtype.ext b ▸ a) (μ := ⟨_, m⟩) (fun z => n (congrArg Subtype.val z)) c y
  rw [← sub_add_cancel y z, map_add, b z fun s a => hOneLeZ2 ⟨s, a⟩, add_zero]
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (killingForm ℂ 𝔤 x)) hzProp
  rintro _ ⟨u, w, rfl⟩
  exact (killing_assoc x u w).symm.trans (by rw [← lie_skew, a _ u.2]; simp)
namespace firstRadius
variable (R : firstRadius H ι κ) {x z e f : 𝔤} {u v y μ : ι → ℤ} {k : κ} {g d : ℤ}
omit [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
theorem eq_of_weight_eq (h : ∀ x ∈ ⊤ ⊓ H, R.w u x = R.w v x) : u = v := funext fun i => by
  simpa [weight_intEmbed_eq_dot] using h (R.cartanEmbedding (Pi.single i 1)) ⟨trivial, R.intEmbed_mem_cartan _⟩
omit [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
include R in
theorem mem_cartan_of_centralizes (z : 𝔤) (_ : z ∈ (⊤ : LieSubalgebra ℂ 𝔤)) (a : ∀ x ∈ ⊤ ⊓ H, ⁅x, z⁆ = 0) : z ∈ H := R.B.sum_repr z ▸ sum_mem fun k _ => by
  by_cases q : R.B.repr z k = 0
  · simp [q]
  exact H.smul_mem _ (R.zero k (R.eq_of_weight_eq (IsRootVector.eq_zero_of_support_kernel (v := 0) (fun x m => by simpa using a x m) q)))
variable {R}
theorem exists_sl2_of_root (d : z ≠ 0) (a : R.IsRootVector ⊤ u z) (n : u ≠ 0) : ∃ y f, R.IsRootSl2Triple ⊤ u y z f ∧ IsReflectionPair R.ω ⊤ u y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  obtain ⟨y, f, t⟩ := degree_blockSum_ge top_killing_nondegenerate R.mem_cartan_of_centralizes trivial d a (x := R.cartanEmbedding (Pi.single i 1)) (by simpa [weight_intEmbed_eq_dot] using n) ⟨trivial, R.intEmbed_mem_cartan _⟩
  exact ⟨y, f, t, trivial, t.eq_zero_of_zsmul_eq_zero, fun x _ => t.pairsIntegrally.2.2 x trivial⟩
variable (nd : KillingNondegenerateOn 𝔥) (adj : ∀ x ∈ 𝔥 ⊓ H, (∀ v y, R.HasSl2Triple 𝔥 v y → ∃ n : ℤ, R.w v x = n) → ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n)
include nd adj in
theorem eq_top_of_cartan_le (l : H ≤ 𝔥) : 𝔥 = ⊤ := by
  let M : AddSubgroup (ι → ℤ) :=
    { carrier := {u | ∃ s : Multiset (ι → ℤ), (∀ v ∈ s, ∃ y, R.HasSl2Triple 𝔥 v y) ∧ s.sum = u}
      add_mem' := by
        rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
        exact ⟨s + t, fun v m => (Multiset.mem_add.1 m).elim (a v) (b v), Multiset.sum_add _ _⟩
      zero_mem' := ⟨0, by simp, rfl⟩
      neg_mem' := by
        rintro _ ⟨s, a, rfl⟩
        exact ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun v m => let ⟨_, _, _, t⟩ := a v m; ⟨_, _, _, t.symm⟩,
          Multiset.sum_map_neg' _⟩ }
  have mem : ∀ k, R.ω k ∈ M := fun k => by_contra fun n => by
    obtain ⟨χ, c⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := (ι → ℤ) ⧸ M)
      (mt (QuotientAddGroup.eq_zero_iff (R.ω k)).1 n)
    let ψ : (ι → ℤ) →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' M)
    choose q e using fun i => (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))) (ψ (Pi.single i 1))
    have p : ∀ v, ψ v = 0 ↔ ∃ n : ℤ, R.w v (R.el fun i => q i) = n := fun v => by
      rw [show ψ v = QuotientAddGroup.mk' _ (∑ i, v i • q i) by
        simp only [map_sum, map_zsmul, e]
        simp only [← map_zsmul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], R.hPairing10]
      refine (AddCircle.coe_eq_zero_iff _).trans (exists_congr fun n => ?_)
      simp only [zsmul_eq_mul, mul_one]
      exact_mod_cast eq_comm
    have m := (R.pieceRange _).2 ⟨fun i => (q i : ℂ), rfl⟩
    exact c ((p _).2 (adj _ ⟨l m, m⟩ (fun v y a => (p v).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff v).2
      ⟨{v}, by simpa using ⟨y, a⟩, by simp⟩)).trans (map_zero χ))) k))
  have j : IsInvariantUnder 𝔥 ((killingForm ℂ 𝔤).orthogonal 𝔥.toSubmodule) := fun x a z b y k => (killing_assoc y x z).symm.trans (b _ (𝔥.lie_mem k a))
  refine eq_top_iff.2 fun x _ => le_of_killing_nondegenerate (N := ⊤) le_top (fun x _ o => R.exists_scaled_trace_projection (p := ⊥) j.t (fun k z a _ w => ?_)
    fun y k => (killing_comm _ _).trans (o y k)) trivial
  obtain ⟨s, p, q⟩ := mem k
  rw [← q] at w
  clear q
  induction n : s.card using Nat.strong_induction_on generalizing s z with | _ n i =>
  by_contra c
  have w' : R.IsRootVector ⊤ s.sum z := fun x m => w x ⟨l m.2, m.2⟩
  rcases eq_or_ne s.sum 0 with o | o
  · exact c (nd z (l (R.mem_cartan_of_centralizes z trivial fun x m => by simpa [o] using w' x m)) fun y k => (killing_comm _ _).trans (a y k))
  obtain ⟨y', -, -, t'⟩ := exists_sl2_of_root c w' o
  obtain ⟨v, m, q⟩ : ∃ v ∈ s, 0 < v ⬝ᵥ y' := by
    by_contra! q
    have := Multiset.sum_induction (fun v => v ⬝ᵥ y' ≤ 0) s (fun a b u v => add_dotProduct a b y' ▸ add_nonpos u v) (by simp) q
    simp [t'.2.1] at this
  obtain ⟨y, e, f, t⟩ := p v m
  refine c (low t.t (k := s.sum ⬝ᵥ y) (by rw [w _ t.mem_hom_iff_intertwines, weight_intEmbed_eq_dot]) (by_contra fun o => o (i _ (n ▸ Multiset.card_erase_lt_of_mem m) _
    (j f t.hfMem10 z a) o _ ?_ (fun v k => p v (Multiset.mem_of_mem_erase k)) rfl)) ?_)
  · convert w.lie_add2 t.wf using 1
    rw [← Multiset.sum_erase m, neg_add_cancel_left]
  have := t.pairsIntegrally.2.2 y' (l (R.intEmbed_mem_cartan _))
  rw [form_symm, t'.2.2 y trivial] at this
  exact (mul_pos_iff_of_pos_left (t'.scaled_adjoint_product_nonneg R.trace_bound_theorem)).1 (this ▸ mul_pos (t.pairsIntegrally.scaled_adjoint_product_nonneg R.trace_bound_theorem) q)
variable (sc : ∀ z ∈ 𝔥, (∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H) (sg : IsAdIrreducible (⊤ : LieSubalgebra ℂ 𝔤)) (E : ExponentVector R.ω g d)
include nd sc sg E
include adj in
theorem cartan_le_of_root_norm_eq (m : x ∈ 𝔥 ⊓ H) (n : x ≠ 0) (h : ∀ v y, R.HasSl2Triple 𝔥 v y → Q R.ω y y = 2 * g) : H ≤ 𝔥 := fun z a => by
  refine (inf_toSubmodule_le_of_cartanEmbedding_mem (R := R) top_killing_nondegenerate R.mem_cartan_of_centralizes sg eq_zero_of_mem_cartan_of_central (U := (𝔥 ⊓ H).toSubmodule) (fun _ a => ⟨trivial, a.2⟩) m n ?_ ⟨trivial, a⟩).1
  rintro v y ⟨e, f, t⟩ c
  obtain ⟨k, q⟩ := t.heWeight.ex t.t.e_ne_zero
  obtain rfl := R.eq_of_weight_eq q
  obtain ⟨y', p, q⟩ := E.coordStepRel_spec k fun z => by simp [z] at c
  obtain rfl : y = y' := IsReflectionPair.modular_uniform_below_budget (T := ⊤) R.trace_bound_theorem ⟨trivial, t.eq_zero_of_zsmul_eq_zero, fun x _ => t.pairsIntegrally.2.2 x trivial⟩ p
  obtain ⟨s, s1, s2⟩ := shifted_power_root_bound (N := (𝔥 ⊓ H).toSubmodule) (R.eq_zero_of_killing_orth_cartan nd sc) (killingForm ℂ 𝔤 (R.cartanEmbedding y))
  obtain ⟨u, rfl⟩ := R.int s1.2 (adj s s1 fun v' y' ⟨e', f', t'⟩ => ⟨R.ω k ⬝ᵥ y', mul_right_cancel₀ t'.hK6 (by
    have := t'.k2
    rw [h _ _ ⟨_, _, t'⟩, ← q, ← t.k2] at this
    rw [← t'.k1_2 s1, killing_comm, s2 _ t'.mem_hom_iff_intertwines, t.k1_2 ⟨trivial, R.intEmbed_mem_cartan _⟩, weight_intEmbed_eq_dot, mul_left_cancel₀ two_ne_zero this])⟩)
  have a : Q R.ω u u = Q R.ω y u := by exact_mod_cast (R.killingForm_cartanEmbedding u u).symm.trans ((s2 _ s1).trans (R.killingForm_cartanEmbedding y u))
  have b := p.2.2 u trivial
  have o := (quadratic_nonneg2 _).trans_eq (quadratic_sub_expand (ω := R.ω) u y 1 1)
  rw [q] at b o
  rcases le_or_gt 2 (R.ω k ⬝ᵥ u) with l | l
  · exact p.eq R.trace_bound_theorem trivial (by omega) l ▸ s1
  obtain rfl | z := E.joint_consequence_of_inputs (x := u) (by rcases E.num with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
  · exact (c (by simpa [t.hK6] using (s2 x m).trans (t.k1_2 ⟨trivial, m.2⟩))).elim
  rcases E.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
omit nd sc sg [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
theorem reflective_root_extends_top (m : y ∈ R.T 𝔥) (a : R.ω k ⬝ᵥ y = 2) (b : Q R.ω y y = 2 * g) :
    IsReflectionPair R.ω ⊤ (R.ω k) y ∧ ∀ z, R.IsRootVector 𝔥 (R.ω k) z → R.IsRootVector ⊤ (R.ω k) z := by
  have D : ∀ k, R.ω k ⬝ᵥ y = 2 → IsReflectionPair R.ω ⊤ (R.ω k) y := fun k a =>
    let ⟨_, c1, c2⟩ := E.coordStepRel_spec k fun z => by simp [z] at a
    c1.eq R.trace_bound_theorem trivial (b.trans c2.symm).le a.ge ▸ c1
  refine ⟨D k a, fun z w x n => R.B.ext_elem fun j => ?_⟩
  rw [R.co n.2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun o => congrArg (R.w · x) (funext fun i => ?_))
  have := w.eq_zero_of_support_kernel o _ ⟨m, R.intEmbed_mem_cartan y⟩
  rw [weight_intEmbed_eq_dot, weight_intEmbed_eq_dot, a] at this
  simpa [((D k a).scaled_adjoint_product_nonneg R.trace_bound_theorem).ne'] using ((D j (by exact_mod_cast this)).2.2 (Pi.single i 1) trivial).symm.trans
    ((D k a).2.2 _ trivial)
omit nd sc sg in
theorem bracket_eq_zero_of_killing_orth (m : y ∈ R.T 𝔥) (a : R.ω k ⬝ᵥ y = 2) (b : Q R.ω y y = 2 * g) (p : R.IsRootVector 𝔥 0 x) (q : κ⟮x, R.cartanEmbedding y⟯ = 0)
    (w : R.IsRootVector 𝔥 (R.ω k) z) : ⁅x, z⁆ = 0 := by
  obtain ⟨D, T⟩ := reflective_root_extends_top E m a b
  by_contra c
  obtain ⟨y', f, t, r⟩ := exists_sl2_of_root (fun o => c (by rw [o, lie_zero])) (T z w) fun z => by simp [z] at a
  obtain rfl := r.modular_uniform_below_budget R.trace_bound_theorem D
  obtain ⟨s, o⟩ := t.joinedRays top_killing_nondegenerate R.mem_cartan_of_centralizes trivial (T _ (zero_add (R.ω k) ▸ w.lie_add2 p))
  rw [← t.t.lie_e_f, ← killing_assoc, o] at q
  exact c (by rw [o, show s = 0 by simpa [t.hK6] using q, zero_smul])
omit sg in
open Classical in
theorem pre (s : IsAdIrreducible 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {J : Finset (ι → ℤ)}
    (o : SegmentOutputs R.ω (R.T 𝔥) (R.HasSl2Triple 𝔥) g μ J) : ∃ (v : (ι → ℤ) → ι → ℤ) (e f : (ι → ℤ) → 𝔤), (∀ y ∈ J, CoordinateFamily J y (v y)) ∧
    (∀ y ∈ J, R.IsRootSl2Triple 𝔥 (v y) y (e y) (f y)) ∧ (∀ y ∈ J, ∀ u, CoordinateFamily J y u ↔ ∀ x ∈ 𝔥 ⊓ H, R.w (v y) x = R.w u x) ∧
    (∀ k z, R.IsRootVector 𝔥 (R.ω k) z → R.w (R.ω k) (R.cartanEmbedding μ) ≠ 0 → (∃ y ∈ J, R.IsRootVector 𝔥 (v y) z ∨ R.IsRootVector 𝔥 (-v y) z) ∨
      ∀ x, R.IsRootVector 𝔥 0 x → (∀ y ∈ J, ⁅x, e y⁆ = 0) → ⁅x, z⁆ = 0) ∧
    ∀ a x, Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a = x →
      (∀ p : Σ y : J, {k // CoordinateFamily J y (R.ω k)}, R.B.coord p.2.1 ⁅e p.1, x⁆ = 0) → x ∈ matrixCentralizer (𝔥 : Set 𝔤) := by
  have m : R.cartanEmbedding μ ∈ 𝔥 ⊓ H := ⟨o.mem.1, R.intEmbed_mem_cartan _⟩
  have n : R.cartanEmbedding μ ≠ 0 := fun z => o.mem.2.2 (posDef2 R.trace_bound_theorem (by simpa [z] using (R.killingForm_cartanEmbedding μ μ).symm : _ = _).le)
  choose! v v1 v2 using o.psi
  choose! e f t using v1
  have wp : ∀ y ∈ J, ∀ u, CoordinateFamily J y u ↔ ∀ x ∈ 𝔥 ⊓ H, R.w (v y) x = R.w u x := fun y a u => ⟨fun p x b => sub_eq_zero.1 (by
    simpa using (Submodule.span_le.2 (by
      rintro _ ⟨x, b, rfl⟩
      exact (R.weight_intEmbed_eq_dot _ _).trans (Int.cast_eq_zero.2 (o.height_bound_of_growth_and_placement _ (fun y' k => by rw [sub_dotProduct, p y' k, v2 y a y' k, sub_self]) x b)))
      : _ ≤ LinearMap.ker (R.w (v y - u))) (hbStep nd sc s c subset_rfl o.mem.1 o.mem.2.2
      (fun v y ⟨_, _, t⟩ x a => sub_mem a (zsmul_mem t.pairsIntegrally.1 _)) b)), fun p y' k => by
    have := p _ (t y' k).mem_hom_iff_intertwines
    rw [weight_intEmbed_eq_dot, weight_intEmbed_eq_dot, v2 y a y' k] at this
    exact_mod_cast this.symm⟩
  have ty : ∀ k z, R.IsRootVector 𝔥 (R.ω k) z → R.w (R.ω k) (R.cartanEmbedding μ) ≠ 0 → (∃ y ∈ J, R.IsRootVector 𝔥 (v y) z ∨ R.IsRootVector 𝔥 (-v y) z) ∨
      ∀ x, R.IsRootVector 𝔥 0 x → (∀ y ∈ J, ⁅x, e y⁆ = 0) → ⁅x, z⁆ = 0 := fun k z w a => by
    have sp : ∀ x c, (∀ y ∈ J, ⁅x, e y⁆ = 0) → (2 : ℤ) • c ∈ Submodule.span ℤ (J : Set (ι → ℤ)) → κ⟮x, R.cartanEmbedding c⟯ = 0 := fun x c p q => by
      simpa [-zsmul_eq_mul] using (Submodule.span_le.2 fun y k => (by rw [← (t y k).t.lie_e_f, ← killing_assoc, p y k]; simp : κ⟮x, R.cartanEmbedding y⟯ = 0) :
        _ ≤ LinearMap.ker ((killingForm ℂ 𝔤 x).restrictScalars ℤ ∘ₗ R.cartanEmbedding.toIntLinearMap)) q
    rw [weight_intEmbed_eq_dot, Int.cast_ne_zero] at a
    obtain q | q : R.ω k ⬝ᵥ μ = 1 ∨ -R.ω k ⬝ᵥ μ = 1 := by have := o.mem.2.1 k; rw [neg_dotProduct]; omega
    · exact (o.bounded_equiv_of_indep_specialization k q).imp (fun ⟨y, a, b⟩ => ⟨y, a, .inl (w.of_dist_le2 ((wp y a _).1 b))⟩)
        fun ⟨c, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ x a b => bracket_eq_zero_of_killing_orth E c1 c2 finiteness_branch_of_auxiliary_results a (sp x c b slotLabels) w
    obtain ⟨k', r⟩ := E.neg k
    exact (o.bounded_equiv_of_indep_specialization k' (r ▸ q)).imp (fun ⟨y, a, b⟩ => ⟨y, a, .inr (w.of_dist_le2 fun x m => by simp [(wp y a _).1 b x m, r])⟩)
      fun ⟨c, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ x a b => bracket_eq_zero_of_killing_orth E (neg_mem c1) (by simpa [r] using c2) (by simpa using finiteness_branch_of_auxiliary_results) a (by simp [sp x c b slotLabels]) w
  obtain ⟨y₀, j, -⟩ := o.num
  refine ⟨v, e, f, v2, t, wp, ty, fun a x q a1 => ?_⟩
  have x0 : R.IsRootVector 𝔥 0 (Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a) := fun x b => by
    rw [Fintype.linearCombination_apply, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (wp _ j (v y₀ + R.ω k)).1 (fun y q => by rw [add_dotProduct, k.2 y q, v2 _ j y q, add_zero]) x b
    simp [R.wt _ _ b.2, show R.w (R.ω k) x = 0 by simpa using this]
  rw [q] at x0
  have x1 : ∀ y ∈ J, ⁅x, e y⁆ = 0 := fun y q => by
    rw [← lie_skew, neg_eq_zero]
    exact R.B.forall_coord_eq_zero_iff.1 fun k => by_contra fun b => b (a1 ⟨⟨y, q⟩, k, (wp y q _).2 fun x m => by
      simpa using ((x0.lie_add2 (t y q).heWeight).eq_zero_of_support_kernel b x m).symm⟩)
  exact fun z b => by
    rw [← lie_skew, gen (R := R) (K := matrixCentralizer {x}) s c m n (fun k z hOneLeZ2 _ hRatio hTail => ?_) b x rfl, neg_zero]
    rintro _ rfl
    rcases ty k z hRatio hTail with ⟨y, q, w | w⟩ | w
    · obtain ⟨r, rfl⟩ := (t y q).joinedRays nd sc hOneLeZ2 w
      rw [lie_smul, x1 y q, smul_zero]
    · obtain ⟨r, rfl⟩ := (t y q).symm.joinedRays nd sc hOneLeZ2 w
      rw [lie_smul, low (v := ⁅_, f y⁆) (t y q).symm.t (k := 2) (by rw [(t y q).wf.lie_add2 x0 _ (t y q).symm.mem_hom_iff_intertwines, zero_add, weight_intEmbed_eq_dot, (t y q).symm.eq_zero_of_zsmul_eq_zero])
        (by rw [leibniz_lie, ← lie_skew (e y), x1 y q, (t y q).t.lie_e_f, ← lie_skew _ (R.cartanEmbedding y), x0 _ (t y q).mem_hom_iff_intertwines]; simp) two_pos,
        smul_zero]
    exact w _ x0 x1
theorem eq_zero_of_zsmul_eq_zero (s : IsAdIrreducible 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {J : Finset (ι → ℤ)}
    (o : SegmentOutputs R.ω (R.T 𝔥) (R.HasSl2Triple 𝔥) g μ J) : HasSemisimpleEigenWitness H 𝔥 := by
  classical
  have m : R.cartanEmbedding μ ∈ 𝔥 ⊓ H := ⟨o.mem.1, R.intEmbed_mem_cartan _⟩
  have n : R.cartanEmbedding μ ≠ 0 := fun z => o.mem.2.2 (posDef2 R.trace_bound_theorem (by simpa [z] using (R.killingForm_cartanEmbedding μ μ).symm : _ = _).le)
  let C := matrixCentralizer (𝔥 : Set 𝔤)
  have hCProp : KillingNondegenerateOn C := centralizer_killing_nondegenerate nd s m.1 n fun v => R.B.ext_elem fun k => by
    obtain ⟨p, q⟩ := o.mem.2.1 k
    simp only [R.co m.2, weight_intEmbed_eq_dot]
    interval_cases R.ω k ⬝ᵥ μ <;> simp
  by_contra G
  have : IsLieAbelian C := ⟨fun x y => Subtype.ext (by_contra fun q => G
    (R.witness_of_centralizing_element m n hCProp x.2 y.2 q (fun x a z b => (b x a).symm ▸ zero_mem _) fun z a => a _ m.1))⟩
  obtain ⟨v, e, f, v2, t, wp, ty, ke⟩ := pre nd sc E s c o
  obtain ⟨y₀, j, num⟩ := o.num
  let X := Finset.univ.filter fun χ : Weight ℂ C 𝔤 => ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.IsRootVector 𝔥 (v y₀) z
  have z0 : ∀ z, (∀ x : C, ⁅x.1, z⁆ = 0) → z ∈ rootSpace C 0 := fun z a => (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by simpa using a x⟩
  have hOneLeZ2 : ∀ z ∈ 𝔥, ∀ x : C, ⁅x.1, z⁆ = 0 := fun z a x => by rw [← lie_skew, x.2 z a, neg_zero]
  have hCardLe : X.card ≤ Fintype.card {k // CoordinateFamily J y₀ (R.ω k)} := by
    choose z a b w using fun χ : X => (Finset.mem_filter.1 χ.2).2
    refine (Fintype.card_coe X).ge.trans ((linearIndependent_le_span_aux' z (((LieSubmodule.iSupIndep_toSubmodule.2
      (iSupIndep_genWeightSpace' ℂ C 𝔤)).comp Subtype.val_injective).linearIndependent _ a b) (Set.range fun k => R.B k.1)
      (Set.range_subset_iff.2 fun χ => ?_)).trans (Fintype.card_range_le _))
    exact Set.image_eq_range R.B {k | CoordinateFamily J y₀ (R.ω k)} ▸ R.B.mem_span_image.2 fun k q => (wp _ j _).2 fun x m => ((w χ).eq_zero_of_support_kernel (Finsupp.mem_support_iff.1 q) x m).symm
  let χ₀ : Weight ℂ C 𝔤 := ⟨0, fun z => n (z.le (z0 _ (hOneLeZ2 _ m.1)))⟩
  obtain ⟨χ₁, c1⟩ : ∃ χ₁, ((X.erase χ₀).erase χ₁).card ≤ X.card - 2 := by
    rcases (X.erase χ₀).eq_empty_or_nonempty with q | ⟨χ, q⟩
    · exact ⟨χ₀, by simp [q]⟩
    exact ⟨χ, by rw [Finset.card_erase_of_mem q, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, _,
      z0 _ (hOneLeZ2 _ (t _ j).heMem4), (t _ j).t.e_ne_zero, (t _ j).heWeight⟩)]; rfl⟩
  choose φ phiPrime using fun χ : Weight ℂ C 𝔤 => LinearMap.exists_extend (p := C.toSubmodule) (χ.toLinear ℂ C 𝔤)
  obtain ⟨a, a1, a2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi (Sum.elim
    (fun p : Σ y : J, {k // CoordinateFamily J y (R.ω k)} => R.B.coord p.2.1 ∘ₗ ad ℂ 𝔤 (e p.1)) fun χ : (X.erase χ₀).erase χ₁ => φ χ - φ χ₁) ∘ₗ
    Fintype.linearCombination ℂ fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) (by
      simp only [indicatorSum_eq_card_subtype, ← Nat.cast_sum] at num
      simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
      rw [Finset.sum_coe_sort J fun y => Fintype.card {k // CoordinateFamily J y (R.ω k)}]
      omega))
  replace a2 := mt (map_eq_zero_iff _ (R.B.linearIndependent.comp _ Subtype.val_injective).fintypeLinearCombination_injective).1 a2
  replace a1 := fun i => congrFun (LinearMap.mem_ker.1 a1) i
  have hKe := ke a _ rfl fun p => a1 (.inl p)
  change _ ≠ 0 at a2
  simp only [LinearMap.comp_apply, Function.comp_def] at a1 a2
  generalize Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a = x at a1 a2 hKe
  have hWeightMem : ∀ (χ : C → ℂ) (i : ℕ), χ ⟨x, hKe⟩ = i * φ χ₁ x → ∀ z ∈ genWeightSpace 𝔤 χ, z ∈ natMulGenEigenspaceSubalgebra x (φ χ₁ x) := fun χ i q z a =>
    Submodule.mem_iSup_of_mem i ((End.mem_maxGenEigenspace _ _ _).2 (q ▸ (mem_genWeightSpace _ _ _).1 a ⟨x, hKe⟩))
  have K := gen (R := R) (K := natMulGenEigenspaceSubalgebra x (φ χ₁ x)) sg eq_zero_of_mem_cartan_of_central ⟨trivial, m.2⟩ n fun k z _ _ w a => by
    obtain ⟨y, q, w⟩ | w := ty k z (fun x m => w x ⟨trivial, m.2⟩) a
    swap
    · exact hWeightMem 0 0 (by simp) z (z0 z fun x => w x (fun s b => by simpa using x.2 s b.1) fun y q => hOneLeZ2 _ (t y q).heMem4 x)
    obtain ⟨u, w, r⟩ : ∃ u, R.IsRootVector 𝔥 u z ∧ (u = v y ∨ u = -v y) := w.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
    let V : LieSubmodule ℂ C 𝔤 :=
      { carrier := {z | R.IsRootVector 𝔥 u z}
        add_mem' := fun a b x m => by rw [lie_add, a x m, b x m, smul_add]
        zero_mem' := fun x m => by simp
        smul_mem' := fun _ _ a x m => by rw [lie_smul, a x m, smul_comm]
        lie_mem := fun {x _} a => zero_add u ▸ IsRootVector.lie_add2 a fun s b => by simpa using x.2 s b.1 }
    have := (LieSubmodule.mem_toSubmodule _).2 ((eq_iSup_inf_genWeightSpace ℂ C 𝔤 V).le w)
    rw [LieSubmodule.iSup_toSubmodule] at this
    refine (iSup_le fun χ z a => by_contra fun b => b ?_ : _ ≤ (natMulGenEigenspaceSubalgebra x (φ χ₁ x)).toSubmodule) this
    have hReflect : ∀ y ∈ J, ∀ u u', u' = u - (u ⬝ᵥ y) • v y → (∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.IsRootVector 𝔥 u z) →
        ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.IsRootVector 𝔥 u' z := fun y q u u' r ⟨z, a, b, w⟩ => r ▸ (t y q).reflection2
      (N := (genWeightSpace 𝔤 χ).toSubmodule) (fun x m z a => by
        simpa using lie_mem_genWeightSpace_of_mem_genWeightSpace (z0 _ (hOneLeZ2 x m)) a) a b w
    have hRefl := fun y q => hReflect y q (-v y) (v y) (by rw [neg_dotProduct, (t y q).eq_zero_of_zsmul_eq_zero]; module)
    have r1 : ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.IsRootVector 𝔥 u z := ⟨z, a.2, fun o => b (o ▸ zero_mem _), a.1⟩
    have r2 := r.elim (· ▸ r1) fun r => hRefl y q (r ▸ r1)
    have hChiMem : χ ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, (eq_or_ne y y₀).elim (· ▸ r2) fun d => hRefl _ j (hReflect y q _ _ (by
      rw [sub_dotProduct, (t y q).eq_zero_of_zsmul_eq_zero, v2 _ j y q, if_neg d.symm]; module) (hReflect _ j _ (v y - v y₀) (by rw [v2 y q _ j, if_neg d, one_smul]) r2))⟩
    rcases eq_or_ne χ χ₀ with rfl | d
    · exact hWeightMem _ 0 (by simp [χ₀]) z a.2
    refine hWeightMem _ 1 ((LinearMap.congr_fun (phiPrime χ) ⟨x, hKe⟩).symm.trans ?_) z a.2
    rcases eq_or_ne χ χ₁ with rfl | d'
    · simp
    simpa [sub_eq_zero] using a1 (.inr ⟨χ, by simp only [Finset.mem_erase]; exact ⟨d', d, hChiMem⟩⟩)
  exact a2 (hCProp x hKe fun y b => killingForm_eq_zero_of_commute K (congrArg Subtype.val (trivial_lie_zero C C ⟨x, hKe⟩ ⟨y, b⟩)))
omit E sg [IsKilling ℂ 𝔤] in
theorem reflection_system_holds (s : IsAdIrreducible 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) : ShiftedBaseIndex R.ω (R.T 𝔥) (R.HasSl2Triple 𝔥) := by
  have wz : ∀ {u v}, (∀ x ∈ 𝔥 ⊓ H, R.w u x = R.w v x) → ∀ x ∈ R.T 𝔥, u ⬝ᵥ x = v ⬝ᵥ x := fun a x m => by
    exact_mod_cast (R.weight_intEmbed_eq_dot _ _).symm.trans ((a _ ⟨m, R.intEmbed_mem_cartan x⟩).trans (R.weight_intEmbed_eq_dot _ _))
  exact ⟨fun v y ⟨e, f, t⟩ => ⟨t.pairsIntegrally, ⟨f, e, t.symm⟩, (t.heWeight.ex t.t.e_ne_zero).imp fun _ => wz⟩,
    fun v y ⟨e, f, t⟩ k => let ⟨z, _, d, w⟩ := t.reflection2 (N := ⊤) (fun _ _ _ _ => trivial) trivial (R.B.ne_zero k) (R.isRootVector_basis k)
      (w.ex d).imp fun _ => wz, fun v y v' y' ⟨e, f, t⟩ ⟨e', f', t'⟩ => by
      obtain ⟨z, a, d, w⟩ := t.reflection2 degree_closure_realization t'.heMem4 t'.t.e_ne_zero t'.heWeight
      obtain ⟨y'', f, t⟩ := degree_blockSum_ge nd sc a d w (x := R.cartanEmbedding (y' - (v ⬝ᵥ y') • y)) (by
        simp only [weight_intEmbed_eq_dot, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, t.eq_zero_of_zsmul_eq_zero, t'.eq_zero_of_zsmul_eq_zero, Int.cast_ne_zero]
        exact fun o => two_ne_zero (by linear_combination o : (2 : ℤ) = 0)) ⟨sub_mem t'.pairsIntegrally.1 (zsmul_mem t.pairsIntegrally.1 _), R.intEmbed_mem_cartan _⟩
      exact ⟨y'', z, f, t⟩, fun Y l ⟨y, a, d⟩ h u p x m => by
      exact_mod_cast (R.weight_intEmbed_eq_dot u x).symm.trans ((Submodule.span_le.2 (by
        rintro _ ⟨x, a, rfl⟩; exact (R.weight_intEmbed_eq_dot _ _).trans (Int.cast_eq_zero.2 (p x a))) : _ ≤ LinearMap.ker (R.w u))
        (hbStep nd sc s c l a d h ⟨m, R.intEmbed_mem_cartan x⟩))⟩
omit sg in
theorem hundred_le_lam [IsSimple ℂ 𝔥] (m : μ ∈ R.T 𝔥 ∧ IsBoundedVector R.ω μ ∧ μ ≠ 0) (n : ¬ H ≤ 𝔥.normalizer) :
    4 ≤ finrank ℂ (maxTrivSubmodule ℂ 𝔥 𝔤) := by
  classical
  have s : IsAdIrreducible 𝔥 := fun I l s => by
    rcases IsSimple.eq_bot_or_eq_top (⟨I.comap 𝔥.toSubmodule.subtype, fun {x z} a => s x x.2 z a⟩ : LieIdeal ℂ 𝔥) with z | z
    exacts [.inl (eq_bot_iff.2 fun x a => congrArg Subtype.val ((LieSubmodule.eq_bot_iff _).1 z ⟨x, l a⟩ a)),
      .inr fun x a => z.ge (LieSubmodule.mem_top (⟨x, a⟩ : 𝔥))]
  have c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0 := fun x a b =>
    congrArg Subtype.val (eq_zero_of_mem_cartan_of_central (H := ⊤) (⟨x, a.1⟩ : 𝔥) ⟨trivial, trivial⟩ fun z _ => Subtype.ext (b z z.2))
  obtain ⟨v, y, a, q⟩ : ∃ v y, R.HasSl2Triple 𝔥 v y ∧ Q R.ω y y ≠ 2 * g := by
    by_contra! q
    refine n fun x a => (𝔥.mem_normalizer_iff x).2 (R.exists_scaled_trace_projection (p := 𝔥.toSubmodule.comap (ad ℂ 𝔤 x)) degree_closure_realization.t fun k z b d w => ?_)
    change ⁅x, z⁆ ∈ 𝔥
    by_cases o : ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = 0
    · exact R.hCommute23 x a z (sc z b fun x m => by rw [w x m, o x m, zero_smul]) ▸ zero_mem _
    push Not at o
    obtain ⟨x', p, o⟩ := o
    obtain ⟨y, f, t⟩ := degree_blockSum_ge nd sc b d w o p
    exact (reflective_root_extends_top E t.pairsIntegrally.1 t.eq_zero_of_zsmul_eq_zero (q _ _ ⟨_, _, t⟩)).2 z w x ⟨trivial, a⟩ ▸ 𝔥.smul_mem _ b
  obtain ⟨μ, J, o⟩ := E.exists_segment R.trace_bound_theorem (reflection_system_holds nd sc s c) m a q
  obtain ⟨v, e, f, -, -, -, -, ke⟩ := pre nd sc E s c o
  obtain ⟨y, -, num⟩ := o.num
  let L := Fintype.linearCombination ℂ fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k
  let F := LinearMap.pi (fun p : Σ y : J, {k // CoordinateFamily J y (R.ω k)} => R.B.coord p.2.1 ∘ₗ ad ℂ 𝔤 (e p.1)) ∘ₗ L
  have p := F.finrank_range_add_finrank_ker
  have q := (LinearMap.range F).finrank_le
  have r : finrank ℂ (LinearMap.ker F) ≤ finrank ℂ (maxTrivSubmodule ℂ 𝔥 𝔤).toSubmodule := LinearMap.finrank_le_finrank_of_injective
    (f := L.restrict fun a b x => ke a _ rfl (congrFun (LinearMap.mem_ker.1 b)) x x.2) fun a b q => Subtype.ext
      ((R.B.linearIndependent.comp _ Subtype.val_injective).fintypeLinearCombination_injective (congrArg Subtype.val q))
  simp only [indicatorSum_eq_card_subtype, ← Nat.cast_sum] at num
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sigma] at p q
  rw [Finset.sum_coe_sort J fun y => Fintype.card {k // CoordinateFamily J y (R.ω k)}] at q
  exact le_trans (by omega) r
omit E in
theorem hasSemisimpleEigenWitness_of_bounded_orthogonal (n : 𝔥 ≠ ⊤) (m : μ ∈ R.T 𝔥 ∧ IsBoundedVector R.ω μ ∧ μ ≠ 0) (hK6 : R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0)
    (h : (∃ g d, ExponentVector R.ω g d) ∨ ∃ Y : Set (ι → ℤ), Y ⊆ R.T 𝔥 ∧ (∃ y ∈ Y, y ≠ 0) ∧ (∀ x ∈ Y, IsBoundedVector R.ω x) ∧
      (∀ v y, R.HasSl2Triple 𝔥 v y → ∀ x ∈ Y, IsBoundedVector R.ω (x - (v ⬝ᵥ x) • y) → x - (v ⬝ᵥ x) • y ∈ Y) ∧
      ((𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.cartanEmbedding '' Y) → H ≤ 𝔥)) : HasSemisimpleEigenWitness H 𝔥 := by
  by_contra G
  have m' : R.cartanEmbedding μ ∈ 𝔥 ⊓ H := ⟨m.1, R.intEmbed_mem_cartan _⟩
  have n' : R.cartanEmbedding μ ≠ 0 := fun z => m.2.2 (posDef2 R.trace_bound_theorem (by simpa [z] using (R.killingForm_cartanEmbedding μ μ).symm : _ = _).le)
  obtain ⟨e, a, f, b, q⟩ : ∃ e ∈ 𝔥, ∃ f ∈ 𝔥, ⁅e, f⁆ ≠ 0 := by
    by_contra! q
    obtain ⟨i, p⟩ := Function.ne_iff.1 hK6.1
    refine G (R.witness_of_centralizing_element m' n' (𝔯 := matrixCentralizer {R.cartanEmbedding μ}) (e := R.cartanEmbedding (Pi.single i 1)) (f := R.B k) (fun z a b => top_killing_nondegenerate z trivial fun y _ =>
      LinearMap.congr_fun (R.B.ext (f₂ := 0) fun j => by_contra fun o => o (b _ ?_)) y) ?_ ?_ ?_
      (fun x a z b => (matrixCentralizer _).lie_mem (by rintro _ rfl; exact q _ m.1 _ a) b) fun z a => a _ rfl)
    · rintro _ rfl
      have := killing_lie_left_skew (R.cartanEmbedding μ) z (R.B j)
      rw [a _ rfl, R.wt _ _ m'.2, map_smul, map_zero, LinearMap.zero_apply, zero_eq_neg, smul_eq_zero] at this
      rw [R.wt _ _ m'.2, this.resolve_right o, zero_smul]
    · rintro _ rfl; exact R.hCommute23 _ m'.2 _ (R.intEmbed_mem_cartan _)
    · rintro _ rfl; simp [R.wt _ _ m'.2, weight_intEmbed_eq_dot, hK6.2]
    simpa [R.wt _ _ (R.intEmbed_mem_cartan _), weight_intEmbed_eq_dot, R.B.ne_zero] using p
  have c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0 := fun x m p => by_contra fun d => G (R.witness_of_centralizing_element m d nd a b q degree_closure_realization p)
  have adj : ∀ x ∈ 𝔥 ⊓ H, (∀ v y, R.HasSl2Triple 𝔥 v y → ∃ n : ℤ, R.w v x = n) → ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n := fun x m p k =>
    by_contra fun d => G (use m (not_exists.1 d) nd a b q degree_closure_realization (R.exists_scaled_trace_projection degree_closure_realization.t fun k z a d w => by
      obtain ⟨n, o⟩ : ∃ n : ℤ, R.w (R.ω k) x = n := by_contra fun o =>
        let ⟨y, f, t⟩ := degree_blockSum_ge nd sc a d w (fun z => o ⟨0, by simpa using z⟩) m; o (p _ y ⟨_, f, t⟩)
      exact Submodule.mem_iSup_of_mem n (End.mem_eigenspace_iff.2 (o ▸ w x m))))
  have s := adIrreducible_of_no_witness nd sc G c R
  have S := reflection_system_holds (R := R) nd sc s c
  refine n (eq_top_of_cartan_le nd adj ?_)
  rcases h with ⟨g, d, E⟩ | ⟨Y, l, ⟨y, a, d⟩, p, r, o⟩
  · exact cartan_le_of_root_norm_eq nd adj sc sg E m' n' fun v y a => by_contra fun o => let ⟨_, _, o⟩ := E.exists_segment R.trace_bound_theorem S m a o; G (eq_zero_of_zsmul_eq_zero nd sc sg E s c o)
  exact o (hbStep nd sc s c l a d fun v y a x b => r v y a x b (S.reflect_bounded a (l b) (p x b)).1)

end firstRadius
end PureShimura2.LT.R
