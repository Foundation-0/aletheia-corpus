/- Reading edition
Gives bounded-size circuits for binary addition and prefix counting, proves summing over
name-consistent assignments equals summing over free variables, and relates code agreement
to name consistency.
-/

module

public import P.Auxiliary.L.LexKeyLayerComparisonConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

lemma binary_add_circuit (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, DependsOnOneCoord (a · i)) → (∀ i, DependsOnOneCoord (b · i)) → (∀ i, DependsOnOneCoord (c · i)) → DependsOnOneCoord ci →
    hasSizeBound (6 * n + 1) fun x => indicator2 (binaryEncode (c x) = binaryEncode (a x) + binaryEncode (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (atom_relation hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [binaryEncode_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => DependsOnOneCoord.coord3 _
    refine (((((atom_relation (v false) ((ha 0).reindex2 Sum.inl) ((hb 0).reindex2 Sum.inl)
      fun y p q => y = p + q).conj2
      (atom_relation (v false) (v true) ((ha 0).reindex2 Sum.inl) fun y z p => y = 0 → z = p)).conj2
      ((atom_relation (v false) (v true) (hi.reindex2 Sum.inl) fun y z i => y = 1 → z = i).conj2
      (atom_relation ((hc 0).reindex2 Sum.inl) (v false) (hi.reindex2 Sum.inl) fun r y i => r = y + i))).conj2
      (ih (fun i => (ha i.succ).reindex2 Sum.inl) (fun i => (hb i.succ).reindex2 Sum.inl)
        (fun i => (hc i.succ).reindex2 Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, binaryEncode d = (d 0).val + 2 * binaryEncode fun i => d i.succ := fun d => by
      rw [binaryEncode_eq_sum, binaryEncode_eq_sum, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (binaryEncode fun i => a x i.succ) = A, (binaryEncode fun i => b x i.succ) = B,
      (binaryEncode fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have hCarryIdentity : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := hCarryIdentity p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def prefixCount {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma prefixCount_card {J : Type} [Fintype J] (S : J → Prop) : prefixCount S (card J) = #{j | S j} := by
  simp [prefixCount]

private lemma prefix_count_succ {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    prefixCount S (t + 1) = prefixCount S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [prefixCount, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma prefix_count_circuit {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, DependsOnOneCoord (act · j))
    (hr : ∀ t k, DependsOnOneCoord (r · t k)) :
    hasSizeBound ((card J + 1) * (6 * w + 1)) fun x =>
      indicator2 (∀ t, binaryEncode (r x t) = prefixCount (act x · = 1) t) := by
  refine of_size_le (congr_fun2 (indicator_and (binary_add_circuit w (fun _ => DependsOnOneCoord.const 0) (fun _ => DependsOnOneCoord.const 0) (hr 0)
    (DependsOnOneCoord.const 0)) (indicator_forall fun t : Fin (card J) => binary_add_circuit w (hr t.castSucc) (fun _ => DependsOnOneCoord.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => bool_indicator_congr ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, binaryEncode (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [binaryEncode_eq_sum]
  have hWitness : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : prefixCount (act x · = 1) 0 = 0 := by simp [prefixCount]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, prefix_count_succ, Fin.val_castSucc, hWitness]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, prefix_count_succ, hWitness, Fin.val_castSucc]; split_ifs <;> rfl

lemma sum_identify_eq {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → LaurentPoly) :
    ∑ u : J → V, indicator2 ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [bool_indicator_of_false, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [bool_indicator_of_true, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma exists_ternary_form {ι : Type} {s : ℕ} {Φ : (ι → F) → LaurentPoly} (h : hasPlainSizeBound s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : LaurentPoly) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma exists_uniform_form {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → LaurentPoly} (h : hasPlainSizeBound s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : LaurentPoly) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := exists_ternary_form h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, sum_sum_type_fun]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma code_agreement_iff_name_consistent {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma prod_sign_indicator_eq (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ endpointPermutation : (Fin 3 → F) × SignType, (if (indicator2 (ρ endpointPermutation.1 = endpointPermutation.2) : F) = 1 then
      ((if y = endpointPermutation.1 then endpointPermutation.2 else 1 : SignType) : LaurentPoly) else 1) = (ρ y : LaurentPoly) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v hWitness =>
      prod_eq_one fun sg _ => by simp [Ne.symm hWitness],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [indicator2, Ne.symm hsg]]
  simp [indicator2]

theorem conditional_rule : HasConditionalRepresentation := conditional_representation
theorem consistency_rule : HasTagConsistencyBound := tag_value_consistency
theorem compaction_rule : HasActiveSelectionBound := fun ι J Kv _ _ σ n act val out hNBound ha hWitness ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact congr_fun2 representable_one fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have hFunctionPairAux : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have hIndexLtTwoPow : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have hEncodeDecode : ∀ {m}, m < 2 ^ (σ + 1) → binaryEncode (binaryDecode (σ + 1) m) = m := binaryEncode_binaryDecode
  have hDecodeInj : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → binaryDecode (σ + 1) m = binaryDecode (σ + 1) m' →
      m = m' := fun h h' e => (hEncodeDecode h).symm.trans ((congrArg binaryEncode e).trans (hEncodeDecode h'))
  have hDecodeSuccNeZero : ∀ j, binaryDecode (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg binaryEncode h; rw [hEncodeDecode (hl j)] at this; simp [binaryEncode_eq_sum] at this
  have hWidthAux := prefix_count_circuit (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).reindex2 Sum.inl) fun t k => DependsOnOneCoord.coord3 (Sum.inr (Sum.inl (t, k)))
  have hIndexIndicator := indicator_forall fun i : Fin n => Carry2.binary_lt_with_carry (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => DependsOnOneCoord.const (binaryDecode (σ + 1) i k))
    (fun k => DependsOnOneCoord.coord3 (Sum.inr (Sum.inl (Fin.last _, k)))) (DependsOnOneCoord.const 0)
    (DependsOnOneCoord.coord3 (Sum.inr (Sum.inr i)))
  have hPairIndicator := indicator_forall fun p : Fin n × Kv =>
    atom_relation (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (DependsOnOneCoord.coord3 (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).reindex2 Sum.inl) (DependsOnOneCoord.coord3 (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine of_size_le ((((hWidthAux.conj2 hIndexIndicator).conj2 hPairIndicator).conj2
    (tag_value_consistency _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else binaryDecode (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (binaryDecode (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using hNBound) (by
        rintro (j | i) (k | k)
        exacts [DependsOnOneCoord.coord3 _, ((ha j).reindex2 Sum.inl).map fun a =>
          (if a = 1 then 0 else binaryDecode (σ + 1) (e j + 1)) k, DependsOnOneCoord.const _, DependsOnOneCoord.const _])
      (by rintro (j | i) k; exacts [(hWitness j k).reindex2 _, (ho i k).reindex2 _]))).elim
    (fun x => Sum.elim (fun p => binaryDecode (σ + 1) (prefixCount (act x · = 1) p.1) p.2) fun i : Fin n =>
      indicator2 ((i : ℕ) < prefixCount (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, hFunctionPairAux]
    have cl : ∀ t, prefixCount (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have hGrowthRateEq2 : ∀ j, growthRate (act x · = 1) j = prefixCount (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => binaryDecode (σ + 1) (prefixCount (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (binaryEncode_injective ((h1 p.1).trans (hEncodeDecode (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => indicator2 ((i : ℕ) < prefixCount (act x · = 1) (card J)) :=
        funext fun i => by rw [eq_indicator_iff_one_iff, h2, h1, hEncodeDecode (hIndexLtTwoPow i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < prefixCount (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := exists_rank_eq (by rwa [prefixCount_card] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, hGrowthRateEq2])
        rw [← hj, compact_at_rank (S := (act x · = 1)) hS]; exact this.symm
      · rw [compact_of_card_le (by rw [← prefixCount_card]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => hEncodeDecode (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [hEncodeDecode (hIndexLtTwoPow i), hEncodeDecode (cl _), Fin.val_last]; exact eq_indicator_iff_one_iff.1 rfl
      · rw [ho i, compact_of_card_le (by rw [← prefixCount_card]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, hFunctionPairAux] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := rank_injective (S := (act x · = 1)) hS hS' (hDecodeInj (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (hDecodeSuccNeZero j')
        · exact absurd he.2 (hDecodeSuccNeZero j)
        · obtain rfl := e.injective (Fin.ext (by simpa using hDecodeInj (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact hDecodeSuccNeZero j he.2
        rw [ho, ← hDecodeInj (cl _) (hIndexLtTwoPow i') (by simpa [hS] using he.1), ← hGrowthRateEq2,
          compact_at_rank (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact hDecodeSuccNeZero j' he.2.symm
        rw [ho, hDecodeInj (hIndexLtTwoPow i) (cl _) (by simpa [hS] using he.1), ← hGrowthRateEq2,
          compact_at_rank (S := (act x · = 1)) hS]
      · rw [Fin.ext (hDecodeInj (hIndexLtTwoPow i) (hIndexLtTwoPow i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem localization_rule : HasUniversalTranslatedEvaluator := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨shiftedTag, hc1, hTagConsistency⟩ := shifted_tag_value_consistency (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => DependsOnOneCoord.coord3 _) fun j _ => by cases j <;> exact DependsOnOneCoord.coord3 _
  refine ⟨_, inferInstance, _, ?_, translated_representation_laws.mono (translated_representation_laws.sum (translated_representation_laws.mul hc1 (translated_representation_laws.loc (prod_uniform fun i =>
    prod_uniform fun endpointPermutation : (Fin 3 → F) × SignType => representable_conditional_relation (DependsOnOneCoord.coord3 (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, endpointPermutation)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = endpointPermutation.1 then endpointPermutation.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hSizeBound : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have hSuccLeCubicProduct : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, hRel⟩ := exists_uniform_form (S := BinaryVector T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((BinaryVector T × P) ⊕ A ↪ BinaryVector (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (indicator2 (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [hRel]
  refine Eq.trans ?_ (sum_identify_eq
    (fun p : BinaryVector T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : BinaryVector T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : LaurentPoly))
  rw [← sum_uncurry]
  refine sum_congr rfl fun u _ => ?_
  rw [hTagConsistency _ ?_, show ∀ f : BinaryVector T × Fin (s + 1) → LaurentPoly, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (bool_indicator_congr (code_agreement_iff_name_consistent code
      (fun p : BinaryVector T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => prod_sign_indicator_eq _ _)
  · exact fun g i => rfl
theorem local_rules : TranslatedRepresentationLaws := translated_representation_laws

end
end AuxiliaryTheory.SignedSumProduct
