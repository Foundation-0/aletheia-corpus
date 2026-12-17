/- Reading edition
Defines the rank of an element as the count of strictly smaller values, relates it to
sorted enumerations and lexicographic packed keys, and bounds the size of checking binary
rank encodings.
-/

module
public import P.Auxiliary.C.ConditionalSizeAndFlagPairings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι X J : Type} [Fintype X] [Fintype J]

def rank (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma rank_le_card (f : X → ℕ) (x : X) : rank f x ≤ card X := by
  exact Finset.card_le_univ _

lemma rank_eq_sorted_index {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : rank f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold rank
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma exists_strictMono_enumeration {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma packed_lt_iff_lex {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma packed_key_injective {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma depends_on_one_coord_inl {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : DependsOnOneCoord f) :
    DependsOnOneCoord fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma depends_on_one_coord_eval {κ : Type} (j : κ) : DependsOnOneCoord fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma dependsOnOneCoord_const {κ : Type} [Nonempty κ] (c : F) : DependsOnOneCoord fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma sorted_list_constraints_iff_rank {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (levelStepCount : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => binaryEncode (levelStepCount (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, binaryEncode (pp z) < n + 1) ∧
      (∀ i : Fin n, binaryEncode (fun a => L i.castSucc (.inl a)) * 2 ^ w + binaryEncode (fun a => L i.castSucc (.inr a)) <
        binaryEncode (fun a => L i.succ (.inl a)) * 2 ^ w + binaryEncode (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => binaryDecode w i) j = Sum.elim pp (fun i : Fin (n + 1) => binaryDecode w i) j' →
        Sum.elim (fun z => Sum.elim (levelStepCount z) (binaryDecode w (e z))) L j =
          Sum.elim (fun z => Sum.elim (levelStepCount z) (binaryDecode w (e z))) L j') ↔
    (L = fun i => Sum.elim (levelStepCount (q.symm i)) (binaryDecode w (e (q.symm i)))) ∧
      ∀ z, binaryEncode (pp z) = rank (fun z => binaryEncode (levelStepCount z) * 2 ^ w + e z) z := by
  have hEncodeDecode : ∀ i : Fin (n + 1), binaryEncode (binaryDecode w i) = i := fun i => binaryEncode_binaryDecode (by omega)
  have hEncodeDecode2 : ∀ z, binaryEncode (binaryDecode w (e z)) = e z := fun z => binaryEncode_binaryDecode (hw z)
  have hpq : ∀ z, rank (fun z => binaryEncode (levelStepCount z) * 2 ^ w + e z) z = q z := rank_eq_sorted_index q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨binaryEncode (pp z), h1 z⟩
    have hPpEqDecode : ∀ z, pp z = binaryDecode w (π z) := fun z => binaryEncode_injective (by rw [hEncodeDecode])
    have hL : ∀ z, L (π z) = Sum.elim (levelStepCount z) (binaryDecode w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using hPpEqDecode z)).symm
    have hπ : π.Injective := fun z z' hPiEq => by
      have := congrArg (fun v => binaryEncode fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L hPiEq).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [hEncodeDecode2, hEncodeDecode2] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have hEncodedParts : ∀ z, binaryEncode (fun a => L (π z) (.inl a)) * 2 ^ w + binaryEncode (fun a => L (π z) (.inr a)) =
        binaryEncode (levelStepCount z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [hEncodeDecode2]
    have hQ : StrictMono fun i => binaryEncode (levelStepCount (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => binaryEncode (fun a => L i (.inl a)) * 2 ^ w + binaryEncode (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, binaryEncode (levelStepCount (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          binaryEncode (fun a => L i (.inl a)) * 2 ^ w + binaryEncode (fun a => L i (.inr a)) := fun i => by
        rw [← hEncodedParts]; exact congrArg (fun i => binaryEncode (fun a => L i (.inl a)) * 2 ^ w + binaryEncode (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have hPiEqQ : ∀ z, π z = q z := fun z => Fin.ext ((rank_eq_sorted_index Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (hPiEqQ z)⟩
    have := hL (q.symm i)
    rwa [hPiEqQ, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, binaryEncode (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [hEncodeDecode2] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg binaryEncode hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg binaryEncode hj).trans (hEncodeDecode i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg binaryEncode hj).symm.trans (hEncodeDecode i))), q.symm_apply_apply]
      · rw [Fin.ext ((hEncodeDecode i).symm.trans ((congrArg binaryEncode hj).trans (hEncodeDecode i')))]

lemma rank_check_plain_size_bound {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, DependsOnOneCoord (k · z i))
    (hp : ∀ z i, DependsOnOneCoord (p · z i)) : hasPlainSizeBound (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      indicator2 (∀ z, binaryEncode (p x z) = rank (fun z => binaryEncode (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine auxiliarySpace_iff.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let restrictLeft : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, DependsOnOneCoord fun y : ι ⊕ B → F => p (restrictLeft y) z j := fun z j => depends_on_one_coord_inl (hp z j)
  have hRestrictedKey : ∀ z j, DependsOnOneCoord fun y : ι ⊕ B → F => k (restrictLeft y) z j := fun z j => depends_on_one_coord_inl (hk z j)
  have lL : ∀ i c, DependsOnOneCoord fun y : ι ⊕ B → F => L y i c := fun i c => depends_on_one_coord_eval _
  have lc : ∀ c : F, DependsOnOneCoord fun _ : ι ⊕ B → F => c := dependsOnOneCoord_const
  have t1 : hasPlainSizeBound (card X * (5 * w + 1)) fun y => indicator2 (∀ z, binaryEncode (p (restrictLeft y) z) < n + 1) := by
    refine indicator_forall fun z => congr_fun2 (Carry2.binary_lt_with_carry w (a := fun y => p (restrictLeft y) z) (b := fun _ => binaryDecode w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => bool_indicator_congr ?_
    rw [binaryEncode_binaryDecode hX']
    simp
  have t2 : hasPlainSizeBound (n * (5 * (h + w) + 3)) fun y => indicator2 (∀ i : Fin n,
      binaryEncode (fun a => L y i.castSucc (.inl a)) * 2 ^ w + binaryEncode (fun a => L y i.castSucc (.inr a)) <
        binaryEncode (fun a => L y i.succ (.inl a)) * 2 ^ w + binaryEncode (fun a => L y i.succ (.inr a))) := by
    have := indicator_forall (J := Fin n) fun i => hasSizeBound.concat_binary_lt (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have hSumIndexConstruction := consistency_rule (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (restrictLeft y)) fun i : Fin (n + 1) => binaryDecode w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (restrictLeft y) z) (binaryDecode w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [hRestrictedKey z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => binaryEncode (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => exists_strictMono_enumeration (packed_key_injective (k := fun z => binaryEncode (k x z)) he hw) hn
  have hCombinedEncoding := elim_unique_witness (indicator_and t1 (indicator_and t2 hSumIndexConstruction))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (binaryDecode w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, binaryEncode (p x z) = rank (fun z => binaryEncode (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (sorted_list_constraints_iff_rank hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine of_size_le hCombinedEncoding ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma exists_key_preserving_rank_pairing (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, rank (fun z => k z.1 * W + e z) x / 2 = rank (fun z => k z.1 * W + e z) y / 2 ∧
      rank (fun z => k z.1 * W + e z) x % 2 ≠ rank (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with hAux
  obtain ⟨q, hq⟩ := exists_strictMono_enumeration (packed_key_injective (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, rank key x = q x := rank_eq_sorted_index q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have hKeyLtIff : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => packed_lt_iff_lex (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv hPairCondition
    by_contra hNonzero
    have hkStrict : k u.1 < k v.1 := by
      have := (hKeyLtIff u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have hKeyFilterEqProd : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (hKeyLtIff z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact hkStrict
      · intro hz; exact (hKeyLtIff z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold rank; rw [hKeyFilterEqProd, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have hSigmaPreservesKey : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, hvDef⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← hvDef] at hi
    have hkv : k v.1 = k i := by rw [hvDef]; exact hSigmaPreservesKey _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have hqSucc : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← hvDef] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (hKeyLtIff v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (hKeyLtIff v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, hSigmaPreservesKey, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
