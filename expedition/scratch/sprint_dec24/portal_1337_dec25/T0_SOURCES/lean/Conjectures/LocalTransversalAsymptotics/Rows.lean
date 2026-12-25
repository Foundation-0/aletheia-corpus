import Conjectures.LocalTransversalAsymptotics.Tree
import Conjectures.LocalTransversalAsymptotics.Random

/-!
# Bounding the load of a polynomial row

This is Section 5 of the written proof.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

variable {V : Type} [DecidableEq V]

/-- The nodes selected when `M` is the set of matching nodes. -/
def sel (M : Finset ℕ) : Finset ℕ := M.filter fun v => pred v ⊆ M

/-- The total size of the selected groups. -/
def load (G : ℕ → Finset V) (S : Finset ℕ) : ℕ := ∑ v ∈ S, (G v).card

theorem mem_sel {M : Finset ℕ} {v : ℕ} : v ∈ sel M ↔ v ∈ M ∧ pred v ⊆ M := mem_filter

/-- The moment bound. -/
theorem moment {N : Finset ℕ} {r s : ℕ} {c p : ℝ} (h : Bounded N r c) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 2 * r * r ≤ s) :
    expect p N (fun M => ((sel M).card : ℝ) ^ (2 * r))
      ≤ ∑ a ∈ range (2 * r * r + 1), (a : ℝ) ^ (2 * r) * ((2 ^ s * c) ^ a * p ^ a) := by
  set Tu : Finset (Fin (2 * r) → ℕ) := Fintype.piFinset fun _ => N with hTu
  set cl : (Fin (2 * r) → ℕ) → Finset ℕ :=
    fun τ => univ.biUnion fun i => insert (τ i) (pred (τ i)) with hcl
  have hτN : ∀ τ ∈ Tu, ∀ i, τ i ∈ N := fun τ hτ i => Fintype.mem_piFinset.1 hτ i
  have hclN : ∀ τ ∈ Tu, cl τ ⊆ N := by
    intro τ hτ x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    rcases mem_insert.1 hx with rfl | hx
    exacts [hτN τ hτ i, h.pred_sub _ (hτN τ hτ i) hx]
  have hclc : ∀ τ ∈ Tu, Closed (cl τ) := by
    intro τ hτ x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    have hsub : insert (τ i) (pred (τ i)) ⊆ cl τ :=
      subset_biUnion_of_mem (fun i => insert (τ i) (pred (τ i))) (mem_univ i)
    refine Subset.trans ?_ ((subset_insert _ _).trans hsub)
    rcases mem_insert.1 hx with rfl | hx
    exacts [Subset.rfl, h.pred_closed _ (hτN τ hτ i) x hx]
  have hclcard : ∀ τ ∈ Tu, (cl τ).card ∈ range (2 * r * r + 1) := by
    intro τ hτ
    rw [mem_range, Nat.lt_succ_iff]
    have h1 : ∀ i ∈ (univ : Finset (Fin (2 * r))), (insert (τ i) (pred (τ i))).card ≤ r := by
      intro i _
      have := h.pred_card _ (hτN τ hτ i)
      exact (card_insert_le _ _).trans this
    have h2 := card_biUnion_le_card_mul _ _ _ h1
    rwa [card_univ, Fintype.card_fin] at h2
  have hpow : ∀ M ⊆ N, ((sel M).card : ℝ) ^ (2 * r)
      = ∑ τ ∈ Tu, if cl τ ⊆ M then (1 : ℝ) else 0 := by
    intro M hM
    have e : (Tu.filter fun τ => cl τ ⊆ M) = Fintype.piFinset fun _ => sel M := by
      ext τ
      simp only [mem_filter, Fintype.mem_piFinset, hTu]
      constructor
      · rintro ⟨-, hsub⟩ i
        have h1 : insert (τ i) (pred (τ i)) ⊆ M :=
          (subset_biUnion_of_mem (fun i => insert (τ i) (pred (τ i))) (mem_univ i)).trans hsub
        rw [insert_subset_iff] at h1
        exact mem_sel.2 h1
      · intro H
        refine ⟨fun i => hM (mem_sel.1 (H i)).1, ?_⟩
        refine biUnion_subset.2 fun i _ => ?_
        exact insert_subset_iff.2 (mem_sel.1 (H i))
    rw [sum_boole, e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow]
  have h1 : expect p N (fun M => ((sel M).card : ℝ) ^ (2 * r))
      ≤ expect p N (fun M => ∑ τ ∈ Tu, if cl τ ⊆ M then (1 : ℝ) else 0) :=
    expect_mono hp hp1 fun M hM => (hpow M hM).le
  rw [expect_sum] at h1
  refine h1.trans ?_
  rw [sum_congr rfl fun τ hτ => expect_subset (p := p) (hclN τ hτ),
    ← sum_fiberwise_of_maps_to (t := range (2 * r * r + 1)) (g := fun τ => (cl τ).card) hclcard]
  refine sum_le_sum fun a ha => ?_
  have hmaps : ∀ τ ∈ Tu.filter fun τ => (cl τ).card = a, cl τ ∈ ideals N a := by
    intro τ hτ
    rw [mem_filter] at hτ
    exact mem_ideals.2 ⟨hclN τ hτ.1, hclc τ hτ.1, hτ.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ I ∈ ideals N a,
      ∑ τ ∈ (Tu.filter fun τ => (cl τ).card = a).filter fun τ => cl τ = I, p ^ (cl τ).card
        ≤ (a : ℝ) ^ (2 * r) * p ^ a := by
    intro I hI
    have hIa := (mem_ideals.1 hI).2.2
    have e : ∀ τ ∈ (Tu.filter fun τ => (cl τ).card = a).filter fun τ => cl τ = I,
        p ^ (cl τ).card = p ^ a := by
      intro τ hτ
      rw [(mem_filter.1 (mem_filter.1 hτ).1).2]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp a)
    have hsub : ((Tu.filter fun τ => (cl τ).card = a).filter fun τ => cl τ = I)
        ⊆ Fintype.piFinset fun _ => I := by
      intro τ hτ
      refine Fintype.mem_piFinset.2 fun i => ?_
      rw [← (mem_filter.1 hτ).2]
      exact mem_biUnion.2 ⟨i, mem_univ i, mem_insert_self _ _⟩
    have := card_le_card hsub
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hIa] at this
    exact_mod_cast this
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have has : a ≤ s := by
    rw [mem_range] at ha; omega
  have h2 := card_ideals_le h hc has
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (a : ℝ) ^ (2 * r) * p ^ a from mul_nonneg (by positivity) (pow_nonneg hp a))
  exact h3.trans_eq (by ring)

/-- The ideals of size less than `r`. -/
def small (N : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  N.powerset.filter fun P => Closed P ∧ P.card < r

theorem mem_small {N P : Finset ℕ} {r : ℕ} : P ∈ small N r ↔ P ⊆ N ∧ Closed P ∧ P.card < r := by
  simp [small]

theorem sum_small {N : Finset ℕ} {r : ℕ} (f : ℕ → ℝ) :
    ∑ P ∈ small N r, f P.card = ∑ a ∈ range r, ((ideals N a).card : ℝ) * f a := by
  have hmaps : ∀ P ∈ small N r, P.card ∈ range r := fun P hP =>
    mem_range.2 (mem_small.1 hP).2.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun a ha => ?_
  have e : ((small N r).filter fun P => P.card = a) = ideals N a := by
    ext P
    rw [mem_filter, mem_small, mem_ideals]
    rw [mem_range] at ha
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, by omega⟩, h3⟩
  rw [e, sum_congr rfl (g := fun _ => f a) fun P hP => by rw [(mem_ideals.1 hP).2.2], sum_const,
    nsmul_eq_mul]

section Dup

variable (W : ℕ → Finset V → Finset V) (r : ℕ) (δ q : ℝ) (N : Finset ℕ) (G : ℕ → Finset V)

/-- The overlap of the pools of incomparable active ideals. -/
noncomputable def dup (M : Finset ℕ) : ℝ :=
  ∑ P ∈ small N r, ∑ Q ∈ small N r,
    if P ∪ Q ⊆ M ∧ ¬ P ⊆ Q ∧ ¬ Q ⊆ P then ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ) else 0

variable {W r δ q N G}

theorem dup_nonneg (M : Finset ℕ) : 0 ≤ dup W r δ q N G M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem dup_bound {p c w : ℝ} (h : Bounded N r c) (hc : 0 ≤ c) (hp : 0 ≤ p) (hpq : p * q ≤ 1)
    (hδ : 0 < δ) (hq : 0 < q) (hw : 0 ≤ w)
    (hU : ∀ P ∈ small N r, ((Ut W δ q N G P).card : ℝ) ≤ w) :
    expect p N (dup W r δ q N G)
      ≤ 2 ^ r * r * δ * w * ∑ a ∈ range r, (2 ^ r * c) ^ a * p ^ a := by
  have e1 : expect p N (dup W r δ q N G) = ∑ P ∈ small N r, ∑ Q ∈ small N r,
      if ¬ P ⊆ Q ∧ ¬ Q ⊆ P
        then ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ) * p ^ (P ∪ Q).card else 0 := by
    unfold dup
    rw [expect_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [expect_sum]
    refine sum_congr rfl fun Q hQ => ?_
    have hPQ : P ∪ Q ⊆ N := union_subset (mem_small.1 hP).1 (mem_small.1 hQ).1
    split_ifs with hinc
    · rw [← expect_subset (p := p) hPQ, ← expect_mul]
      refine congrArg _ (funext fun M => ?_)
      by_cases hM : P ∪ Q ⊆ M
      · rw [ite_eq_left ⟨hM, hinc⟩, ite_eq_left hM, mul_one]
      · rw [ite_eq_right fun h => hM h.1, ite_eq_right hM, mul_zero]
    · exact (congrArg _ (funext fun M => ite_eq_right fun h => hinc h.2)).trans (expect_const 0)
  have hP : ∀ P ∈ small N r, (∑ Q ∈ small N r, if ¬ P ⊆ Q ∧ ¬ Q ⊆ P
        then ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ) * p ^ (P ∪ Q).card else 0)
      ≤ 2 ^ r * r * δ * w * p ^ P.card := by
    intro P hPs
    have hPm := mem_small.1 hPs
    set J := (small N r).filter fun Q => ¬ P ⊆ Q ∧ ¬ Q ⊆ P with hJ
    have e2 : (∑ Q ∈ small N r, if ¬ P ⊆ Q ∧ ¬ Q ⊆ P
          then ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ) * p ^ (P ∪ Q).card else 0)
        = ∑ y ∈ Ut W δ q N G P, ∑ Q ∈ J.filter fun Q => y ∈ Ut W δ q N G Q,
          p ^ (P ∪ Q).card := by
      rw [← sum_filter, ← hJ]
      have : ∀ Q, ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ) * p ^ (P ∪ Q).card
          = ∑ y ∈ Ut W δ q N G P, if y ∈ Ut W δ q N G Q then p ^ (P ∪ Q).card else 0 := by
        intro Q
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
      simp only [this]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => (sum_filter _ _).symm
    have hy : ∀ y ∈ Ut W δ q N G P, (∑ Q ∈ J.filter fun Q => y ∈ Ut W δ q N G Q,
        p ^ (P ∪ Q).card) ≤ 2 ^ r * r * δ * p ^ P.card := by
      intro y _
      set ix := (P.powerset.filter Closed) ×ˢ (Ico 1 r) with hix
      set F : Finset ℕ × ℕ → Finset (Finset ℕ) := fun i =>
        ((exts N i.1 i.2).filter fun Q => y ∈ Ut W δ q N G Q).filter fun Q => P ∩ Q = i.1 with hF
      have hcover : (J.filter fun Q => y ∈ Ut W δ q N G Q) ⊆ ix.biUnion F := by
        intro Q hQ
        rw [mem_filter, hJ, mem_filter] at hQ
        obtain ⟨⟨hQs, -, hQP⟩, hyQ⟩ := hQ
        have hQm := mem_small.1 hQs
        have hI : P ∩ Q ⊂ Q := inter_subset_right.ssubset_of_ne fun h =>
          hQP (h ▸ inter_subset_left)
        have hIc : Closed (P ∩ Q) := fun v hv => by
          rw [mem_inter] at hv
          exact subset_inter (hPm.2.1 v hv.1) (hQm.2.1 v hv.2)
        have hlt := card_lt_card hI
        have hcard : (P ∩ Q).card + (Q.card - (P ∩ Q).card) = Q.card := by omega
        refine mem_biUnion.2 ⟨(P ∩ Q, Q.card - (P ∩ Q).card), ?_, ?_⟩
        · refine mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 inter_subset_left, hIc⟩,
            mem_Ico.2 ⟨by dsimp only; omega, ?_⟩⟩
          have := hQm.2.2
          dsimp only; omega
        · exact mem_filter.2 ⟨mem_filter.2
            ⟨mem_exts.2 ⟨⟨hQm.1, hQm.2.1, hcard.symm⟩, inter_subset_right⟩, hyQ⟩, rfl⟩
      have h1 : (∑ Q ∈ J.filter fun Q => y ∈ Ut W δ q N G Q, p ^ (P ∪ Q).card)
          ≤ ∑ i ∈ ix, ∑ Q ∈ F i, p ^ (P ∪ Q).card := by
        refine (sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => pow_nonneg hp _).trans ?_
        have hdisj : (ix : Set (Finset ℕ × ℕ)).PairwiseDisjoint F := by
          intro i _ j _ hij
          rw [Function.onFun, disjoint_left]
          intro Q hi hj
          rw [hF] at hi hj
          dsimp only at hi hj
          rw [mem_filter, mem_filter, mem_exts] at hi hj
          apply hij
          have e1 : i.1 = j.1 := hi.2.symm.trans hj.2
          have e2 := hi.1.1.1.2.2
          have e3 := hj.1.1.1.2.2
          rw [e1] at e2
          exact Prod.ext e1 (by omega)
        rw [sum_biUnion hdisj]
      have h2 : ∀ i ∈ ix, ∑ Q ∈ F i, p ^ (P ∪ Q).card ≤ δ * p ^ P.card := by
        intro i hi
        rw [hix, mem_product, mem_filter, mem_powerset, mem_Ico] at hi
        have hterm : ∀ Q ∈ F i, p ^ (P ∪ Q).card = p ^ P.card * p ^ i.2 := by
          intro Q hQ
          rw [hF] at hQ
          dsimp only at hQ
          rw [mem_filter, mem_filter, mem_exts] at hQ
          have h3 := card_union_add_card_inter P Q
          rw [hQ.2, hQ.1.1.1.2.2] at h3
          rw [← pow_add]; congr 1; omega
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        have hcount : ((F i).card : ℝ) ≤ δ * q ^ i.2 := by
          have h3 : (F i).card ≤ ((exts N i.1 i.2).filter fun Q => y ∈ Ut W δ q N G Q).card :=
            card_filter_le _ _
          rcases ((exts N i.1 i.2).filter fun Q => y ∈ Ut W δ q N G Q).eq_empty_or_nonempty
            with h4 | h4
          · rw [h4, card_empty, Nat.le_zero] at h3
            rw [h3, Nat.cast_zero]; positivity
          · exact le_trans (by exact_mod_cast h3)
              (thinned hi.1.2 i.2 hi.2.1 y h4).le
        have h5 : p ^ i.2 * q ^ i.2 ≤ 1 := by
          rw [← mul_pow]
          exact pow_le_one₀ (mul_nonneg hp hq.le) hpq
        have h6 := mul_le_mul_of_nonneg_right hcount
          (show 0 ≤ p ^ P.card * p ^ i.2 from mul_nonneg (pow_nonneg hp _) (pow_nonneg hp _))
        refine h6.trans ?_
        have e : δ * q ^ i.2 * (p ^ P.card * p ^ i.2) = δ * p ^ P.card * (p ^ i.2 * q ^ i.2) := by
          ring
        rw [e]
        exact mul_le_of_le_one_right (mul_nonneg hδ.le (pow_nonneg hp _)) h5
      refine h1.trans ((sum_le_sum h2).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have hix_card : (ix.card : ℝ) ≤ 2 ^ r * r := by
        have h3 : (P.powerset.filter Closed).card ≤ 2 ^ r :=
          (card_filter_le _ _).trans (by
            rw [card_powerset]
            exact Nat.pow_le_pow_right (by norm_num) hPm.2.2.le)
        have h4 : (Ico 1 r).card ≤ r := by rw [Nat.card_Ico]; omega
        rw [hix, card_product]
        exact_mod_cast Nat.mul_le_mul h3 h4
      have := mul_le_mul_of_nonneg_right hix_card
        (show 0 ≤ δ * p ^ P.card from mul_nonneg hδ.le (pow_nonneg hp _))
      exact this.trans_eq (by ring)
    rw [e2]
    refine (sum_le_sum hy).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hU P hPs)
      (show 0 ≤ 2 ^ r * r * δ * p ^ P.card from
        mul_nonneg (by positivity) (pow_nonneg hp _))
    exact this.trans_eq (by ring)
  rw [e1]
  refine (sum_le_sum hP).trans ?_
  rw [← mul_sum, sum_small (fun a => p ^ a)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (card_ideals_le h hc (mem_range.1 ha).le) (pow_nonneg hp a)

end Dup

/-- The eligible weight of `v`, in units of `b`. -/
noncomputable def weight (G : ℕ → Finset V) (b : ℕ) (t : ℝ) (v : ℕ) (M : Finset ℕ) : ℝ :=
  if pred v ⊆ M ∧ (load G ((sel M).filter fun u => u < v) : ℝ) ≤ t
    then min (((G v).card : ℝ) / b) 1 else 0

theorem sel_filter_lt (M : Finset ℕ) (v : ℕ) :
    (sel M).filter (fun u => u < v) = (sel (M.filter fun u => u < v)).filter fun u => u < v := by
  ext u
  simp only [mem_filter, mem_sel]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1, h3⟩, fun a ha => mem_filter.2 ⟨h2 ha, lt_trans (lt_of_mem_pred ha) h3⟩⟩, h3⟩
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
    exact ⟨⟨h1, fun a ha => (mem_filter.1 (h2 ha)).1⟩, h3⟩

theorem weight_dep (G : ℕ → Finset V) (b : ℕ) (t : ℝ) (v : ℕ) (M : Finset ℕ) :
    weight G b t v M = weight G b t v (M.filter fun u => u < v) := by
  have h1 : (pred v ⊆ M) ↔ (pred v ⊆ M.filter fun u => u < v) :=
    ⟨fun h a ha => mem_filter.2 ⟨h ha, lt_of_mem_pred ha⟩,
      fun h => h.trans (filter_subset _ _)⟩
  unfold weight
  rw [sel_filter_lt]
  exact ite_congr (propext (and_congr_left' h1)) (fun _ => rfl) fun _ => rfl

theorem numeric (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 20) :
    η ^ 2 * (1 + 6 * η) + (Real.exp η - 1) * (1 + 2 * η) ≤ η * (1 - η) * (1 + 6 * η) := by
  have h1 : Real.exp η - 1 ≤ η + η ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := η) (by rw [abs_of_nonneg hη]; linarith)
    have := (abs_le.1 h).2
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 2 * η by linarith)
  have h3 : 0 ≤ η ^ 2 * (1 - 14 * η) := mul_nonneg (sq_nonneg _) (by linarith)
  have h4 : 0 ≤ η ^ 3 := by positivity
  nlinarith [h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- The exposure argument up to the first crossing. -/
theorem crossing {W : ℕ → Finset V → Finset V} {b r : ℕ} {δ q : ℝ} {N : Finset ℕ}
    {G : ℕ → Finset V} (hT : Tree W b r δ q N G) {H : Set (Finset V)} {k T L D : ℕ}
    {η ε p : ℝ} (hrank : RankLE H k) (hN : NoCover H T) (hb : 0 < b) (hbL : b * L ≤ T)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpk : p * k * (1 + 6 * η) ≤ T)
    (hη : 0 < η) (hη1 : η ≤ 1 / 20) (hε : 0 ≤ ε)
    (hHD : (∑ i ∈ range r, (D.choose i : ℝ)) * ε ≤ η)
    (hcore : ∀ P ∈ small N r, ∃ X : Finset V, (X.card : ℝ) ≤ ε * T ∧
      Adm (avoid H (Y G P)) k X (Wc W G P) ε) :
    expect p N (fun M => if (1 - η) * T < (load G (sel M) : ℝ) ∧ (sel M).card ≤ D ∧
        dup W r δ q N G M ≤ η * k then 1 else 0) ≤ Real.exp (-(η ^ 2 * L)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - η) * T := ⟨_, rfl⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hex := exposure (N := N) hp hp1 η (weight G b t)
    (fun v M => by
      unfold weight
      split_ifs
      · exact le_min (by positivity) zero_le_one
      · exact le_rfl)
    (fun v M => by
      unfold weight
      split_ifs
      · exact min_le_right _ _
      · exact zero_le_one)
    (weight_dep G b t)
  have hpoint : ∀ M ⊆ N, (if (1 - η) * T < (load G (sel M) : ℝ) ∧ (sel M).card ≤ D ∧
        dup W r δ q N G M ≤ η * k then (1 : ℝ) else 0)
      ≤ Real.exp (-(η ^ 2 * L)) * Real.exp (∑ v ∈ N, (η * weight G b t v M *
        (if v ∈ M then 1 else 0) - p * (Real.exp η - 1) * weight G b t v M)) := by
    intro M hM
    split_ifs with hE
    swap
    · positivity
    obtain ⟨hbad, hD, hdup⟩ := hE
    rw [← ht] at hbad
    rw [← Real.exp_add, Real.one_le_exp_iff]
    obtain ⟨S, hS⟩ : ∃ S, S = sel M := ⟨_, rfl⟩
    rw [← hS] at hbad hD
    have hSN : S ⊆ N := fun v hv => hM (mem_sel.1 (hS ▸ hv)).1
    have hSpred : ∀ v ∈ S, pred v ⊆ S := by
      intro v hv a ha
      rw [hS, mem_sel] at hv ⊢
      have haM := hv.2 ha
      exact ⟨haM, (hT.pred_closed v (hM hv.1) a ha).trans hv.2⟩
    have ht0 : 0 ≤ t := by
      rw [ht]; exact mul_nonneg (by linarith) (Nat.cast_nonneg T)
    -- the first crossing
    set C := S.filter fun v => t < (load G (S.filter fun u => u ≤ v) : ℝ) with hC
    have hCne : C.Nonempty := by
      have hSne : S.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h0
        rw [h0, load, sum_empty, Nat.cast_zero] at hbad
        linarith
      refine ⟨S.max' hSne, mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
      rwa [filter_true_of_mem fun u hu => le_max' S u hu]
    set v0 := C.min' hCne with hv0
    have hv0C : v0 ∈ C := min'_mem _ _
    rw [hC, mem_filter] at hv0C
    obtain ⟨hv0S, hv0load⟩ := hv0C
    have hbefore : (load G (S.filter fun u => u < v0) : ℝ) ≤ t := by
      rcases (S.filter fun u => u < v0).eq_empty_or_nonempty with h0 | h0
      · rw [h0, load, sum_empty, Nat.cast_zero]; exact ht0
      set w := (S.filter fun u => u < v0).max' h0 with hw
      have hwm := mem_filter.1 (max'_mem _ h0)
      rw [← hw] at hwm
      have e : (S.filter fun u => u < v0) = S.filter fun u => u ≤ w := by
        refine filter_congr fun u hu => ?_
        constructor
        · intro h
          exact le_max' _ _ (mem_filter.2 ⟨hu, h⟩)
        · intro h
          exact lt_of_le_of_lt h hwm.2
      rw [e]
      by_contra h
      rw [not_le] at h
      have : v0 ≤ w := min'_le _ _ (mem_filter.2 ⟨hwm.1, h⟩)
      omega
    have hweq : ∀ v ∈ N, pred v ⊆ M → v ≤ v0 → weight G b t v M = ((G v).card : ℝ) / b := by
      intro v hv hvM hvv
      have hload : (load G ((sel M).filter fun u => u < v) : ℝ) ≤ t := by
        refine le_trans (Nat.cast_le.2 ?_) hbefore
        refine sum_le_sum_of_subset fun u hu => ?_
        rw [mem_filter, ← hS] at hu
        exact mem_filter.2 ⟨hu.1, lt_of_lt_of_le hu.2 hvv⟩
      unfold weight
      rw [ite_eq_left ⟨hvM, hload⟩, min_eq_left]
      rw [div_le_one hbR]
      exact_mod_cast hT.card_le v hv
    have hwzero : ∀ v, v0 < v → weight G b t v M = 0 := by
      intro v hv
      unfold weight
      refine ite_eq_right fun h => ?_
      have h1 : load G (S.filter fun u => u ≤ v0) ≤ load G ((sel M).filter fun u => u < v) := by
        refine sum_le_sum_of_subset fun u hu => ?_
        rw [mem_filter] at hu ⊢
        rw [← hS]
        exact ⟨hu.1, lt_of_le_of_lt hu.2 hv⟩
      have h2 : (load G (S.filter fun u => u ≤ v0) : ℝ)
          ≤ (load G ((sel M).filter fun u => u < v) : ℝ) := Nat.cast_le.2 h1
      linarith [h.2]
    set Elig := N.filter fun v => v ≤ v0 ∧ pred v ⊆ M with hElig
    have hsumw : ∑ v ∈ N, weight G b t v M = (∑ v ∈ Elig, ((G v).card : ℝ)) / b := by
      rw [sum_div, hElig, sum_filter]
      refine sum_congr rfl fun v hv => ?_
      split_ifs with h
      · exact hweq v hv h.2 h.1
      · by_cases hvv : v ≤ v0
        · unfold weight
          exact ite_eq_right fun h' => h ⟨hvv, h'.1⟩
        · exact hwzero v (by omega)
    have hsumI : (∑ v ∈ N, weight G b t v M * (if v ∈ M then 1 else 0))
        = (load G (S.filter fun u => u ≤ v0) : ℝ) / b := by
      have e : (S.filter fun u => u ≤ v0) = N.filter fun v => (v ∈ M ∧ pred v ⊆ M) ∧ v ≤ v0 := by
        ext v
        rw [mem_filter, mem_filter, hS, mem_sel]
        exact ⟨fun h => ⟨hM h.1.1, h⟩, fun h => h.2⟩
      rw [e, load, Nat.cast_sum, sum_div, sum_filter]
      refine sum_congr rfl fun v hv => ?_
      by_cases hvM : v ∈ M
      · rw [ite_eq_left hvM, mul_one]
        by_cases hvv : v ≤ v0
        · by_cases hp' : pred v ⊆ M
          · rw [ite_eq_left ⟨⟨hvM, hp'⟩, hvv⟩, hweq v hv hp' hvv]
          · rw [ite_eq_right fun h => hp' h.1.2]
            unfold weight
            exact ite_eq_right fun h' => hp' h'.1
        · rw [ite_eq_right fun h => hvv h.2, hwzero v (by omega)]
      · rw [ite_eq_right hvM, mul_zero, ite_eq_right fun h => hvM h.1.1]
    -- the eligible weight
    have hElig_le : ∑ v ∈ Elig, ((G v).card : ℝ) ≤ (1 + 2 * η) * k := by
      set Ps := Elig.image pred with hPs
      have hPsub : ∀ P ∈ Ps, P ⊆ S.filter (fun u => u < v0) ∧ Closed P ∧ P.card < r ∧
          P ∈ small N r ∧ P ⊆ M := by
        intro P hP
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hP
        rw [hElig, mem_filter] at hv
        obtain ⟨hvN, hvv, hvM⟩ := hv
        have hc := hT.pred_closed v hvN
        refine ⟨fun a ha => ?_, hc, hT.pred_card v hvN,
          mem_small.2 ⟨hT.pred_sub v hvN, hc, hT.pred_card v hvN⟩, hvM⟩
        refine mem_filter.2 ⟨?_, lt_of_lt_of_le (lt_of_mem_pred ha) hvv⟩
        rw [hS, mem_sel]
        exact ⟨hvM ha, (hc a ha).trans hvM⟩
      have hPscard : (Ps.card : ℝ) ≤ ∑ i ∈ range r, (D.choose i : ℝ) := by
        have h1 : Ps ⊆ (range r).biUnion fun i => S.powersetCard i := by
          intro P hP
          obtain ⟨h1, -, h2, -⟩ := hPsub P hP
          exact mem_biUnion.2 ⟨P.card, mem_range.2 h2,
            mem_powersetCard.2 ⟨h1.trans (filter_subset _ _), rfl⟩⟩
        have h2 : Ps.card ≤ ∑ i ∈ range r, D.choose i := by
          refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
          rw [card_powersetCard]
          exact Nat.choose_le_choose i hD
        exact_mod_cast h2
      have hX : ∀ P ∈ Ps, ∃ X : Finset V, (X.card : ℝ) ≤ ε * T ∧
          Adm (avoid H (Y G P)) k X (Wc W G P) ε := fun P hP => hcore P (hPsub P hP).2.2.2.1
      choose! X hXc hXa using hX
      set Base := (S.filter fun u => u < v0).biUnion G with hBase
      set U0 := Base ∪ Ps.biUnion X with hU0
      have hU0c : (U0.card : ℝ) ≤ T := by
        have h1 : (U0.card : ℝ) ≤ Base.card + (Ps.biUnion X).card := by
          exact_mod_cast card_union_le _ _
        have h2 : (Base.card : ℝ) ≤ t := by
          refine le_trans (Nat.cast_le.2 ?_) hbefore
          exact card_biUnion_le
        have h3 : ((Ps.biUnion X).card : ℝ) ≤ ∑ P ∈ Ps, ((X P).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h4 := h3.trans (sum_le_sum hXc)
        rw [sum_const, nsmul_eq_mul] at h4
        have h5 := mul_le_mul_of_nonneg_right hPscard
          (show 0 ≤ ε * (T : ℝ) from mul_nonneg hε (Nat.cast_nonneg T))
        have h6 := mul_le_mul_of_nonneg_right hHD (Nat.cast_nonneg (α := ℝ) T)
        rw [mul_assoc] at h6
        rw [ht] at h2
        linarith
      obtain ⟨E0, hE0, hE0d⟩ := hN U0 hU0c
      have hmiss : ∀ P ∈ Ps, ((Wc W G P \ E0).card : ℝ) ≤ ε * k := by
        intro P hP
        have h1 : Y G P ⊆ Base := biUnion_subset_biUnion_of_subset_left G (hPsub P hP).1
        refine hXa P hP E0 ⟨hE0, hE0d.mono_right (h1.trans subset_union_left)⟩
          (hE0d.mono_right (Subset.trans ?_ subset_union_right))
        exact subset_biUnion_of_mem X hP
      have hunion : ((Ps.biUnion (Ut W δ q N G)).card : ℝ) ≤ (1 + η) * k := by
        have h1 : Ps.biUnion (Ut W δ q N G) ⊆ E0 ∪ Ps.biUnion fun P => Wc W G P \ E0 := by
          intro x hx
          obtain ⟨P, hP, hx⟩ := mem_biUnion.1 hx
          by_cases hxE : x ∈ E0
          · exact mem_union_left _ hxE
          refine mem_union_right _ (mem_biUnion.2 ⟨P, hP, mem_sdiff.2 ⟨?_, hxE⟩⟩)
          exact (mem_sdiff.1 (mem_sdiff.1 hx).1).1
        have h2 : ((Ps.biUnion (Ut W δ q N G)).card : ℝ)
            ≤ E0.card + (Ps.biUnion fun P => Wc W G P \ E0).card := by
          exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
        have h3 : (E0.card : ℝ) ≤ k := by exact_mod_cast hrank E0 hE0
        have h4 : ((Ps.biUnion fun P => Wc W G P \ E0).card : ℝ)
            ≤ ∑ P ∈ Ps, ((Wc W G P \ E0).card : ℝ) := by exact_mod_cast card_biUnion_le
        have h5 := h4.trans (sum_le_sum hmiss)
        rw [sum_const, nsmul_eq_mul] at h5
        have h6 := mul_le_mul_of_nonneg_right hPscard
          (show 0 ≤ ε * (k : ℝ) from mul_nonneg hε (Nat.cast_nonneg k))
        have h7 := mul_le_mul_of_nonneg_right hHD (Nat.cast_nonneg (α := ℝ) k)
        rw [mul_assoc] at h7
        linarith
      have hsplit : ∑ v ∈ Elig, (G v).card ≤ ∑ P ∈ Ps, (Ut W δ q N G P).card := by
        rw [← sum_fiberwise_of_maps_to (s := Elig) (t := Ps) (g := pred)
          fun v hv => mem_image_of_mem _ hv]
        refine sum_le_sum fun P _ => ?_
        rw [← card_biUnion]
        · refine card_le_card fun x hx => ?_
          obtain ⟨v, hv, hx⟩ := mem_biUnion.1 hx
          rw [mem_filter, hElig, mem_filter] at hv
          exact hv.2 ▸ hT.sub_pool v hv.1.1 hx
        · intro v hv w hw hvw
          rw [mem_coe, mem_filter, hElig, mem_filter] at hv hw
          exact hT.disj v hv.1.1 w hw.1.1 (hv.2.trans hw.2.symm) hvw
      have hover : (∑ P ∈ Ps, ∑ Q ∈ Ps,
            if P = Q then 0 else (Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ)
          ≤ dup W r δ q N G M := by
        have hsub : Ps ⊆ small N r := fun P hP => (hPsub P hP).2.2.2.1
        unfold dup
        refine le_trans (sum_le_sum fun P hP => ?_)
          (sum_le_sum_of_subset_of_nonneg hsub fun P _ _ => sum_nonneg fun _ _ => by
            split_ifs <;> positivity)
        refine le_trans (sum_le_sum fun Q hQ => ?_)
          (sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => by split_ifs <;> positivity)
        split_ifs with h1 h2 h2
        · positivity
        · positivity
        · exact le_rfl
        -- comparable distinct ideals have disjoint pools
        have hcmp : ∀ A B : Finset ℕ, A ∈ Ps → A ⊆ B → A ≠ B →
            Disjoint (Ut W δ q N G A) (Ut W δ q N G B) := by
          intro A B hA hAB hne
          refine disjoint_left.2 fun x hxA hxB => ?_
          have h3 := (mem_sdiff.1 (mem_sdiff.1 hxA).1).1
          exact (mem_sdiff.1 (mem_sdiff.1 hxB).1).2
            (mem_biUnion.2 ⟨A, mem_below.2 ⟨hAB, (hPsub A hA).2.1, hne⟩, h3⟩)
        have hPQM : P ∪ Q ⊆ M := union_subset (hPsub P hP).2.2.2.2 (hPsub Q hQ).2.2.2.2
        have hcomp : P ⊆ Q ∨ Q ⊆ P := by
          by_contra h
          rw [not_or] at h
          exact h2 ⟨hPQM, h.1, h.2⟩
        have hd : Disjoint (Ut W δ q N G P) (Ut W δ q N G Q) := by
          rcases hcomp with h | h
          · exact hcmp P Q hP h h1
          · exact (hcmp Q P hQ h (Ne.symm h1)).symm
        rw [disjoint_iff_inter_eq_empty.1 hd, card_empty, Nat.cast_zero]
      have h1 : ∑ v ∈ Elig, ((G v).card : ℝ) ≤ ∑ P ∈ Ps, ((Ut W δ q N G P).card : ℝ) := by
        exact_mod_cast hsplit
      have h2 : ∑ P ∈ Ps, ((Ut W δ q N G P).card : ℝ)
          ≤ (Ps.biUnion (Ut W δ q N G)).card + ∑ P ∈ Ps, ∑ Q ∈ Ps,
            (if P = Q then 0 else ((Ut W δ q N G P ∩ Ut W δ q N G Q).card : ℝ)) := by
        have h3 := sum_card_le_card_biUnion Ps (Ut W δ q N G)
        have h4 := Nat.cast_le (α := ℝ).2 h3
        push_cast at h4
        exact h4
      linarith
    -- the exponent
    have hload : t ≤ (load G (S.filter fun u => u ≤ v0) : ℝ) := hv0load.le
    have hsum : ∑ v ∈ N, (η * weight G b t v M * (if v ∈ M then 1 else 0)
          - p * (Real.exp η - 1) * weight G b t v M)
        = η * ((load G (S.filter fun u => u ≤ v0) : ℝ) / b)
          - p * (Real.exp η - 1) * ((∑ v ∈ Elig, ((G v).card : ℝ)) / b) := by
      rw [sum_sub_distrib, ← hsumI, ← hsumw, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun v _ => by ring
    rw [hsum]
    have hexp : 0 ≤ Real.exp η - 1 := by
      have := Real.add_one_le_exp η; linarith
    have h1 : p * (Real.exp η - 1) * (∑ v ∈ Elig, ((G v).card : ℝ)) * (1 + 6 * η)
        ≤ (Real.exp η - 1) * (1 + 2 * η) * T := by
      have h2 := mul_le_mul_of_nonneg_left hElig_le (mul_nonneg hp hexp)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 6 * η by linarith)
      have h4 := mul_le_mul_of_nonneg_left hpk
        (mul_nonneg hexp (show 0 ≤ 1 + 2 * η by linarith))
      refine h3.trans (le_trans (le_of_eq (by ring)) h4)
    have h5 : η ^ 2 * T ≤ η * t - p * (Real.exp η - 1) * (∑ v ∈ Elig, ((G v).card : ℝ)) := by
      have h6 := mul_le_mul_of_nonneg_right (numeric η hη.le hη1) (Nat.cast_nonneg (α := ℝ) T)
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 + 6 * η by linarith)
      rw [ht]
      linarith
    have h7 : η ^ 2 * L ≤ η ^ 2 * T / b := by
      rw [le_div_iff₀ hbR, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
      rw [mul_comm]; exact_mod_cast hbL
    have h8 : η ^ 2 * T / b ≤ η * ((load G (S.filter fun u => u ≤ v0) : ℝ) / b)
        - p * (Real.exp η - 1) * ((∑ v ∈ Elig, ((G v).card : ℝ)) / b) := by
      have h9 := mul_le_mul_of_nonneg_left hload hη.le
      rw [mul_div_assoc', mul_div_assoc', ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hbR.le
    linarith
  refine (expect_mono hp hp1 hpoint).trans ?_
  rw [expect_mul]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) hex

end LocalTransversalAsymptotics
