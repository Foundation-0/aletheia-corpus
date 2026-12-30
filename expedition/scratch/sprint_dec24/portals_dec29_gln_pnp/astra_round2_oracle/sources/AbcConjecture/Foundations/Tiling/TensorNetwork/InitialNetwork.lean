module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.EntryValues
public import AbcConjecture.Foundations.Tiling.TensorNetwork.TelescopingCommunicationCost

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : CapData B} (t : Tables D Z W) (T : Fam B Z W V X) (T₀ : Fam B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev ListLetters : Type := W₀ × (Z₀ → t.Lb) × Option Z₀

def guess (D : CapData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def list (b : B) : Finset (ListLetters Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def listed : (∀ p, legs (fun v => X v × X₀ v) (fun _ : D.A => ListLetters Z₀ W₀ t) p) → ℚ :=
  ((T.kr T₀).withList D.node (list Z₀ W₀ t)).close (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * ind (z.1.2 ∈ s b) * ind (z.2.2.2 = guess D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev ListedClosingHiddenVars : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.Lb)

def letter (h : ListedClosingHiddenVars Z₀ W₀ X X₀ t) (b : B) : ListLetters Z₀ W₀ t := (h.1.2.2 b, h.2 b, guess D b (h.1.2.1 b))

def wt₀ (h : ListedClosingHiddenVars Z₀ W₀ X X₀ t) : ℚ :=
  ind (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    closeBy t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def listedClosingLocalFactor : ∀ p, ListedClosingHiddenVars Z₀ W₀ X X₀ t → legs (fun v => X v × X₀ v) (fun _ : Q D => ListLetters Z₀ W₀ t) p → ℚ
  | .inl v, h, x => ind (x = h.1.1 v)
  | .inr q, h, x => ind (q.isLeft → x = letter t h (nd D q))

def partyVertexLetters {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    legs Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → legs Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem withList_apply {A M : Type} (node : A → B) (Mb : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, legs X (fun _ : A => M) p) : T.withList node Mb z w x =
      ind ((∀ b, (z b).2 ∈ Mb b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [Fam.withList, ind, ite_mul, one_mul, zero_mul]
  congr

theorem hs_listedClosingLocalFactor (x : ∀ p, legs (fun v => X v × X₀ v) (fun _ : Q D => ListLetters Z₀ W₀ t) p) :
    hs (wt₀ t T T₀ s) (listedClosingLocalFactor t) x = listed t T T₀ s fun p => partyVertexLetters p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.Lb) × (B → Z) → B → (Z × Z₀) × ListLetters Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, guess D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [listed, Fam.close, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [hs, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun zw _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (zw.2 b, l b, guess D b (zw.1 b)) ∈ list Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [list, guess, hb]
      simp only [wt₀, closeBy, Fam.close, Fintype.prod_sum_type, listedClosingLocalFactor, prod_ind, e, withList_apply, Fam.kr, kr,
        partyVertexLetters, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = letter t ((fun v => x (.inl v), zw), l) (nd D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [ind_congr key]
      simp only [letter, nd, Sum.elim_inl, implies_true, ind_true]
      ring
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (ind_neg hv.symm))
  · have : ∃ b, (z b).2.2.2 ≠ guess D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [ind_neg hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem card_list {b : B} (hb : ¬D.pt b = true) : Real.log (list Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.Lb) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.Lb) := by
    have := Real.log_natCast_nonneg (Fintype.card t.Lb)
    positivity
  simp only [list, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def listLetterOf {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, legs Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def listedClosingLocalFactorUnfolded (p : V ⊕ Q D) (h : ListedClosingHiddenVars Z₀ W₀ X X₀ t)
    (x : legs (fun v => X v × X₀ v) (fun _ : Q D => ListLetters Z₀ W₀ t) p) : ℚ :=
  listedClosingLocalFactor t p h x * ind (∀ b, p ∈ atQ V (fun q => nd D q = b) → listLetterOf p x = some (letter t h b))

def pairs (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.Dm) → ℚ :=
  net (fun _ : D.J => Z₀ → t.Dm) fun j => atQ V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def deal : Hid Z₀ W₀ X X₀ t ≃ ListedClosingHiddenVars Z₀ W₀ X X₀ t × (D.J → Z₀ → t.Dm) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem networkTensor_empty_res : Res (networkTensor t T T₀ s ∅) (kr (hs (wt₀ t T T₀ s) (listedClosingLocalFactorUnfolded t)) (pairs t Z₀ V)) := by
  rw [networkTensor, pairs, net, kronecker_hiddenSum]
  refine res_hs (deal t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.subst' (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [networkLocalFactor, listedClosingLocalFactorUnfolded, listedClosingLocalFactor, Sees, deal]
  refine Loc.ofRel (equivalence_prod eq_equivalence (sees_equivalence
      (fun j => atQ V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (letter t (deal t h).1 (nd D q), (deal t h).2))
    (fun (y : ListLetters Z₀ W₀ t × (D.J → Z₀ → t.Dm)) (x : NodeLetters Z₀ W₀ t) => ind (q.isLeft → x.1.2 = y.1.1) *
      ind (Holds ∅ q → some x.1.1 = y.1.2.2) *
        ind (x.2.1 = fun ι => known t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [known, show m j = m' j from hm j (by simp)]
    · simp only [known, show m j = m' j from hm j (by simp)]
  · rw [ind_and, listedClosingLocalFactorUnfolded, listedClosingLocalFactor, ← ind_and]
    congr 1
    refine ind_congr ⟨fun k => Option.some.inj (k.2 _ (inr_mem_atQ.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inr_mem_atQ.1 hb ▸ congrArg some k
  · simp only [networkLocalFactor, gen, slots_neg t (not_acted_empty q)]
    congr 2
    · refine ind_congr (forall_congr' fun hq => ?_)
      have hpt : D.pt (nd D q) = true := (hq.resolve_left (not_acted_empty q)).2
      simp [letter, guess, deal, hpt]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → E2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem vert_nonempty (b : B) : (atQ V fun q : Q D => q.isLeft ∧ nd D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.onto b
  ⟨.inr (.inl a), inr_mem_atQ.2 ⟨rfl, ha⟩⟩

theorem val_base [Fintype W] (hΦ : ListBound F.toPFun (T.kr T₀) y D.node D.pos Φ fun b => HalfPerimeter (D.vert b))
    (h0 : networkTensor t T T₀ s ∅ ≠ 0) : F.val (at' (networkTensor t T T₀ s ∅) (D.actPlace y)) ≤
      Φ + (∑ b, HalfPerimeter (D.vert b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.idle b := by
  have hsub : ∀ b, (atQ V fun q : Q D => q.isLeft ∧ nd D q = b) ⊆ atQ V fun q => nd D q = b :=
    fun b => atQ_mono fun _ h => h.2
  have hread : ∀ b, ∀ u ∈ atQ V fun q : Q D => q.isLeft ∧ nd D q = b, ∀ (h : ListedClosingHiddenVars Z₀ W₀ X X₀ t) x,
      listedClosingLocalFactor t u h x ≠ 0 → listLetterOf u x = some (letter t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_notMem_atQ v)
    · obtain ⟨hq, rfl⟩ := inr_mem_atQ.1 hu
      exact congrArg some (of_ind_ne_zero hx hq)
  have hres := networkTensor_empty_res t T T₀ s
  have h1 : hs (wt₀ t T T₀ s) (listedClosingLocalFactorUnfolded t) ≠ 0 := fun h =>
    hres.ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : listed t T T₀ s ≠ 0 := fun h => hiddenSum_ne_zero_of_indicator (vert_nonempty hD) hsub hread h1
    (funext fun x => by rw [hs_listedClosingLocalFactor, h]; rfl)
  have v1 : F.val (at' (listed t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.le_of_reads (Sum.map id Sum.inl) (hs (wt₀ t T T₀ s) (listedClosingLocalFactor t)) (listed t T T₀ s) (fun _ _ => 1)
    partyVertexLetters (fun x => by rw [hs_listedClosingLocalFactor, prod_const_one, one_mul]) (D.actPlace y)
  rw [show D.actPlace y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, HalfPerimeter (D.vert b) * Real.log (list Z₀ W₀ t b).card ≤ ∑ b, HalfPerimeter (D.vert b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.Lb)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.pt_zero b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (card_list t hb) (firstIntrinsicVolume_nonneg (isBounded_vert b))
  have v4 := tell_hs F (D.actPlace y) (wt₀ t T T₀ s) (fun _ => listLetterOf) (fun b h => some (letter t h b))
    (vert_nonempty hD) hsub hread
  simp only [actPlace_image_atQ, posQ_vert] at v4
  have v5 := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (intrinsicVolume_node_le (r := fun q => nd D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (ListLetters Z₀ W₀ t))))
  have v6 : F.val (at' (pairs t Z₀ V) (D.actPlace y)) =
      Fintype.card Z₀ * ∑ j, D.len j * Real.log (Fintype.card t.Dm) := by
    simp only [pairs, val_net, actPlace_image_atQ, intrinsicVolume_pair_eq_len, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have v7 : F.val (at' (networkTensor t T T₀ s ∅) (D.actPlace y)) ≤ _ := (F.res hres _).trans (F.mul_le ..)
  change F.val (at' (hs (wt₀ t T T₀ s) (listedClosingLocalFactorUnfolded t)) _) ≤ _ at v4
  simp only [← sum_mul] at v3
  simp only [sum_idle_eq_labels_add_pairs, ← sum_mul] at v6 ⊢
  linarith

end AbcFoundations.Tiling.NetworkSteps
