import Conjectures.PropertyBProb
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup

/-!
# Deletion and bounded adaptive exposure

The first two steps of the internal codegree theorem for hypergraphs without a
proper two-coloring.
-/

namespace PropertyB

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of `J` containing `T`. -/
def deg (J : Finset (Finset V)) (T : Finset V) : ℕ := (J.filter fun e => T ⊆ e).card

/-- `l` is an ordered list of `k` vertices of `e` all of whose prefix subsets have the
required degrees in `J`. -/
def GoodList (lam : ℕ → ℕ → ℝ) (k : ℕ) (J : Finset (Finset V)) (e : Finset V)
    (l : List V) : Prop :=
  l.Nodup ∧ l.length = k ∧ (∀ v ∈ l, v ∈ e) ∧
    ∀ j t : ℕ, 1 ≤ t → t ≤ j → j ≤ k → ∀ T ⊆ (l.take j).toFinset, T.card = t →
      lam j t ≤ (deg J T : ℝ)

/-- Deleting edges without a good list, recording a small witness for each deletion. -/
theorem deletion (lam : ℕ → ℕ → ℝ) (hlam : ∀ j t, 0 ≤ lam j t) (k : ℕ)
    (F : Finset (Finset V)) :
    ∃ J ⊆ F, (∀ e ∈ J, ∃ l, GoodList lam k J e l) ∧
      ∃ B : ℕ → Finset V → Finset (Finset V),
        (∀ j T, ∀ e ∈ B j T, e ∈ F ∧ T ⊆ e) ∧
        (∀ j T, ((B j T).card : ℝ) ≤ lam j T.card) ∧
        (∀ e ∈ F, e ∉ J → ∀ l : List V, l.Nodup → l.length = k → (∀ v ∈ l, v ∈ e) →
          ∃ j t : ℕ, ∃ T : Finset V, 1 ≤ t ∧ t ≤ j ∧ j ≤ k ∧ T ⊆ (l.take j).toFinset ∧
            T.card = t ∧ e ∈ B j T) := by
  induction F using Finset.strongInduction with
  | H F ih =>
  by_cases hgood : ∀ e ∈ F, ∃ l, GoodList lam k F e l
  · refine ⟨F, Subset.rfl, hgood, fun _ _ => ∅, by simp, by simp [hlam], ?_⟩
    exact fun e he hne => absurd he hne
  push Not at hgood
  obtain ⟨e0, he0, hbad⟩ := hgood
  obtain ⟨J, hJ, hJgood, B, hB1, hB2, hB3⟩ := ih (F.erase e0) (erase_ssubset he0)
  refine ⟨J, hJ.trans (erase_subset _ _), hJgood,
    fun j T => if (deg F T : ℝ) < lam j T.card ∧ T ⊆ e0 then insert e0 (B j T) else B j T,
    ?_, ?_, ?_⟩
  · intro j T e he
    dsimp only at he
    split_ifs at he with h
    · rcases mem_insert.1 he with rfl | he
      · exact ⟨he0, h.2⟩
      · exact ⟨mem_of_mem_erase (hB1 j T e he).1, (hB1 j T e he).2⟩
    · exact ⟨mem_of_mem_erase (hB1 j T e he).1, (hB1 j T e he).2⟩
  · intro j T
    dsimp only
    split_ifs with h
    · have hsub : insert e0 (B j T) ⊆ F.filter fun e => T ⊆ e := by
        intro e he
        rcases mem_insert.1 he with rfl | he
        · exact mem_filter.2 ⟨he0, h.2⟩
        · exact mem_filter.2 ⟨mem_of_mem_erase (hB1 j T e he).1, (hB1 j T e he).2⟩
      exact le_trans (by exact_mod_cast card_le_card hsub) h.1.le
    · exact hB2 j T
  · intro e he hne l hl1 hl2 hl3
    by_cases hee : e = e0
    · subst hee
      have := hbad l
      unfold GoodList at this
      push Not at this
      obtain ⟨j, t, h1, h2, h3, T, h4, h5, h6⟩ := this hl1 hl2 hl3
      have hTe : T ⊆ e := fun v hv =>
        hl3 v (List.mem_of_mem_take (List.mem_toFinset.1 (h4 hv)))
      refine ⟨j, t, T, h1, h2, h3, h4, h5, ?_⟩
      dsimp only
      rw [ite_eq_left ⟨by rwa [h5], hTe⟩]
      exact mem_insert_self _ _
    · obtain ⟨j, t, T, h1, h2, h3, h4, h5, h6⟩ :=
        hB3 e (mem_erase.2 ⟨hee, he⟩) hne l hl1 hl2 hl3
      refine ⟨j, t, T, h1, h2, h3, h4, h5, ?_⟩
      dsimp only
      split_ifs
      · exact mem_insert_of_mem h6
      · exact h6

/-! ## Signed copies and their conditional weights -/

/-- The conditional probability that the edge `e` gets constant colour `b`, after the
colours of `S` have been exposed. -/
noncomputable def wgt (S : Finset V) (c : V → Bool) (e : Finset V) (b : Bool) : ℝ :=
  if ∀ u ∈ e ∩ S, c u = b then (1 / 2) ^ (e \ S).card else 0

lemma wgt_nonneg (S : Finset V) (c : V → Bool) (e : Finset V) (b : Bool) :
    0 ≤ wgt S c e b := by unfold wgt; split_ifs <;> positivity

lemma wgt_congr {S : Finset V} {c c' : V → Bool} (h : ∀ v ∈ S, c' v = c v)
    (e : Finset V) (b : Bool) : wgt S c' e b = wgt S c e b := by
  unfold wgt
  exact if_congr (forall₂_congr fun u hu => by rw [h u (mem_inter.1 hu).2]) rfl rfl

/-- The load of the long copies at an unexposed vertex. -/
noncomputable def load (H : Finset (Finset V)) (k : ℕ) (S : Finset V) (c : V → Bool)
    (v : V) : ℝ :=
  ∑ e ∈ H, ∑ b : Bool, if (e ∩ S).card < k ∧ v ∈ e ∧ v ∉ S then wgt S c e b else 0

lemma load_nonneg (H : Finset (Finset V)) (k : ℕ) (S : Finset V) (c : V → Bool) (v : V) :
    0 ≤ load H k S c v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    exacts [wgt_nonneg _ _ _ _, le_rfl]

lemma load_congr (H : Finset (Finset V)) (k : ℕ) {S : Finset V} {c c' : V → Bool}
    (h : ∀ v ∈ S, c' v = c v) (v : V) : load H k S c' v = load H k S c v := by
  unfold load
  simp only [wgt_congr h]

/-- The next vertex to reveal: one with load above `τ`, by a fixed rule. -/
noncomputable def pick (H : Finset (Finset V)) (k : ℕ) (τ : ℝ) (l : List V)
    (c : V → Bool) : Option V :=
  (univ.filter fun v => v ∉ l.toFinset ∧ τ < load H k l.toFinset c v).toList.head?

lemma pick_spec {H : Finset (Finset V)} {k : ℕ} {τ : ℝ} {l : List V} {c : V → Bool} {v : V}
    (h : pick H k τ l c = some v) : v ∉ l ∧ τ < load H k l.toFinset c v := by
  have := Finset.mem_toList.1 (List.mem_of_mem_head? h)
  simpa using (mem_filter.1 this).2

lemma pick_eq_none {H : Finset (Finset V)} {k : ℕ} {τ : ℝ} {l : List V} {c : V → Bool}
    (h : pick H k τ l c = none) {v : V} (hv : v ∉ l) : load H k l.toFinset c v ≤ τ := by
  by_contra hc
  rw [pick, List.head?_eq_none_iff, Finset.toList_eq_nil] at h
  have : v ∈ (univ.filter fun v => v ∉ l.toFinset ∧ τ < load H k l.toFinset c v) :=
    mem_filter.2 ⟨mem_univ _, by simpa using hv, not_le.1 hc⟩
  rw [h] at this
  simp at this

lemma pick_congr (H : Finset (Finset V)) (k : ℕ) (τ : ℝ) {l : List V} {c c' : V → Bool}
    (h : ∀ v ∈ l, c' v = c v) : pick H k τ l c' = pick H k τ l c := by
  unfold pick
  simp only [load_congr H k (show ∀ v ∈ l.toFinset, c' v = c v from
    fun v hv => h v (List.mem_toFinset.1 hv))]

/-- The list of revealed vertices after `m` steps. -/
noncomputable def seq (H : Finset (Finset V)) (k : ℕ) (τ : ℝ) (c : V → Bool) :
    ℕ → List V
  | 0 => []
  | m + 1 => seq H k τ c m ++ (pick H k τ (seq H k τ c m) c).toList

variable (H : Finset (Finset V)) (k : ℕ) (τ : ℝ)

lemma seq_nodup (c : V → Bool) (m : ℕ) : (seq H k τ c m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [seq]
    cases h : pick H k τ (seq H k τ c m) c with
    | none => simpa using ih
    | some v =>
      rw [Option.toList_some, List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      exact (pick_spec h).1 (hb ▸ hab ▸ ha)

lemma seq_prefix (c : V → Bool) {m m' : ℕ} (h : m ≤ m') :
    seq H k τ c m <+: seq H k τ c m' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (by rw [seq]; exact List.prefix_append _ _)

lemma seq_length_le (c : V → Bool) (m : ℕ) : (seq H k τ c m).length ≤ m := by
  induction m with
  | zero => simp [seq]
  | succ m ih =>
    rw [seq, List.length_append]
    have : (pick H k τ (seq H k τ c m) c).toList.length ≤ 1 := by
      cases pick H k τ (seq H k τ c m) c <;> simp
    omega

/-- A short sequence has stopped. -/
lemma seq_stopped (c : V → Bool) {m : ℕ} (h : (seq H k τ c m).length < m) :
    pick H k τ (seq H k τ c m) c = none ∧ ∀ m', m ≤ m' → seq H k τ c m' = seq H k τ c m := by
  have key : ∀ m, (seq H k τ c m).length < m → pick H k τ (seq H k τ c m) c = none := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      cases hp : pick H k τ (seq H k τ c m) c with
      | none =>
        have e : seq H k τ c (m + 1) = seq H k τ c m := by simp [seq, hp]
        rw [e, hp]
      | some v =>
        have e : seq H k τ c (m + 1) = seq H k τ c m ++ [v] := by simp [seq, hp]
        rw [e, List.length_append, List.length_singleton] at h
        rw [ih (by omega)] at hp
        exact absurd hp (by simp)
  refine ⟨key m h, fun m' hm' => ?_⟩
  induction hm' with
  | refl => rfl
  | step _ ih => rw [seq, ih, key m h]; simp

lemma seq_congr {c c' : V → Bool} (m : ℕ) (h : ∀ v ∈ seq H k τ c m, c' v = c v) :
    seq H k τ c' m = seq H k τ c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' : ∀ v ∈ seq H k τ c m, c' v = c v := fun v hv =>
      h v ((seq_prefix H k τ c (Nat.le_succ m)).subset hv)
    rw [seq, seq, ih h', pick_congr H k τ h']

/-- The exposed set after `m` steps. -/
noncomputable def exposed (c : V → Bool) (m : ℕ) : Finset V := (seq H k τ c m).toFinset

lemma exposed_mono (c : V → Bool) {m m' : ℕ} (h : m ≤ m') :
    exposed H k τ c m ⊆ exposed H k τ c m' := fun _ hv =>
  List.mem_toFinset.2 ((seq_prefix H k τ c h).subset (List.mem_toFinset.1 hv))

lemma seq_congr' {c c' : V → Bool} (m : ℕ) (h : ∀ v ∈ exposed H k τ c m, c' v = c v) :
    seq H k τ c' m = seq H k τ c m :=
  seq_congr H k τ m fun v hv => h v (List.mem_toFinset.2 hv)

lemma exposed_congr {c c' : V → Bool} (m : ℕ) (h : ∀ v ∈ exposed H k τ c m, c' v = c v) :
    exposed H k τ c' m = exposed H k τ c m := by
  unfold exposed at h ⊢
  rw [seq_congr' H k τ m h]

/-! ## The martingale identity -/

/-- Fair independent colours. -/
noncomputable def fair : V → Bool → ℝ := fun _ _ => 1 / 2

omit [Fintype V] [DecidableEq V] in
lemma isProb_fair : IsProb (fair (V := V)) :=
  ⟨fun _ _ => by norm_num [fair], fun _ => by norm_num [fair]⟩

/-- The indicator that `e` has constant colour `b`. -/
noncomputable def mono (e : Finset V) (b : Bool) (c : V → Bool) : ℝ :=
  if ∀ u ∈ e, c u = b then 1 else 0

lemma Ex_fair_box (U : Finset V) (b : Bool) :
    Ex fair (fun c : V → Bool => if ∀ u ∈ U, c u = b then 1 else 0) = (1 / 2) ^ U.card := by
  have h := Pr_box (isProb_fair (V := V)) U (fun _ => {b})
  have e : Pr fair {c : V → Bool | ∀ v ∈ U, c v ∈ ({b} : Finset Bool)} =
      Ex fair (fun c : V → Bool => if ∀ u ∈ U, c u = b then 1 else 0) := by
    unfold Pr
    congr 1
    funext c
    have hiff : c ∈ {c : V → Bool | ∀ v ∈ U, c v ∈ ({b} : Finset Bool)} ↔ ∀ u ∈ U, c u = b :=
      forall₂_congr fun _ _ => mem_singleton
    by_cases h : ∀ u ∈ U, c u = b
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  rw [← e, h]
  simp [fair]

/-- Optional stopping for the conditional weight of a signed copy. -/
theorem martingale (σ : (V → Bool) → Finset V)
    (hσ : ∀ c c' : V → Bool, (∀ v ∈ σ c, c' v = c v) → σ c' = σ c)
    (Φ : (V → Bool) → ℝ) (hΦ : ∀ c c' : V → Bool, (∀ v ∈ σ c, c' v = c v) → Φ c' = Φ c)
    (e : Finset V) (b : Bool) :
    Ex fair (fun c => Φ c * mono e b c) = Ex fair (fun c => Φ c * wgt (σ c) c e b) := by
  let mix : (V → Bool) → (V → Bool) → (V → Bool) := fun c d v => if v ∈ σ c then c v else d v
  have agree : ∀ c d, ∀ v ∈ σ c, mix c d v = c v := fun c d v hv => ite_eq_left hv
  have hs : ∀ c d, σ (mix c d) = σ c := fun c d => hσ _ _ (agree c d)
  have inner : ∀ c, Ex fair (fun d => mono e b (mix c d)) = wgt (σ c) c e b := by
    intro c
    unfold wgt
    split_ifs with h
    · rw [← Ex_fair_box (e \ σ c) b]
      congr 1
      funext d
      refine if_congr ⟨fun hh u hu => ?_, fun hh u hu => ?_⟩ rfl rfl
      · have := hh u (mem_sdiff.1 hu).1
        simpa [mix, (mem_sdiff.1 hu).2] using this
      · by_cases hus : u ∈ σ c
        · simpa [mix, hus] using h u (mem_inter.2 ⟨hu, hus⟩)
        · simpa [mix, hus] using hh u (mem_sdiff.2 ⟨hu, hus⟩)
    · rw [show (fun d => mono e b (mix c d)) = fun _ => (0 : ℝ) from funext fun d => ?_]
      · simp [Ex]
      refine ite_eq_right fun hh => h fun u hu => ?_
      rw [← agree c d u (mem_inter.1 hu).2]
      exact hh u (mem_inter.1 hu).1
  let sw : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) := fun p =>
    (mix p.1 p.2, fun v => if v ∈ σ p.1 then p.2 v else p.1 v)
  have inv : Function.Involutive sw := by
    intro p
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
    · by_cases hv : v ∈ σ p.1 <;> simp [sw, mix, hs, hv]
  have hwt : ∀ c : V → Bool, wt fair c = (1 / 2) ^ Fintype.card V := by
    intro c
    simp [wt, fair]
  have swap : ∑ p : (V → Bool) × (V → Bool), Φ p.1 * mono e b p.1 =
      ∑ p : (V → Bool) × (V → Bool), Φ p.1 * mono e b (mix p.1 p.2) := by
    refine (Fintype.sum_bijective sw inv.bijective _ _ fun p => ?_).symm
    change _ = Φ (mix p.1 p.2) * _
    rw [hΦ p.1 (mix p.1 p.2) (agree p.1 p.2)]
  have lhs : Ex fair (fun c => Φ c * mono e b c) =
      (1 / 2) ^ Fintype.card V * (1 / 2) ^ Fintype.card V *
        ∑ p : (V → Bool) × (V → Bool), Φ p.1 * mono e b p.1 := by
    have : Ex fair (fun c => Φ c * mono e b c) =
        Ex fair (fun c => Ex fair (fun _ : V → Bool => Φ c * mono e b c)) := by
      simp only [Ex_const (isProb_fair (V := V))]
    rw [this, Fintype.sum_prod_type]
    simp only [Ex, hwt, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have rhs : Ex fair (fun c => Φ c * wgt (σ c) c e b) =
      (1 / 2) ^ Fintype.card V * (1 / 2) ^ Fintype.card V *
        ∑ p : (V → Bool) × (V → Bool), Φ p.1 * mono e b (mix p.1 p.2) := by
    simp only [← inner, ← Ex_const_mul]
    rw [Fintype.sum_prod_type]
    simp only [Ex, hwt, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs, swap]

lemma Ex_wgt (σ : (V → Bool) → Finset V)
    (hσ : ∀ c c' : V → Bool, (∀ v ∈ σ c, c' v = c v) → σ c' = σ c) (e : Finset V) (b : Bool) :
    Ex fair (fun c => wgt (σ c) c e b) = (1 / 2) ^ e.card := by
  have h := martingale σ hσ (fun _ => 1) (fun _ _ _ => rfl) e b
  simp only [one_mul] at h
  rw [← h]
  exact Ex_fair_box e b

end PropertyB
