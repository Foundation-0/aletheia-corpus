import Conjectures.PropertyBCompletion
import Mathlib.Data.Nat.Choose.Basic

/-!
# The internal codegree theorem for Property B obstructions

Finite form with ordered prefixes: an `n`-uniform family without a proper
two-colouring has a large subfamily all of whose edges contain an ordered list of
`⌊β n⌋` vertices whose prefix subsets have large degrees inside the subfamily.
-/

namespace PropertyB

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- There is no proper two-colouring of `H`. -/
def NotTwoColorable (H : Finset (Finset V)) : Prop :=
  ∀ c : V → Bool, ∃ e ∈ H, ∃ b : Bool, ∀ v ∈ e, c v = b

/-- The required degree `2^(n-j) / (n^5 (N choose t))`. -/
noncomputable def lamb (n N j t : ℕ) : ℝ := 2 ^ (n - j) / ((n : ℝ) ^ 5 * N.choose t)

lemma lamb_nonneg (n N j t : ℕ) : 0 ≤ lamb n N j t := by unfold lamb; positivity

/-- The exposure cap `n + ⌈8 k R / τ⌉` with `R = 2 |H| 2^(-n)` and
`τ = n^(-a) / (128 √log n)`. -/
noncomputable def cap (β : ℝ) (n h : ℕ) : ℕ :=
  n + ⌈8 * (⌊β * n⌋₊ : ℝ) * (2 * h / 2 ^ n) /
    ((n : ℝ) ^ (-(1 / (2 - β))) / (128 * √(log n)))⌉₊

/-- **Internal codegree theorem**, finite form with ordered prefixes. -/
theorem codegree (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (hn : 512 ≤ n)
    (H : Finset (Finset V)) (huni : ∀ e ∈ H, e.card = n) (hH : NotTwoColorable H) :
    ∃ J ⊆ H, (2 : ℝ) ^ n / (1024 * (n : ℝ) ^ (1 / (2 - β))) ≤ J.card ∧
      ∀ e ∈ J, ∃ l : List V,
        GoodList (lamb n (cap β n H.card)) ⌊β * n⌋₊ J e l := by
  set a : ℝ := 1 / (2 - β) with ha
  set k : ℕ := ⌊β * n⌋₊ with hk
  set τ : ℝ := (n : ℝ) ^ (-a) / (128 * √(log n)) with hτ
  set N : ℕ := cap β n H.card with hN
  have hnR : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : 0 < a := by rw [ha]; exact div_pos one_pos (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have hlog : 0 < log n := log_pos (by linarith)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := (Nat.floor_le (mul_nonneg hβ0.le hn0.le)).trans
      (mul_le_of_le_one_left hn0.le hβ1.le)
    exact_mod_cast this
  have hnN : n ≤ N := Nat.le_add_right _ _
  have hN0 : (0 : ℝ) < N := hn0.trans_le (by exact_mod_cast hnN)
  obtain ⟨J, hJ, hgood, B, hB1, hB2, hB3⟩ :=
    deletion (lamb n N) (lamb_nonneg n N) k H
  refine ⟨J, hJ, ?_, hgood⟩
  by_contra hsmall
  rw [not_le] at hsmall
  -- the exposure
  set σ : ℕ → (V → Bool) → Finset V := fun m c => exposed H k τ c m with hσ
  have hσm : ∀ m c c', (∀ v ∈ σ m c, c' v = c v) → σ m c' = σ m c :=
    fun m c c' h => exposed_congr H k τ m h
  have hfair := isProb_fair (V := V)
  set R : ℝ := 2 * H.card / 2 ^ n with hR
  have hR0 : 0 ≤ R := by positivity
  have hHsum : ∑ _e ∈ H, ∑ _b : Bool, ((1 : ℝ) / 2) ^ n = R := by
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, hR, div_pow, one_pow,
      Nat.cast_ofNat]
    ring
  have hEmono : ∀ e ∈ H, ∀ b, Ex fair (mono e b) = (1 / 2) ^ n := fun e he b => by
    rw [← huni e he]; exact Ex_fair_box e b
  -- (a) the cap is rarely reached
  classical
  let Φ : ℕ → Finset V → V → (V → Bool) → ℝ := fun m e v c =>
    if pick H k τ (seq H k τ c m) c = some v ∧ (e ∩ σ m c).card < k ∧ v ∈ e ∧ v ∉ σ m c
    then 1 else 0
  have hΦ : ∀ m e v c c', (∀ u ∈ σ m c, c' u = c u) → Φ m e v c' = Φ m e v c := by
    intro m e v c c' h
    have h1 := seq_congr' H k τ m h
    simp only [Φ, h1, hσm m c c' h,
      pick_congr H k τ (l := seq H k τ c m) (c := c) (c' := c')
        (fun u hu => h u (List.mem_toFinset.2 hu))]
  let X : (V → Bool) → ℝ := fun c => ∑ m ∈ range N, ∑ e ∈ H, ∑ b : Bool, ∑ v : V,
    Φ m e v c * wgt (σ m c) c e b
  have hcount : ∀ c, ∀ e : Finset V, ∑ m ∈ range N, ∑ v : V, Φ m e v c ≤ (k : ℝ) := by
    intro c e
    have key : ∀ M, ∑ m ∈ range M, ∑ v : V, Φ m e v c ≤
        (min (e ∩ σ M c).card k : ℕ) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ]
        have hmono : (e ∩ σ M c).card ≤ (e ∩ σ (M + 1) c).card :=
          card_le_card (inter_subset_inter Subset.rfl
            (exposed_mono H k τ c (Nat.le_succ M)))
        by_cases h : ∃ v, pick H k τ (seq H k τ c M) c = some v ∧
            (e ∩ σ M c).card < k ∧ v ∈ e ∧ v ∉ σ M c
        · obtain ⟨v, hp, hlt, hve, hvS⟩ := h
          have h1 : ∑ u : V, Φ M e u c = 1 := by
            rw [sum_eq_single v]
            · exact ite_eq_left ⟨hp, hlt, hve, hvS⟩
            · intro u _ hu
              refine ite_eq_right fun hh => hu ?_
              have := hh.1.symm.trans hp
              exact Option.some.inj this
            · simp
          have h2 : (e ∩ σ M c).card + 1 ≤ (e ∩ σ (M + 1) c).card := by
            rw [← card_insert_of_notMem (s := e ∩ σ M c) (a := v)
              (fun hh => hvS (mem_inter.1 hh).2)]
            refine card_le_card (insert_subset (mem_inter.2 ⟨hve, ?_⟩)
              (inter_subset_inter Subset.rfl (exposed_mono H k τ c (Nat.le_succ M))))
            simp [σ, exposed, seq, hp]
          rw [h1]
          have h3 : min (e ∩ σ M c).card k + 1 ≤ min (e ∩ σ (M + 1) c).card k := by omega
          have h4 := Nat.cast_le (α := ℝ).2 h3
          rw [Nat.cast_add, Nat.cast_one] at h4
          linarith
        · have h1 : ∑ u : V, Φ M e u c = 0 :=
            sum_eq_zero fun u _ => ite_eq_right fun hh => h ⟨u, hh⟩
          rw [h1, add_zero]
          exact ih.trans (by exact_mod_cast min_le_min_right k hmono)
    exact (key N).trans (by exact_mod_cast min_le_right _ _)
  have hEX : Ex fair X ≤ k * R := by
    have e1 : Ex fair X = Ex fair (fun c => ∑ m ∈ range N, ∑ e ∈ H, ∑ b : Bool, ∑ v : V,
        Φ m e v c * mono e b c) := by
      simp only [X, Ex_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun e _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun v _ => (martingale (σ m) (hσm m) _ (hΦ m e v) e b).symm
    have e2 : ∀ c, (∑ m ∈ range N, ∑ e ∈ H, ∑ b : Bool, ∑ v : V, Φ m e v c * mono e b c) =
        ∑ e ∈ H, ∑ b : Bool, mono e b c * ∑ m ∈ range N, ∑ v : V, Φ m e v c := by
      intro c
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => mul_comm _ _
    rw [e1]
    simp only [e2]
    refine (Ex_mono hfair (g := fun c => ∑ e ∈ H, ∑ b : Bool, (k : ℝ) * mono e b c)
      fun c => sum_le_sum fun e _ => sum_le_sum fun b _ => ?_).trans (le_of_eq ?_)
    · rw [mul_comm (k : ℝ)]
      refine mul_le_mul_of_nonneg_left (hcount c e) ?_
      unfold mono; split_ifs <;> norm_num
    · rw [← hHsum, mul_sum]
      simp only [Ex_sum, mul_sum]
      exact sum_congr rfl fun e he => sum_congr rfl fun b _ => by
        rw [Ex_const_mul, hEmono e he]
  have hX0 : ∀ c, 0 ≤ X c := fun c => sum_nonneg fun m _ => sum_nonneg fun e _ =>
    sum_nonneg fun b _ => sum_nonneg fun v _ => mul_nonneg
      (by simp only [Φ]; split_ifs <;> norm_num) (wgt_nonneg _ _ _ _)
  have hXcap : ∀ c, N ≤ (seq H k τ c N).length → (N : ℝ) * τ ≤ X c := by
    intro c hc
    have step : ∀ m ∈ range N, τ ≤ ∑ e ∈ H, ∑ b : Bool, ∑ v : V,
        Φ m e v c * wgt (σ m c) c e b := by
      intro m hm
      rw [mem_range] at hm
      cases hp : pick H k τ (seq H k τ c m) c with
      | none =>
        have hstay : ∀ d, seq H k τ c (m + d) = seq H k τ c m := by
          intro d
          induction d with
          | zero => rfl
          | succ d ih => rw [← add_assoc, seq, ih, hp]; simp
        have := hstay (N - m)
        rw [Nat.add_sub_cancel' hm.le] at this
        rw [this] at hc
        have := seq_length_le H k τ c m
        omega
      | some v =>
        obtain ⟨hv, hlt⟩ := pick_spec hp
        have hvS : v ∉ σ m c := fun h => hv (List.mem_toFinset.1 h)
        refine hlt.le.trans (le_of_eq ?_)
        unfold load
        refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
        rw [sum_eq_single v]
        · have e3 : (e ∩ (seq H k τ c m).toFinset) = e ∩ σ m c := rfl
          have e4 : (seq H k τ c m).toFinset = σ m c := rfl
          simp only [Φ, hp, true_and, e4]
          split_ifs <;> simp
        · intro u _ hu
          have : Φ m e u c = 0 := ite_eq_right fun hh => hu <| by
            have := hh.1.symm.trans hp
            exact Option.some.inj this
          rw [this, zero_mul]
        · simp
    refine le_trans (le_of_eq ?_) (sum_le_sum step)
    rw [sum_const, card_range, nsmul_eq_mul]
  -- (b) short deleted copies
  let Z : (V → Bool) → ℝ := fun c => ∑ e ∈ H, ∑ b : Bool,
    if k ≤ (e ∩ σ N c).card then wgt (σ N c) c e b else 0
  let T : ℕ → Finset ℕ → (V → Bool) → Finset V := fun _ I c =>
    I.biUnion fun i => ((seq H k τ c (I.sup id + 1))[i]?).toFinset
  let sel : ℕ → ℕ → Finset ℕ → Finset V → (V → Bool) → ℝ := fun j t I e c =>
    if e ∈ B j (T j I c) ∧ (T j I c).card = t ∧
      (e ∩ σ (I.sup id + 1) c).card ≤ j then 1 else 0
  set Q : Finset (Σ _j : ℕ, Σ _t : ℕ, Finset ℕ) :=
    (Icc 1 k).sigma fun j => (Icc 1 j).sigma fun t => (range N).powersetCard t with hQ
  have hQmem : ∀ q ∈ Q, 1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ k ∧ q.2.2 ⊆ range N ∧
      q.2.2.card = q.2.1 := by
    intro q hq
    simp only [hQ, mem_sigma, mem_Icc, mem_powersetCard] at hq
    exact ⟨hq.2.1.1, hq.2.1.2, hq.1.2, hq.2.2.1, hq.2.2.2⟩
  have hterm : ∀ q ∈ Q, Ex fair (fun c => ∑ e ∈ H, ∑ b : Bool,
      sel q.1 q.2.1 q.2.2 e c * wgt (σ N c) c e b) ≤ 1 / ((n : ℝ) ^ 5 * N.choose q.2.1) := by
    rintro ⟨j, t, I⟩ hq
    obtain ⟨h1t, htj, hjk, hIN, hIt⟩ := hQmem _ hq
    dsimp only at h1t htj hjk hIN hIt ⊢
    set m := I.sup id + 1 with hm
    have hmN : m ≤ N := by
      have : I.sup id < N := by
        rw [Finset.sup_lt_iff (show (⊥ : ℕ) < N by exact_mod_cast hN0)]
        exact fun i hi => mem_range.1 (hIN hi)
      omega
    have hsel : ∀ e c c', (∀ v ∈ σ m c, c' v = c v) → sel j t I e c' = sel j t I e c := by
      intro e c c' h
      have h1 := seq_congr' H k τ m h
      have hT : T j I c' = T j I c := by simp only [T, ← hm, h1]
      simp only [sel, hT, ← hm, hσm m c c' h]
    have hsel' : ∀ e c c', (∀ v ∈ σ N c, c' v = c v) → sel j t I e c' = sel j t I e c :=
      fun e c c' h => hsel e c c' fun v hv => h v (exposed_mono H k τ c hmN hv)
    have swap : Ex fair (fun c => ∑ e ∈ H, ∑ b : Bool, sel j t I e c * wgt (σ N c) c e b) =
        Ex fair (fun c => ∑ e ∈ H, ∑ b : Bool, sel j t I e c * wgt (σ m c) c e b) := by
      simp only [Ex_sum]
      refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
      rw [← martingale (σ N) (hσm N) _ (hsel' e) e b,
        ← martingale (σ m) (hσm m) _ (hsel e) e b]
    rw [swap]
    refine (Ex_mono hfair (g := fun _ => 1 / ((n : ℝ) ^ 5 * N.choose t)) fun c => ?_).trans
      (le_of_eq (Ex_const hfair _))
    have hjn : j ≤ n := hjk.trans hkn
    have hC : (0 : ℝ) < N.choose t := by
      exact_mod_cast Nat.choose_pos (htj.trans (hjn.trans hnN))
    have hone : ∀ e ∈ H, ∑ b : Bool, sel j t I e c * wgt (σ m c) c e b ≤
        if e ∈ B j (T j I c) ∧ (T j I c).card = t then (1 / 2) ^ (n - j) else 0 := by
      intro e he
      by_cases h : e ∈ B j (T j I c) ∧ (T j I c).card = t ∧ (e ∩ σ m c).card ≤ j
      swap
      · have : sel j t I e c = 0 := ite_eq_right h
        simp only [this, zero_mul, sum_const_zero]
        split_ifs <;> positivity
      have hs : sel j t I e c = 1 := ite_eq_left h
      rw [ite_eq_left ⟨h.1, h.2.1⟩]
      simp only [hs, one_mul]
      have hTe : T j I c ⊆ e := (hB1 _ _ e h.1).2
      have hTS : T j I c ⊆ σ m c := by
        intro v hv
        obtain ⟨i, _, hi⟩ := mem_biUnion.1 hv
        rw [Option.mem_toFinset, Option.mem_def, ← hm] at hi
        exact List.mem_toFinset.2 (List.mem_of_getElem? hi)
      obtain ⟨u, hu⟩ : (T j I c).Nonempty := card_pos.1 (by rw [h.2.1]; exact h1t)
      have hu' : u ∈ e ∩ σ m c := mem_inter.2 ⟨hTe hu, hTS hu⟩
      have hle : ∀ b, wgt (σ m c) c e b ≤ if b = c u then (1 / 2) ^ (n - j) else 0 := by
        intro b
        unfold wgt
        by_cases hb : ∀ w ∈ e ∩ σ m c, c w = b
        · rw [ite_eq_left hb, ite_eq_left (hb u hu').symm]
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          have := card_sdiff_add_card_inter e (σ m c)
          rw [huni e he] at this
          omega
        · rw [ite_eq_right hb]
          split_ifs <;> positivity
      refine (sum_le_sum fun b _ => hle b).trans (le_of_eq ?_)
      rw [sum_ite_eq' univ (c u)]
      simp
    refine (sum_le_sum hone).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (H.filter fun e => e ∈ B j (T j I c) ∧ (T j I c).card = t).card ≤
        (B j (T j I c)).card := card_le_card fun e he => (mem_filter.1 he).2.1
    by_cases hTt : (T j I c).card = t
    swap
    · rw [filter_false_of_mem (fun e _ h => hTt h.2), card_empty, Nat.cast_zero, zero_mul]
      positivity
    have hBle := hB2 j (T j I c)
    rw [hTt] at hBle
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hcard).trans hBle)
      (by positivity)).trans (le_of_eq ?_)
    unfold lamb
    rw [div_pow, one_pow, div_mul_div_comm, mul_one,
      mul_comm ((n : ℝ) ^ 5 * _) ((2 : ℝ) ^ (n - j)), ← div_div,
      div_self (by positivity : (2 : ℝ) ^ (n - j) ≠ 0)]
  have hQsum : ∑ q ∈ Q, 1 / ((n : ℝ) ^ 5 * N.choose q.2.1) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [hQ, sum_sigma]
    have inner : ∀ j ∈ Icc 1 k,
        ∑ q ∈ (Icc 1 j).sigma (fun t => (range N).powersetCard t),
          1 / ((n : ℝ) ^ 5 * N.choose q.1) ≤ n * (1 / (n : ℝ) ^ 5) := by
      intro j hj
      rw [mem_Icc] at hj
      rw [sum_sigma]
      have : ∀ t ∈ Icc 1 j, ∑ _I ∈ (range N).powersetCard t,
          1 / ((n : ℝ) ^ 5 * N.choose t) = 1 / (n : ℝ) ^ 5 := by
        intro t ht
        rw [mem_Icc] at ht
        have hC : (0 : ℝ) < N.choose t := by
          exact_mod_cast Nat.choose_pos (ht.2.trans (hj.2.trans (hkn.trans hnN)))
        rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
        field_simp
      rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show j + 1 - 1 ≤ n by omega)
    refine (sum_le_sum inner).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkn) (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- coverage of the short deleted copies
  have hcover : ∀ c, ∀ e ∈ H, e ∉ J → k ≤ (e ∩ σ N c).card →
      ∃ q ∈ Q, sel q.1 q.2.1 q.2.2 e c = 1 := by
    intro c e he heJ hk'
    set L := seq H k τ c N with hL
    have hLnd : L.Nodup := seq_nodup H k τ c N
    set F := L.filter (fun v => decide (v ∈ e)) with hF
    have hFnd : F.Nodup := hLnd.filter _
    have hFlen : k ≤ F.length := by
      rw [← List.toFinset_card_of_nodup hFnd]
      refine hk'.trans_eq (congrArg card ?_)
      ext v
      simp only [hF, σ, exposed, ← hL, mem_inter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, and_comm]
    obtain ⟨j, t, T0, h1t, htj, hjk, hT0, hT0c, heB⟩ := hB3 e he heJ (F.take k)
      (hFnd.sublist (List.take_sublist _ _)) (List.length_take_of_le hFlen)
      (fun v hv => by
        have := (List.mem_filter.1 (List.mem_of_mem_take hv)).2
        simpa using this)
    have hT0F : ∀ v ∈ T0, v ∈ F.take j := by
      intro v hv
      have := List.mem_toFinset.1 (hT0 hv)
      rwa [List.take_take, min_eq_left hjk] at this
    have hT0L : ∀ v ∈ T0, v ∈ L := fun v hv =>
      (List.mem_filter.1 (List.mem_of_mem_take (hT0F v hv))).1
    set I := T0.image (fun v => L.idxOf v) with hI
    have hIcard : I.card = t := by
      rw [hI, card_image_of_injOn, hT0c]
      intro u hu v _ huv
      exact (List.idxOf_inj (hT0L u hu)).1 huv
    have hIlt : ∀ i ∈ I, i < L.length := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      exact List.idxOf_lt_length_of_mem (hT0L v hv)
    have hIne : I.Nonempty := card_pos.1 (by omega)
    obtain ⟨i0, hi0, hsup⟩ := exists_mem_eq_sup I hIne id
    set m := I.sup id + 1 with hm
    have hm0 : m = i0 + 1 := by rw [hm, hsup]; rfl
    have hmN : m ≤ N := by
      have := hIlt i0 hi0
      have := seq_length_le H k τ c N
      rw [← hL] at this
      omega
    have hpre : seq H k τ c m <+: L := hL ▸ seq_prefix H k τ c hmN
    have hmlen : i0 < (seq H k τ c m).length := by
      by_contra hcon
      have h1 : (seq H k τ c m).length < m := by omega
      have h2 := (seq_stopped H k τ c h1).2 N hmN
      rw [← hL] at h2
      have := hIlt i0 hi0
      rw [h2] at this
      exact hcon this
    have hTm : T j I c = T0 := by
      have get : ∀ i ∈ I, (seq H k τ c m)[i]? = L[i]? := by
        intro i hi
        have hile : i ≤ i0 := by
          have := le_sup (f := id) hi
          rw [hsup] at this
          exact this
        have hil : i < (seq H k τ c m).length := by omega
        obtain ⟨s, hs⟩ := hpre
        rw [← hs, List.getElem?_append_left hil]
      ext v
      simp only [T, ← hm, mem_biUnion, Option.mem_toFinset, Option.mem_def]
      constructor
      · rintro ⟨i, hi, h⟩
        rw [get i hi] at h
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
        rw [List.getElem?_idxOf (hT0L u hu)] at h
        exact Option.some.inj h ▸ hu
      · intro hv
        refine ⟨L.idxOf v, mem_image_of_mem _ hv, ?_⟩
        rw [get _ (mem_image_of_mem _ hv), List.getElem?_idxOf (hT0L v hv)]
    have hcard : (e ∩ σ m c).card ≤ j := by
      obtain ⟨x, hx, hx0⟩ := mem_image.1 hi0
      have hxL := hT0L x hx
      have htake : L.take (i0 + 1) = L.take i0 ++ [x] := by
        rw [List.take_add_one, ← hx0, List.getElem?_idxOf hxL]
        rfl
      have hxe : x ∈ e := by
        have := (List.mem_filter.1 (List.mem_of_mem_take (hT0F x hx))).2
        simpa using this
      set q := (L.take i0).filter (fun v => decide (v ∈ e)) with hq
      have hfil : (L.take (i0 + 1)).filter (fun v => decide (v ∈ e)) = q ++ [x] := by
        rw [htake, List.filter_append, ← hq]
        simp [hxe]
      have hqF : q ++ [x] <+: F := by
        rw [← hfil, hF]
        exact (List.take_prefix _ _).filter _
      have hlen : q.length + 1 ≤ j := by
        by_contra hcon
        have hjq : j ≤ q.length := by omega
        have h1 : F.take j = q.take j := by
          obtain ⟨s, hs⟩ := hqF
          rw [← hs, List.append_assoc, List.take_append_of_le_length hjq]
        have h2 : x ∈ q := List.mem_of_mem_take (h1 ▸ hT0F x hx)
        have h3 := hFnd.sublist hqF.sublist
        rw [List.nodup_append] at h3
        exact h3.2.2 x h2 x (List.mem_singleton_self x) rfl
      have hsub : e ∩ σ m c ⊆ (q ++ [x]).toFinset := by
        intro v hv
        obtain ⟨hve, hvS⟩ := mem_inter.1 hv
        rw [List.mem_toFinset, ← hfil, List.mem_filter]
        refine ⟨?_, by simpa using hve⟩
        have hvS' : v ∈ seq H k τ c m := List.mem_toFinset.1 hvS
        rw [hm0] at hvS' hpre
        have hp2 : seq H k τ c (i0 + 1) <+: L.take (i0 + 1) := by
          refine List.prefix_take_iff.2 ⟨hpre, seq_length_le H k τ c _⟩
        exact hp2.subset hvS'
      exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simpa using hlen))
    refine ⟨⟨j, t, I⟩, ?_, ?_⟩
    · simp only [hQ, mem_sigma, mem_Icc, mem_powersetCard]
      exact ⟨⟨h1t.trans htj, hjk⟩, ⟨h1t, htj⟩,
        fun i hi => mem_range.2 ((hIlt i hi).trans_le (hL ▸ seq_length_le H k τ c N)), hIcard⟩
    · refine ite_eq_left ⟨?_, ?_, ?_⟩
      · rw [hTm]; exact heB
      · rw [hTm]; exact hT0c
      · rw [← hm]; exact hcard
  have hEZ : Ex fair Z ≤ 1 / (n : ℝ) ^ 3 + 2 * J.card / 2 ^ n := by
    have hpt : ∀ c, Z c ≤ (∑ q ∈ Q, ∑ e ∈ H, ∑ b : Bool,
        sel q.1 q.2.1 q.2.2 e c * wgt (σ N c) c e b) +
        ∑ e ∈ J, ∑ b : Bool, wgt (σ N c) c e b := by
      intro c
      have hsel0 : ∀ j t I e, 0 ≤ sel j t I e c := fun j t I e => by
        simp only [sel]; split_ifs <;> norm_num
      have hJsum : ∑ e ∈ J, ∑ b : Bool, wgt (σ N c) c e b =
          ∑ e ∈ H, if e ∈ J then ∑ b : Bool, wgt (σ N c) c e b else 0 := by
        rw [sum_ite_mem, inter_eq_right.2 hJ]
      rw [sum_comm, hJsum, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have hnn : 0 ≤ ∑ q ∈ Q, ∑ b : Bool,
          sel q.1 q.2.1 q.2.2 e c * wgt (σ N c) c e b :=
        sum_nonneg fun q _ => sum_nonneg fun b _ =>
          mul_nonneg (hsel0 _ _ _ _) (wgt_nonneg _ _ _ _)
      by_cases heJ : e ∈ J
      · rw [ite_eq_left heJ]
        refine le_trans (sum_le_sum fun b _ => ?_) (le_add_of_nonneg_left hnn)
        split_ifs
        exacts [le_rfl, wgt_nonneg _ _ _ _]
      rw [ite_eq_right heJ, add_zero]
      by_cases hk' : k ≤ (e ∩ σ N c).card
      swap
      · simpa only [hk', ite_false, sum_const_zero] using hnn
      obtain ⟨q, hq, h1⟩ := hcover c e he heJ hk'
      simp only [hk', ite_true]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun q _ => sum_nonneg fun b _ =>
        mul_nonneg (hsel0 _ _ _ _) (wgt_nonneg _ _ _ _)) hq)
      simp only [h1, one_mul]
    refine (Ex_mono hfair hpt).trans ?_
    rw [Ex_add, Ex_sum]
    refine add_le_add ((sum_le_sum hterm).trans hQsum) (le_of_eq ?_)
    rw [Ex_sum]
    have : ∀ e ∈ J, Ex fair (fun c => ∑ b : Bool, wgt (σ N c) c e b) = 2 / 2 ^ n := by
      intro e he
      rw [Ex_sum]
      simp only [Ex_wgt (σ N) (hσm N), huni e (hJ he), sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, div_pow, one_pow]
      ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  -- a good history
  have hZ0 : ∀ c, 0 ≤ Z c := fun c => sum_nonneg fun e _ => sum_nonneg fun b _ => by
    split_ifs
    exacts [wgt_nonneg _ _ _ _, le_rfl]
  have hna : (0 : ℝ) < (n : ℝ) ^ a := rpow_pos_of_pos hn0 _
  have hZsmall : Ex fair Z ≤ 1 / (256 * (n : ℝ) ^ a) := by
    have h1 : 1 / (n : ℝ) ^ 3 ≤ 1 / (512 * (n : ℝ) ^ a) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n : ℝ) ^ a ≤ n := by
        simpa using rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (by linarith) ha1
      calc 512 * (n : ℝ) ^ a ≤ n * n := mul_le_mul hnR this hna.le hn0.le
        _ ≤ (n : ℝ) ^ 3 := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by linarith)
              (mul_nonneg hn0.le hn0.le)
            nlinarith
    have h2 : 2 * (J.card : ℝ) / 2 ^ n ≤ 1 / (512 * (n : ℝ) ^ a) := by
      rw [lt_div_iff₀ (by positivity)] at hsmall
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / (512 * (n : ℝ) ^ a) + 1 / (512 * (n : ℝ) ^ a) = 1 / (256 * (n : ℝ) ^ a) := by
      field_simp
      ring
    linarith
  have hNτ : 8 * (k : ℝ) * R ≤ N * τ := by
    have h1 : 8 * (k : ℝ) * R / τ ≤ N := by
      have h2 : 8 * (k : ℝ) * R / τ ≤ ⌈8 * (k : ℝ) * R / τ⌉₊ := Nat.le_ceil _
      have h3 : N = n + ⌈8 * (k : ℝ) * R / τ⌉₊ := rfl
      refine h2.trans (by exact_mod_cast (h3 ▸ Nat.le_add_left _ _))
    rwa [div_le_iff₀ hτ0] at h1
  obtain ⟨c0, hc0⟩ : ∃ c : V → Bool, (seq H k τ c N).length < N ∧
      Z c ≤ 1 / (128 * (n : ℝ) ^ a) := by
    by_contra hcon
    push Not at hcon
    have hpt : ∀ c, (1 : ℝ) ≤ X c / (N * τ) + Z c * (128 * (n : ℝ) ^ a) := by
      intro c
      have x0 : 0 ≤ X c / (N * τ) := div_nonneg (hX0 c) (by positivity)
      have z0 : 0 ≤ Z c * (128 * (n : ℝ) ^ a) := mul_nonneg (hZ0 c) (by positivity)
      by_cases h : (seq H k τ c N).length < N
      · have := hcon c h
        rw [div_lt_iff₀ (by positivity)] at this
        linarith
      · have := (le_div_iff₀ (show (0 : ℝ) < N * τ by positivity)).2
          (show 1 * (N * τ : ℝ) ≤ X c by rw [one_mul]; exact hXcap c (not_lt.1 h))
        linarith
    have h1 := Ex_mono hfair hpt
    rw [Ex_const hfair, Ex_add] at h1
    have h2 : Ex fair (fun c => X c / (N * τ)) ≤ 1 / 8 := by
      have e : (fun c => X c / (N * τ)) = fun c => (N * τ)⁻¹ * X c := by
        funext c; rw [div_eq_inv_mul]
      rw [e, Ex_const_mul, inv_mul_le_iff₀ (by positivity)]
      linarith
    have h3 : Ex fair (fun c => Z c * (128 * (n : ℝ) ^ a)) ≤ 1 / 2 := by
      have e : (fun c => Z c * (128 * (n : ℝ) ^ a)) = fun c => (128 * (n : ℝ) ^ a) * Z c := by
        funext c; rw [mul_comm]
      rw [e, Ex_const_mul]
      refine (mul_le_mul_of_nonneg_left hZsmall (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    linarith
  -- completion
  obtain ⟨hlen, hZc⟩ := hc0
  obtain ⟨c, hc⟩ := completion H n (by omega) huni β hβ0 hβ1 (σ N c0) c0
    (fun v hv => pick_eq_none (seq_stopped H k τ c0 hlen).1
      (fun h => hv (List.mem_toFinset.2 h))) hZc
  obtain ⟨e, he, b, hb⟩ := hH c
  obtain ⟨u, hu, hne⟩ := hc e he b
  exact hne (hb u hu)

end PropertyB
