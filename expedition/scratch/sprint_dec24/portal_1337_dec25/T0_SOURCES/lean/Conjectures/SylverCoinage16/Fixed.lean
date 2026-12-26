import Conjectures.SylverCoinage16.Residues

/-!
# Translations on moved residues, half counts on fixed residues, and multiples
-/

namespace SylverCoinage16

open Filter Finset

variable {S : AddSubmonoid ℕ}

/-- The data produced by `exists_tau`. -/
structure Tau (P : Pairing S) where
  τ : ZMod (gg S) → ZMod (gg S)
  inv : ∀ r, r ≠ 0 → τ r ≠ 0 ∧ τ (τ r) = r
  ev : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) ≠ 0 → (P.π x : ZMod (gg S)) = τ x

theorem tau_nonempty (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) : Nonempty (Tau P) := by
  obtain ⟨τ, h1, h2⟩ := exists_tau P hS
  exact ⟨⟨τ, h1, h2⟩⟩

theorem neZero_mm (hS : ∃ s ∈ S, 0 < s) : NeZero (mm S) := ⟨(mm_spec hS).2.ne'⟩

theorem neZero_gg (hS : ∃ s ∈ S, 0 < s) : NeZero (gg S) := ⟨(gg_pos hS).ne'⟩

/-- Reduction of residues modulo `m` to residues modulo `g`. -/
noncomputable def φ (hS : ∃ s ∈ S, 0 < s) : ZMod (mm S) →+* ZMod (gg S) :=
  ZMod.castHom (gg_dvd_mm hS) (ZMod (gg S))

@[simp] theorem φ_natCast (hS : ∃ s ∈ S, 0 < s) (x : ℕ) :
    φ hS (x : ZMod (mm S)) = (x : ZMod (gg S)) := by
  unfold φ; rw [map_natCast]

/-- The residues modulo `m` above the residue `r` modulo `g`. -/
noncomputable def lifts (hS : ∃ s ∈ S, 0 < s) (r : ZMod (gg S)) : Finset (ZMod (mm S)) :=
  have := neZero_mm hS
  Finset.univ.filter fun i => φ hS i = r

theorem mem_lifts (hS : ∃ s ∈ S, 0 < s) {r i} : i ∈ lifts hS r ↔ φ hS i = r := by
  have := neZero_mm hS
  simp [lifts]

theorem card_lifts (hS : ∃ s ∈ S, 0 < s) (r : ZMod (gg S)) :
    gg S * (lifts hS r).card = mm S := by
  have := neZero_mm hS
  have := neZero_gg hS
  have surj : ∀ s : ZMod (gg S), ∃ i, φ hS i = s := by
    intro s
    refine ⟨(s.val : ZMod (mm S)), ?_⟩
    rw [φ_natCast, ZMod.natCast_zmod_val]
  have same : ∀ s, (lifts hS s).card = (lifts hS r).card := by
    intro s
    obtain ⟨d, hd⟩ := surj (r - s)
    refine card_nbij' (· + d) (· - d) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_lifts] at hi ⊢
      rw [map_add, hi, hd]; ring
    · intro i hi
      simp only [mem_coe, mem_lifts] at hi ⊢
      rw [map_sub, hi, hd]; ring
    · intro i _; ring
    · intro i _; ring
  have h := card_eq_sum_card_fiberwise (f := fun i : ZMod (mm S) => φ hS i)
    (s := Finset.univ) (t := Finset.univ) (by simp)
  rw [card_univ, ZMod.card] at h
  have : ∀ s ∈ (Finset.univ : Finset (ZMod (gg S))),
      (Finset.univ.filter fun i : ZMod (mm S) => φ hS i = s).card = (lifts hS r).card :=
    fun s _ => same s
  rw [sum_congr rfl this, sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  exact h.symm

/-- A property of large integers in a class modulo `m` can be checked along the progression. -/
theorem eventually_class (hS : ∃ s ∈ S, 0 < s) (i : ZMod (mm S)) {p : ℕ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, ∀ x : ℕ, (x : ZMod (mm S)) = i → x / mm S = k → p x) :
    ∀ᶠ x : ℕ in atTop, (x : ZMod (mm S)) = i → p x := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (K * mm S)] with x hx hxi
  exact hK (x / mm S) ((Nat.le_div_iff_mul_le (mm_spec hS).2).2 hx) x hxi rfl

theorem eq_of_class (hS : ∃ s ∈ S, 0 < s) {i : ZMod (mm S)} {x k : ℕ}
    (hx : (x : ZMod (mm S)) = i) (hk : x / mm S = k) : x = i.val + k * mm S := by
  have := neZero_mm hS
  have : x % mm S = i.val := by rw [← hx, ZMod.val_natCast]
  rw [← this, ← hk, Nat.mod_add_div']

theorem class_of (hS : ∃ s ∈ S, 0 < s) (i : ZMod (mm S)) (k : ℕ) :
    ((i.val + k * mm S : ℕ) : ZMod (mm S)) = i := by
  have := neZero_mm hS
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

theorem le_prog (hS : ∃ s ∈ S, 0 < s) (i : ℕ) (k : ℕ) : k ≤ i + k * mm S := by
  have : k ≤ k * mm S := Nat.le_mul_of_pos_right k (mm_spec hS).2
  omega

/-- On a moved residue the pairing is a translation on every class modulo `m`. -/
theorem delta_class (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (T : Tau P)
    (i : ZMod (mm S)) (hr : φ hS i ≠ 0) (hne : T.τ (φ hS i) ≠ φ hS i) :
    ∃ c : ℤ, ∀ᶠ x : ℕ in atTop, (x : ZMod (mm S)) = i → (P.π x : ℤ) = x + c := by
  obtain ⟨hm, hm0⟩ := mm_spec hS
  obtain ⟨B, hB⟩ := bounded P hS
  set d : ℕ → ℤ := fun k => (P.π (i.val + k * mm S) : ℤ) - (i.val + k * mm S : ℕ) with hd
  have main : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = φ hS i →
      x ∉ S ∧ P.Dom x ∧ P.π x ≤ x + B ∧ P.Dom (x + mm S) ∧
      (∀ s ∈ S, P.π (x + mm S) = x + s ∨ P.π (x + mm S) = P.π x + s →
        P.π (x + mm S) = P.π x + s) ∧
      ((∃ s ∈ S, P.π (x + mm S) = x + s) ∨ (∃ s ∈ S, P.π (x + mm S) = P.π x + s)) := by
    have shift : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) ≠ 0 →
        (P.π (x + mm S) : ZMod (gg S)) = T.τ ((x + mm S : ℕ) : ZMod (gg S)) ∨
          ((x + mm S : ℕ) : ZMod (gg S)) = 0 :=
      ((tendsto_add_atTop_nat (mm S)).eventually T.ev).mono fun x h _ => by
        by_cases c : ((x + mm S : ℕ) : ZMod (gg S)) = 0
        · exact Or.inr c
        · exact Or.inl (h c)
    filter_upwards [one_copy P hS (mm S), large_dom P, shift,
      (tendsto_add_atTop_nat (mm S)).eventually (large_dom P)] with x h1 h2 h4 h5 hx
    have hx0 : (x : ZMod (gg S)) ≠ 0 := by rw [hx]; exact hr
    have hxS := notMem_of_cast hx0
    have hD := h2 hx0
    have hxm : ((x + mm S : ℕ) : ZMod (gg S)) = φ hS i := by
      rw [Nat.cast_add, cast_of_mem hm, add_zero, hx]
    have hπm : (P.π (x + mm S) : ZMod (gg S)) = T.τ (φ hS i) := by
      rcases h4 hx0 with h | h
      · rw [h, hxm]
      · exact absurd (hxm ▸ h) hr
    refine ⟨hxS, hD, hB x hD, h5 (by rw [hxm]; exact hr), ?_, h1 hxS _ hm le_rfl⟩
    intro s hs h
    rcases h with h | h
    · refine absurd ?_ hne
      rw [← hπm, h, Nat.cast_add, cast_of_mem hs, add_zero, hx]
    · exact h
  have prog : Tendsto (fun k => i.val + k * mm S) atTop atTop :=
    tendsto_atTop_mono (le_prog hS i.val) tendsto_id
  have cls : ∀ k, ((i.val + k * mm S : ℕ) : ZMod (gg S)) = φ hS i := by
    intro k
    rw [← φ_natCast hS, class_of hS]
  have dB : ∀ᶠ k in atTop, d k ≤ B := by
    filter_upwards [prog.eventually main] with k hk
    have := (hk (cls k)).2.2.1
    simp only [hd]; omega
  have dm : ∀ᶠ k in atTop, d k ≤ d (k + 1) := by
    filter_upwards [prog.eventually main] with k hk
    obtain ⟨_, hD, _, hDm, huse, hor⟩ := hk (cls k)
    have e : i.val + (k + 1) * mm S = (i.val + k * mm S) + mm S := by ring
    have : ∃ s ∈ S, P.π (i.val + k * mm S + mm S) = P.π (i.val + k * mm S) + s := by
      rcases hor with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · exact ⟨s, hs, huse s hs (Or.inl h)⟩
      · exact ⟨s, hs, h⟩
    obtain ⟨s, hs, h⟩ := this
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [add_zero] at h
      have := congrArg P.π h
      rw [P.invol _ hDm, P.invol _ hD] at this
      omega
    have := mm_le hs (by omega)
    simp only [hd, e]
    omega
  obtain ⟨c, hc⟩ := eventually_const_of_mono dB dm
  refine ⟨c, eventually_class hS i (hc.mono fun k hk x hx hxk => ?_)⟩
  rw [eq_of_class hS hx hxk]
  simp only [hd] at hk
  omega

/-- Counting the integers of a window whose residue lies in a set. -/
theorem card_window (hS : ∃ s ∈ S, 0 < s) (A : Finset (ZMod (mm S))) (K0 K : ℕ) :
    ((Ico (K0 * mm S) ((K0 + K) * mm S)).filter fun x : ℕ => (x : ZMod (mm S)) ∈ A).card
      = K * A.card := by
  have := neZero_mm hS
  have hm0 := (mm_spec hS).2
  have : (range K ×ˢ A).card = K * A.card := by rw [card_product, card_range]
  rw [← this]
  symm
  refine card_bij (fun p _ => (K0 + p.1) * mm S + p.2.val) ?_ ?_ ?_
  · rintro ⟨k, i⟩ h
    rw [mem_product, mem_range] at h
    simp only [mem_filter, mem_Ico]
    have hi := ZMod.val_lt i
    have e : (((K0 + k) * mm S + i.val : ℕ) : ZMod (mm S)) = i := by
      push_cast; rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
    refine ⟨⟨?_, ?_⟩, by rw [e]; exact h.2⟩
    · have : K0 * mm S ≤ (K0 + k) * mm S := Nat.mul_le_mul_right _ (by omega)
      omega
    · have h1 : (K0 + k + 1) * mm S ≤ (K0 + K) * mm S := Nat.mul_le_mul_right _ (by omega)
      have h2 : (K0 + k + 1) * mm S = (K0 + k) * mm S + mm S := by ring
      omega
  · rintro ⟨k, i⟩ _ ⟨k', i'⟩ _ h
    have hi := ZMod.val_lt i
    have hi' := ZMod.val_lt i'
    have hk : ∀ (k : ℕ) (v : ℕ), v < mm S → ((K0 + k) * mm S + v) / mm S = K0 + k := by
      intro k v hv
      rw [add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hv, zero_add]
    have e1 := congrArg (· / mm S) h
    simp only [hk _ _ hi, hk _ _ hi'] at e1
    have : k = k' := by omega
    subst this
    have : i.val = i'.val := by
      simp only at h; omega
    rw [ZMod.val_injective _ this]
  · intro x hx
    simp only [mem_filter, mem_Ico] at hx
    have h1 : K0 ≤ x / mm S := (Nat.le_div_iff_mul_le hm0).2 hx.1.1
    have h2 : x / mm S < K0 + K := (Nat.div_lt_iff_lt_mul hm0).2 hx.1.2
    refine ⟨(x / mm S - K0, (x : ZMod (mm S))), ?_, ?_⟩
    · rw [mem_product, mem_range]
      exact ⟨by omega, hx.2⟩
    · simp only
      rw [ZMod.val_natCast, show K0 + (x / mm S - K0) = x / mm S by omega, Nat.div_add_mod']

/-- On a nonzero fixed residue exactly half of the lifts modulo `m` are starts. -/
theorem half (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (T : Tau P)
    (r : ZMod (gg S)) (hr : r ≠ 0) (hfix : T.τ r = r) :
    ∃ A : Finset (ZMod (mm S)), A ⊆ lifts hS r ∧ 2 * A.card = (lifts hS r).card ∧
      ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r →
        (x < P.π x ↔ (x : ZMod (mm S)) ∈ A) := by
  have := neZero_mm hS
  obtain ⟨hm, hm0⟩ := mm_spec hS
  obtain ⟨B, hB⟩ := bounded P hS
  -- the basic facts about a large entry of residue `r`
  have main : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r →
      P.Dom x ∧ P.π x ≤ x + B ∧ x ≤ P.π x + B ∧ P.π x ≠ x ∧
        (P.π x : ZMod (gg S)) = r ∧ (x < P.π x → x + mm S < P.π (x + mm S)) := by
    filter_upwards [one_copy P hS (mm S), large_dom P, T.ev,
      (tendsto_add_atTop_nat (mm S)).eventually (large_dom P)] with x h1 h2 h3 h4 hx
    have hx0 : (x : ZMod (gg S)) ≠ 0 := by rw [hx]; exact hr
    have hD := h2 hx0
    have hDm : P.Dom (x + mm S) := h4 (by rw [Nat.cast_add, cast_of_mem hm, add_zero]; exact hx0)
    have ne : ∀ y, P.Dom y → P.π y ≠ y := by
      intro y hy e
      exact P.indep y hy (by rw [e]; exact self_mem_adj S y)
    have hxB := hB _ (P.dom x hD)
    rw [P.invol x hD] at hxB
    refine ⟨hD, hB x hD, hxB, ne x hD, by rw [h3 hx0, hx, hfix], fun hlt => ?_⟩
    have hxm : x + mm S ∈ adj S x := by
      rw [add_comm]; exact (adj S x).add_mem (mem_adj_of_mem hm) (self_mem_adj S x)
    have hle : x + mm S ≤ P.π (x + mm S) := by
      rcases h1 (notMem_of_cast hx0) _ hm le_rfl with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
      · have : s ≠ 0 := by
          rintro rfl
          rw [add_zero] at e
          have := P.invol _ hDm
          rw [e] at this
          exact P.indep x hD (this ▸ hxm)
        have := mm_le hs (by omega)
        omega
      · have : s ≠ 0 := by
          rintro rfl
          rw [add_zero] at e
          have := congrArg P.π e
          rw [P.invol _ hDm, P.invol x hD] at this
          omega
        have := mm_le hs (by omega)
        omega
    have := ne _ hDm
    omega
  have prog : ∀ i : ℕ, Tendsto (fun k => i + k * mm S) atTop atTop :=
    fun i => tendsto_atTop_mono (le_prog hS i) tendsto_id
  -- along each class modulo `m` being a start is eventually constant
  have dich : ∀ᶠ x : ℕ in atTop, ∀ i ∈ lifts hS r, (x : ZMod (mm S)) = i →
      (x < P.π x ↔ ∀ᶠ y : ℕ in atTop, (y : ZMod (mm S)) = i → y < P.π y) := by
    rw [eventually_all_finset]
    intro i hi
    rw [mem_lifts] at hi
    have cls : ∀ k, ((i.val + k * mm S : ℕ) : ZMod (gg S)) = r := by
      intro k
      rw [← φ_natCast hS, class_of hS, hi]
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((prog i.val).eventually main)
    have up : ∀ k k', K ≤ k → k ≤ k' → i.val + k * mm S < P.π (i.val + k * mm S) →
        i.val + k' * mm S < P.π (i.val + k' * mm S) := by
      intro k k' hk hkk h
      induction k', hkk using Nat.le_induction with
      | base => exact h
      | succ j hj ih =>
        have := (hK j (by omega) (cls j)).2.2.2.2.2 ih
        rwa [show i.val + (j + 1) * mm S = i.val + j * mm S + mm S by ring]
    have const : (∀ᶠ y : ℕ in atTop, (y : ZMod (mm S)) = i → y < P.π y) ∨
        (∀ᶠ y : ℕ in atTop, (y : ZMod (mm S)) = i → ¬ y < P.π y) := by
      by_cases h : ∃ k, K ≤ k ∧ i.val + k * mm S < P.π (i.val + k * mm S)
      · obtain ⟨k, hk, hs⟩ := h
        refine Or.inl (eventually_class hS i ?_)
        filter_upwards [eventually_ge_atTop k] with k' hk' x hx hxk
        rw [eq_of_class hS hx hxk]
        exact up k k' hk hk' hs
      · push Not at h
        refine Or.inr (eventually_class hS i ?_)
        filter_upwards [eventually_ge_atTop K] with k' hk' x hx hxk
        rw [eq_of_class hS hx hxk, not_lt]
        exact h k' hk'
    rcases const with c | c
    · filter_upwards [c] with x hx h
      exact iff_of_true (hx h) c
    · filter_upwards [c] with x hx h
      refine iff_of_false (hx h) fun c' => ?_
      obtain ⟨k, hk⟩ := eventually_atTop.1 c
      obtain ⟨k', hk'⟩ := eventually_atTop.1 c'
      have e := class_of hS i (k + k')
      have l := le_prog hS i.val (k + k')
      exact hk _ (by omega) e (hk' _ (by omega) e)
  classical
  set A := (lifts hS r).filter
    fun i => ∀ᶠ y : ℕ in atTop, (y : ZMod (mm S)) = i → y < P.π y with hA
  have start : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r →
      (x < P.π x ↔ (x : ZMod (mm S)) ∈ A) := by
    filter_upwards [dich] with x hx h
    have hmem : (x : ZMod (mm S)) ∈ lifts hS r := by rw [mem_lifts, φ_natCast, h]
    rw [hA, mem_filter, hx _ hmem rfl]
    exact (and_iff_right hmem).symm
  have hAsub : A ⊆ lifts hS r := filter_subset _ _
  refine ⟨A, hAsub, ?_, start⟩
  -- count starts and ends in a long window
  obtain ⟨X, hX⟩ := eventually_atTop.1 (main.and start)
  set K0 := X + B with hK0
  set K := B + 1 with hK
  set W := Ico (K0 * mm S) ((K0 + K) * mm S)
  set St := W.filter fun x : ℕ => (x : ZMod (mm S)) ∈ A with hSt
  set En := W.filter fun x : ℕ => (x : ZMod (mm S)) ∈ lifts hS r \ A with hEn
  have cSt : St.card = K * A.card := card_window hS A K0 K
  have cEn : En.card = K * (lifts hS r \ A).card := card_window hS _ K0 K
  have low : K0 ≤ K0 * mm S := Nat.le_mul_of_pos_right _ hm0
  have cast_r : ∀ x : ℕ, (x : ZMod (mm S)) ∈ lifts hS r ↔ (x : ZMod (gg S)) = r := by
    intro x; rw [mem_lifts, φ_natCast]
  have EnSt : En.card ≤ St.card + B := by
    have maps : En.image P.π ⊆ St ∪ Ico (K0 * mm S - B) (K0 * mm S) := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.1 hy
      rw [hEn, mem_filter, Finset.mem_sdiff, mem_Ico, cast_r] at he
      obtain ⟨hw, her, heA⟩ := he
      obtain ⟨⟨hD, _, h2, hne, hπr, _⟩, hst⟩ :=
        (⟨(hX e (by omega)).1 her, (hX e (by omega)).2 her⟩ : _ ∧ _)
      have hlt : P.π e < e := by
        have : ¬ e < P.π e := fun c => heA (hst.1 c)
        omega
      rw [mem_union, mem_Ico]
      by_cases c : P.π e < K0 * mm S
      · exact Or.inr ⟨by omega, c⟩
      left
      rw [hSt, mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      refine ((hX (P.π e) (by omega)).2 hπr).1 ?_
      rw [P.invol e hD]; exact hlt
    have inj : (En.image P.π).card = En.card := by
      refine card_image_of_injOn fun a ha b hb hab => ?_
      rw [hEn, coe_filter] at ha hb
      have da := ((hX a (by have := (mem_Ico.1 ha.1).1; omega)).1
        ((cast_r a).1 (Finset.mem_sdiff.1 ha.2).1)).1
      have db := ((hX b (by have := (mem_Ico.1 hb.1).1; omega)).1
        ((cast_r b).1 (Finset.mem_sdiff.1 hb.2).1)).1
      have := congrArg P.π hab
      rwa [P.invol a da, P.invol b db] at this
    calc En.card = (En.image P.π).card := inj.symm
      _ ≤ (St ∪ Ico (K0 * mm S - B) (K0 * mm S)).card := card_le_card maps
      _ ≤ St.card + (Ico (K0 * mm S - B) (K0 * mm S)).card := card_union_le _ _
      _ ≤ St.card + B := by rw [Nat.card_Ico]; omega
  have StEn : St.card ≤ En.card + B := by
    have maps : St.image P.π ⊆ En ∪ Ico ((K0 + K) * mm S) ((K0 + K) * mm S + B) := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.1 hy
      rw [hSt, mem_filter, mem_Ico] at he
      obtain ⟨hw, heA⟩ := he
      have her := (cast_r e).1 (hAsub heA)
      obtain ⟨⟨hD, h1, _, hne, hπr, _⟩, hst⟩ :=
        (⟨(hX e (by omega)).1 her, (hX e (by omega)).2 her⟩ : _ ∧ _)
      have hlt : e < P.π e := hst.2 heA
      rw [mem_union, mem_Ico]
      by_cases c : (K0 + K) * mm S ≤ P.π e
      · exact Or.inr ⟨c, by omega⟩
      left
      rw [hEn, mem_filter, mem_Ico, Finset.mem_sdiff, cast_r]
      refine ⟨⟨by omega, by omega⟩, hπr, fun hc => ?_⟩
      have := ((hX (P.π e) (by omega)).2 hπr).2 hc
      rw [P.invol e hD] at this
      omega
    have inj : (St.image P.π).card = St.card := by
      refine card_image_of_injOn fun a ha b hb hab => ?_
      rw [hSt, coe_filter] at ha hb
      have da := ((hX a (by have := (mem_Ico.1 ha.1).1; omega)).1
        ((cast_r a).1 (hAsub ha.2))).1
      have db := ((hX b (by have := (mem_Ico.1 hb.1).1; omega)).1
        ((cast_r b).1 (hAsub hb.2))).1
      have := congrArg P.π hab
      rwa [P.invol a da, P.invol b db] at this
    calc St.card = (St.image P.π).card := inj.symm
      _ ≤ (En ∪ Ico ((K0 + K) * mm S) ((K0 + K) * mm S + B)).card := card_le_card maps
      _ ≤ En.card + (Ico ((K0 + K) * mm S) ((K0 + K) * mm S + B)).card := card_union_le _ _
      _ ≤ En.card + B := by rw [Nat.card_Ico]; omega
  have hsd := card_sdiff_add_card_eq_card hAsub
  rw [cSt, cEn] at EnSt StEn
  have h1 : (lifts hS r \ A).card ≤ A.card := by
    by_contra c
    have : K * (A.card + 1) ≤ K * (lifts hS r \ A).card := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  have h2 : A.card ≤ (lifts hS r \ A).card := by
    by_contra c
    have : K * ((lifts hS r \ A).card + 1) ≤ K * A.card := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  omega

end SylverCoinage16
