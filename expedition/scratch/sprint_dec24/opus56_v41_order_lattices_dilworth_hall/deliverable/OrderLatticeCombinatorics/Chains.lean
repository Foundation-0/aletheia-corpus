import OrderLatticeCombinatorics.Order

/-!
# Chains and antichains: Mirsky, Dilworth, Erdős-Szekeres
-/

namespace OrderLatticeCombinatorics

universe u v

section Defs
variable {α : Type u} [Poset α]

/-- Any two members are comparable. -/
def IsChain (c : α → Prop) : Prop := ∀ x y, c x → c y → x ⊑ y ∨ y ⊑ x

/-- No two different members are comparable. -/
def IsAntichain (c : α → Prop) : Prop := ∀ x y, c x → c y → x ⊑ y → x = y

theorem chain_inter_antichain {c a : α → Prop} (hc : IsChain c) (ha : IsAntichain a) {x y : α}
    (hx : c x) (hy : c y) (hx' : a x) (hy' : a y) : x = y :=
  (hc x y hx hy).elim (ha x y hx' hy') fun h => (ha y x hy' hx' h).symm

/-- The poset is covered by `k` subsets that all satisfy `p`. -/
def CoveredBy (p : (α → Prop) → Prop) (k : Nat) : Prop :=
  ∃ C : Nat → α → Prop, (∀ i, i < k → p (C i)) ∧ ∀ x, ∃ i, i < k ∧ C i x

variable (α) in
/-- The largest size of a chain. -/
noncomputable def height [Fintype α] : Nat := greatest fun k => ∃ c : α → Prop, IsChain c ∧ card c = k

variable (α) in
/-- The largest size of an antichain. -/
noncomputable def width [Fintype α] : Nat :=
  greatest fun k => ∃ c : α → Prop, IsAntichain c ∧ card c = k

variable (α) in
/-- The least number of chains that cover the poset. -/
noncomputable def chainCoverNumber : Nat := least (CoveredBy (α := α) IsChain)

variable (α) in
/-- The least number of antichains that cover the poset. -/
noncomputable def antichainCoverNumber : Nat := least (CoveredBy (α := α) IsAntichain)

theorem height_spec [Fintype α] :
    IsGreatest (fun k => ∃ c : α → Prop, IsChain c ∧ card c = k) (height α) :=
  isGreatest_greatest (n₀ := 0) ⟨fun _ => False, fun _ _ h => h.elim, card_empty fun _ h => h⟩
    (b := size α) fun _ ⟨c, _, h⟩ => h ▸ card_le_size c

theorem width_spec [Fintype α] :
    IsGreatest (fun k => ∃ c : α → Prop, IsAntichain c ∧ card c = k) (width α) :=
  isGreatest_greatest (n₀ := 0) ⟨fun _ => False, fun _ _ h => h.elim, card_empty fun _ h => h⟩
    (b := size α) fun _ ⟨c, _, h⟩ => h ▸ card_le_size c

omit [Poset α] in
/-- Weak duality: a set that meets every covering set at most once is not larger than the cover. -/
theorem card_le_of_covered [Fintype α] {p : (α → Prop) → Prop} {k : Nat} (h : CoveredBy p k)
    {a : α → Prop} (ha : ∀ c, p c → ∀ x y, c x → c y → a x → a y → x = y) : card a ≤ k := by
  obtain ⟨C, hC, hx⟩ := h
  have hf : ∀ x, ∃ i, i < k ∧ C i x := hx
  refine card_le_of_colour (fun x => (hf x).choose) (fun x _ => (hf x).choose_spec.1) ?_
  intro x y hax hay e
  have h1 := (hf x).choose_spec
  have h2 := (hf y).choose_spec
  rw [← e] at h2
  exact ha _ (hC _ h1.1) x y h1.2 h2.2 hax hay

theorem chain_le_antichain_cover [Fintype α] {k : Nat} (h : CoveredBy (α := α) IsAntichain k)
    {c : α → Prop} (hc : IsChain c) : card c ≤ k :=
  card_le_of_covered h fun _ ha _ _ hx hy hx' hy' => chain_inter_antichain hc ha hx' hy' hx hy

theorem antichain_le_chain_cover [Fintype α] {k : Nat} (h : CoveredBy (α := α) IsChain k)
    {a : α → Prop} (ha : IsAntichain a) : card a ≤ k :=
  card_le_of_covered h fun _ hc _ _ hx hy hx' hy' => chain_inter_antichain hc ha hx hy hx' hy'

end Defs

/-! ## Mirsky's theorem -/

section Mirsky
variable {α : Type u} [Poset α] [Fintype α]

/-- The size of the largest chain with greatest element `x`. -/
noncomputable def rank (x : α) : Nat :=
  greatest fun k => ∃ c : α → Prop, IsChain c ∧ c x ∧ (∀ y, c y → y ⊑ x) ∧ card c = k

theorem rank_spec (x : α) : IsGreatest
    (fun k => ∃ c : α → Prop, IsChain c ∧ c x ∧ (∀ y, c y → y ⊑ x) ∧ card c = k) (rank x) := by
  refine isGreatest_greatest (n₀ := 1) (b := size α) ⟨fun y => y = x, ?_, rfl, ?_, card_eq_one x⟩ ?_
  · rintro _ _ rfl rfl; exact .inl (le_refl _)
  · rintro _ rfl; exact le_refl _
  · rintro _ ⟨c, _, _, _, rfl⟩; exact card_le_size c

theorem rank_pos (x : α) : 0 < rank x := by
  obtain ⟨c, _, hx, _, h⟩ := (rank_spec x).1
  exact h ▸ card_pos.2 ⟨x, hx⟩

theorem rank_le_height (x : α) : rank x ≤ height α := by
  obtain ⟨c, hc, _, _, h⟩ := (rank_spec x).1
  exact height_spec.2 _ ⟨c, hc, h⟩

/-- The rank is strictly increasing. -/
theorem rank_lt {x y : α} (h : x ⊏ y) : rank x < rank y := by
  obtain ⟨c, hc, hx, hle, hk⟩ := (rank_spec x).1
  have hy : ¬ c y := fun hy => not_le_of_lt h (hle y hy)
  refine Nat.lt_of_succ_le ((rank_spec y).2 _ ⟨fun z => c z ∨ z = y, ?_, .inr rfl, ?_, ?_⟩)
  · rintro a b (ha | rfl) (hb | rfl)
    · exact hc a b ha hb
    · exact .inl (le_trans (hle a ha) h.1)
    · exact .inr (le_trans (hle b hb) h.1)
    · exact .inl (le_refl _)
  · rintro z (hz | rfl)
    · exact le_trans (hle z hz) h.1
    · exact le_refl _
  · rw [card_insert hy, hk]

/-- The sets of constant rank are antichains. -/
theorem rank_level_antichain (i : Nat) : IsAntichain fun x : α => rank x = i := by
  intro x y hx hy h
  apply Classical.byContradiction
  intro hne
  exact absurd (rank_lt ⟨h, hne⟩) (by rw [hx, hy]; exact Nat.lt_irrefl _)

/-- The rank levels `1, ..., height α` cover the poset by antichains. -/
theorem covered_by_levels : CoveredBy (α := α) IsAntichain (height α) := by
  refine ⟨fun i x => rank x = i + 1, fun i _ => rank_level_antichain (i + 1), fun x => ?_⟩
  have h1 := rank_pos x
  have h2 := rank_le_height x
  exact ⟨rank x - 1, by omega, by omega⟩

variable (α) in
/-- **Mirsky's theorem.** In every finite poset the least number of antichains that cover it equals
the largest size of a chain. -/
theorem mirsky : antichainCoverNumber α = height α := by
  refine least_eq ⟨covered_by_levels, fun k hk => ?_⟩
  obtain ⟨c, hc, h⟩ := (height_spec (α := α)).1
  exact h ▸ chain_le_antichain_cover hk hc

end Mirsky

/-! ## Dilworth's theorem -/

section Dilworth
variable {α : Type u} [Poset α]

/-- A colouring of `s` with colours below `k` whose classes are chains. -/
def ChainColouring (s : α → Prop) (k : Nat) (f : α → Nat) : Prop :=
  (∀ x, s x → f x < k) ∧ ∀ x y, s x → s y → f x = f y → x ⊑ y ∨ y ⊑ x

/-- A cover by `k` chains is the same as a chain colouring with `k` colours. -/
theorem covered_iff_colouring {k : Nat} :
    CoveredBy (α := α) IsChain k ↔ ∃ f, ChainColouring (fun _ : α => True) k f := by
  constructor
  · rintro ⟨C, hC, hx⟩
    refine ⟨fun x => (hx x).choose, fun x _ => (hx x).choose_spec.1, fun x y _ _ e => ?_⟩
    have h1 := (hx x).choose_spec
    have h2 := (hx y).choose_spec
    simp only at e
    rw [← e] at h2
    exact hC _ h1.1 x y h1.2 h2.2
  · rintro ⟨f, hk, hf⟩
    exact ⟨fun i x => f x = i, fun i _ x y hx hy => hf x y trivial trivial (hx.trans hy.symm),
      fun x => ⟨f x, hk x trivial, rfl⟩⟩

theorem ChainColouring.antichain_inj {s a : α → Prop} {k : Nat} {f : α → Nat}
    (h : ChainColouring s k f) (ha : IsAntichain a) (hs : ∀ x, a x → s x) :
    ∀ x y, a x → a y → f x = f y → x = y := fun x y hx hy e =>
  (h.2 x y (hs x hx) (hs y hy) e).elim (ha x y hx hy) fun h => (ha y x hy hx h).symm

variable [Fintype α]

/-- A nonempty finite set of elements contains a maximal one. -/
theorem exists_maximal {s : α → Prop} {x₀ : α} (h₀ : s x₀) : ∃ x, s x ∧ ∀ y, s y → x ⊑ y → y = x := by
  have key : ∀ n x, s x → card (fun y => s y ∧ x ⊏ y) = n → ∃ x, s x ∧ ∀ y, s y → x ⊑ y → y = x := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro x hx hn
      by_cases h : ∃ y, s y ∧ x ⊏ y
      · obtain ⟨y, hy, hxy⟩ := h
        refine ih _ (hn ▸ ?_) y hy rfl
        exact card_lt (a := y) (fun z hz => ⟨hz.1, lt_of_lt_of_le hxy hz.2.1⟩) ⟨hy, hxy⟩
          fun h => lt_irrefl h.2
      · refine ⟨x, hx, fun y hy hxy => Classical.byContradiction fun hne => h ⟨y, hy, hxy, ?_⟩⟩
        exact fun e => hne e.symm
  exact key _ x₀ h₀ rfl

/-- **Galvin's induction.** Every finite set `s` of elements has a chain colouring and an antichain
of the same size `k`. -/
theorem dilworth_on : ∀ (n : Nat) (s : α → Prop), card s ≤ n →
    ∃ k f, ChainColouring s k f ∧ ∃ a, IsAntichain a ∧ (∀ x, a x → s x) ∧ card a = k := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs
    have he : ∀ x, ¬ s x := fun x hx => absurd (card_pos.2 ⟨x, hx⟩) (by omega)
    exact ⟨0, fun _ => 0, ⟨fun x hx => (he x hx).elim, fun x _ hx => (he x hx).elim⟩,
      fun _ => False, fun _ _ h => h.elim, fun _ h => h.elim, card_empty fun _ h => h⟩
  | succ n ih =>
    intro s hs
    by_cases he : ∃ x, s x
    case neg =>
      have he : ∀ x, ¬ s x := fun x hx => he ⟨x, hx⟩
      exact ⟨0, fun _ => 0, ⟨fun x hx => (he x hx).elim, fun x _ hx => (he x hx).elim⟩,
        fun _ => False, fun _ _ h => h.elim, fun _ h => h.elim, card_empty fun _ h => h⟩
    obtain ⟨_, h₀⟩ := he
    obtain ⟨m, hm, hmax⟩ := exists_maximal h₀
    have hc := card_erase hm
    obtain ⟨k, f, hf, a₀, ha₀, has₀, hk₀⟩ := ih (fun x => s x ∧ x ≠ m) (by omega)
    -- `big a`: an antichain of size `k` that avoids `m`
    let big : (α → Prop) → Prop := fun a => IsAntichain a ∧ (∀ x, a x → s x ∧ x ≠ m) ∧ card a = k
    have hits : ∀ a, big a → ∀ i, i < k → ∃ x, a x ∧ f x = i := fun a ha i hi =>
      colour_surj f (fun x hx => hf.1 x (ha.2.1 x hx)) (hf.antichain_inj ha.1 ha.2.1) ha.2.2 hi
    -- the highest element of each class that lies in a big antichain
    have htop : ∀ i, i < k → ∃ x, (f x = i ∧ ∃ a, big a ∧ a x) ∧
        ∀ y, f y = i → (∃ a, big a ∧ a y) → y ⊑ x := by
      intro i hi
      obtain ⟨y₀, hy₀, hfy₀⟩ := hits a₀ ⟨ha₀, has₀, hk₀⟩ i hi
      obtain ⟨x, hx, hxm⟩ := exists_maximal (s := fun x => f x = i ∧ ∃ a, big a ∧ a x)
        ⟨hfy₀, a₀, ⟨ha₀, has₀, hk₀⟩, hy₀⟩
      refine ⟨x, hx, fun y hy hay => ?_⟩
      obtain ⟨a, ha, hax⟩ := hx.2
      obtain ⟨b, hb, hby⟩ := hay
      rcases hf.2 x y (ha.2.1 x hax) (hb.2.1 y hby) (hx.1.trans hy.symm) with h | h
      · exact le_of_eq (hxm y ⟨hy, b, hb, hby⟩ h)
      · exact h
    let t : Nat → α := fun i => if h : i < k then (htop i h).choose else m
    have ht : ∀ i, i < k → (f (t i) = i ∧ ∃ a, big a ∧ a (t i)) ∧
        ∀ y, f y = i → (∃ a, big a ∧ a y) → y ⊑ t i := by
      intro i hi
      simp only [t, hi, ↓reduceDIte]
      exact (htop i hi).choose_spec
    have hts : ∀ i, i < k → s (t i) ∧ t i ≠ m := by
      intro i hi
      obtain ⟨a, ha, hx⟩ := (ht i hi).1.2
      exact ha.2.1 _ hx
    have hT : IsAntichain fun x => ∃ i, i < k ∧ x = t i := by
      rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ h
      obtain ⟨a, ha, hx⟩ := (ht j hj).1.2
      obtain ⟨y, hy, hfy⟩ := hits a ha i hi
      have h1 := (ht i hi).2 y hfy ⟨a, ha, hy⟩
      have h2 := ha.1 y _ hy hx (le_trans h1 h)
      exact le_antisymm h (h2 ▸ h1)
    have hTc : card (fun x => ∃ i, i < k ∧ x = t i) = k := by
      apply Nat.le_antisymm
      · refine card_le_of_colour f ?_ ?_
        · rintro _ ⟨i, hi, rfl⟩; rw [(ht i hi).1.1]; exact hi
        · rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ e
          rw [(ht i hi).1.1, (ht j hj).1.1] at e
          rw [e]
      · have := card_le_of_rel (s := fun _ : Fin k => True) (t := fun x => ∃ i, i < k ∧ x = t i)
          (fun i x => x = t i.1) (fun i _ => ⟨t i.1, ⟨i.1, i.2, rfl⟩, rfl⟩) fun i j x _ _ h h' => by
            have := congrArg f (h.symm.trans h')
            rw [(ht _ i.2).1.1, (ht _ j.2).1.1] at this
            exact Fin.ext this
        rwa [card_univ, size_fin] at this
    by_cases hcmp : ∃ i, i < k ∧ t i ⊑ m
    · -- remove the chain that consists of `m` and the part of class `i` below `t i`
      obtain ⟨i, hi, him⟩ := hcmp
      let K : α → Prop := fun x => x = m ∨ (s x ∧ x ≠ m ∧ f x = i ∧ x ⊑ t i)
      have hK : IsChain K := by
        rintro x y (rfl | hx) (rfl | hy)
        · exact .inl (le_refl _)
        · exact .inr (le_trans hy.2.2.2 him)
        · exact .inl (le_trans hx.2.2.2 him)
        · exact hf.2 x y ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ (hx.2.2.1.trans hy.2.2.1.symm)
      have hlt : card (fun x => s x ∧ ¬ K x) < card s :=
        card_lt (fun x hx => hx.1) hm fun h => h.2 (.inl rfl)
      obtain ⟨k', f', hf', b, hb, hbs, hbk⟩ := ih (fun x => s x ∧ ¬ K x) (by omega)
      have hbs' : ∀ x, b x → s x ∧ x ≠ m := fun x hx =>
        ⟨(hbs x hx).1, fun e => (hbs x hx).2 (.inl e)⟩
      have hle : k' ≤ k := hbk ▸ card_le_of_colour f (fun x hx => hf.1 x (hbs' x hx))
        (hf.antichain_inj hb hbs')
      have hne : k' ≠ k := by
        intro e
        have hbig : big b := ⟨hb, hbs', hbk.trans e⟩
        obtain ⟨y, hy, hfy⟩ := hits b hbig i hi
        exact (hbs y hy).2 (.inr ⟨(hbs' y hy).1, (hbs' y hy).2, hfy, (ht i hi).2 y hfy ⟨b, hbig, hy⟩⟩)
      refine ⟨k, fun x => if K x then k' else f' x, ⟨fun x hx => ?_, fun x y hx hy => ?_⟩,
        a₀, ha₀, fun x hx => (has₀ x hx).1, hk₀⟩
      · by_cases h : K x
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte]
          have := hf'.1 x ⟨hx, h⟩
          omega
      · by_cases h : K x <;> by_cases h' : K y <;> simp only [h, h', ↓reduceIte]
        · exact fun _ => hK x y h h'
        · intro e; exact absurd (hf'.1 y ⟨hy, h'⟩) (by omega)
        · intro e; exact absurd (hf'.1 x ⟨hx, h⟩) (by omega)
        · exact hf'.2 x y ⟨hx, h⟩ ⟨hy, h'⟩
    · -- `m` extends the antichain of top elements
      have hmT : ¬ ∃ i, i < k ∧ m = t i := fun ⟨i, hi, e⟩ => (hts i hi).2 e.symm
      refine ⟨k + 1, fun x => if x = m then k else f x, ⟨fun x hx => ?_, fun x y hx hy => ?_⟩,
        fun x => (∃ i, i < k ∧ x = t i) ∨ x = m, ?_, ?_, ?_⟩
      · by_cases h : x = m
        · simp [h]
        · simp only [h, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hf.1 x ⟨hx, h⟩)
      · by_cases h : x = m <;> by_cases h' : y = m <;> simp only [h, h', ↓reduceIte]
        · exact fun _ => .inl (le_refl _)
        · intro e; exact absurd (hf.1 y ⟨hy, h'⟩) (by omega)
        · intro e; exact absurd (hf.1 x ⟨hx, h⟩) (by omega)
        · exact hf.2 x y ⟨hx, h⟩ ⟨hy, h'⟩
      · rintro x y (hx | rfl) (hy | rfl) h
        · exact hT x y hx hy h
        · obtain ⟨i, hi, rfl⟩ := hx
          exact absurd ⟨i, hi, h⟩ hcmp
        · obtain ⟨i, hi, rfl⟩ := hy
          exact (hmax _ (hts i hi).1 h).symm
        · rfl
      · rintro x (⟨i, hi, rfl⟩ | rfl)
        · exact (hts i hi).1
        · exact hm
      · rw [card_insert (s := fun x => ∃ i, i < k ∧ x = t i) hmT, hTc]

variable (α) in
/-- **Dilworth's theorem.** In every finite poset the least number of chains that cover it equals
the largest size of an antichain. -/
theorem dilworth : chainCoverNumber α = width α := by
  obtain ⟨k, f, hf, a, ha, _, hk⟩ := dilworth_on (α := α) _ (fun _ => True) (Nat.le_refl _)
  have hcov : CoveredBy (α := α) IsChain k := covered_iff_colouring.2 ⟨f, hf⟩
  have h1 : chainCoverNumber α = k :=
    least_eq ⟨hcov, fun j hj => hk ▸ antichain_le_chain_cover hj ha⟩
  have h2 : width α = k := greatest_eq ⟨⟨a, ha, hk⟩, by
    rintro _ ⟨b, hb, rfl⟩; exact antichain_le_chain_cover hcov hb⟩
  rw [h1, h2]

/-- The cover in Dilworth's theorem is attained. -/
theorem covered_by_width : CoveredBy (α := α) IsChain (width α) := by
  obtain ⟨k, f, hf, a, ha, _, hk⟩ := dilworth_on (α := α) _ (fun _ => True) (Nat.le_refl _)
  have hcov : CoveredBy (α := α) IsChain k := covered_iff_colouring.2 ⟨f, hf⟩
  have : width α = k := greatest_eq ⟨⟨a, ha, hk⟩, by
    rintro _ ⟨b, hb, rfl⟩; exact antichain_le_chain_cover hcov hb⟩
  rwa [this]

/-- A chain and an antichain cover with equal size certify the height. -/
theorem height_certificate {k : Nat} {c : α → Prop} (hc : IsChain c) (hk : card c = k)
    (h : CoveredBy (α := α) IsAntichain k) : height α = k ∧ antichainCoverNumber α = k := by
  have : height α = k := greatest_eq ⟨⟨c, hc, hk⟩, by
    rintro _ ⟨d, hd, rfl⟩; exact chain_le_antichain_cover h hd⟩
  exact ⟨this, (mirsky α).trans this⟩

/-- An antichain and a chain cover with equal size certify the width. -/
theorem width_certificate {k : Nat} {a : α → Prop} (ha : IsAntichain a) (hk : card a = k)
    (h : CoveredBy (α := α) IsChain k) : width α = k ∧ chainCoverNumber α = k := by
  have : width α = k := greatest_eq ⟨⟨a, ha, hk⟩, by
    rintro _ ⟨d, hd, rfl⟩; exact antichain_le_chain_cover h hd⟩
  exact ⟨this, (dilworth α).trans this⟩

variable (α) in
/-- The size of a finite poset is at most its height times its width. -/
theorem size_le_height_mul_width : size α ≤ height α * width α := by
  obtain ⟨C, hC, hx⟩ := covered_by_levels (α := α)
  have key : ∀ k, (∀ i, i < k → IsAntichain (C i)) → card (fun x => ∃ i, i < k ∧ C i x) ≤ k * width α := by
    intro k
    induction k with
    | zero => intro _; rw [card_empty fun x ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)]; omega
    | succ k ih =>
      intro h
      have h1 : card (fun x => ∃ i, i < k + 1 ∧ C i x) ≤
          card (fun x => ∃ i, i < k ∧ C i x) + card (C k) := by
        refine Nat.le_trans (card_mono fun x ⟨i, hi, hix⟩ => ?_) (card_or_le _ _)
        by_cases e : i = k
        · exact .inr (e ▸ hix)
        · exact .inl ⟨i, by omega, hix⟩
      have h2 := ih fun i hi => h i (by omega)
      have h3 := (width_spec (α := α)).2 _ ⟨C k, h k (by omega), rfl⟩
      rw [Nat.succ_mul]
      omega
  rw [← card_univ]
  exact Nat.le_trans (card_mono fun x _ => hx x) (key _ hC)

end Dilworth

/-! ## The Erdős-Szekeres theorem -/

/-- The dominance order on the positions of a sequence: `i` is below `j` when `i ≤ j` and
`a i ⊑ a j`. -/
@[instance_reducible] def dominance {β : Type v} [Poset β] {n : Nat} (a : Fin n → β) :
    Poset (Fin n) where
  le i j := i.1 ≤ j.1 ∧ a i ⊑ a j
  le_refl _ := ⟨Nat.le_refl _, le_refl _⟩
  le_antisymm h h' := Fin.ext (Nat.le_antisymm h.1 h'.1)
  le_trans h h' := ⟨Nat.le_trans h.1 h'.1, le_trans h.2 h'.2⟩

/-- The members of a subset of `Fin n`, in increasing order. -/
theorem exists_sorted_list {n : Nat} (s : Fin n → Prop) :
    ∃ l : List (Fin n), l.Pairwise (· < ·) ∧ l.length = card s ∧ ∀ i, i ∈ l ↔ s i := by
  classical
  exact ⟨(List.finRange n).filter fun x => decide (s x), (List.pairwise_lt_finRange n).filter _, rfl,
    fun i => by simp [List.mem_filter]⟩

/-- **Erdős-Szekeres.** A sequence of more than `r * s` elements of a totally ordered set has a
weakly increasing subsequence of length `r + 1` or a strictly decreasing one of length `s + 1`.
The proof applies the height and width bound to the dominance order. -/
theorem erdos_szekeres {β : Type v} [Poset β] (htot : ∀ x y : β, x ⊑ y ∨ y ⊑ x) {n r s : Nat}
    (hn : r * s < n) (a : Fin n → β) :
    (∃ l : List (Fin n), l.length = r + 1 ∧ l.Pairwise fun i j => i < j ∧ a i ⊑ a j) ∨
    ∃ l : List (Fin n), l.length = s + 1 ∧ l.Pairwise fun i j => i < j ∧ a j ⊏ a i := by
  letI := dominance a
  have take : ∀ (m : Nat) (c : Fin n → Prop) (R : Fin n → Fin n → Prop), m ≤ card c →
      (∀ i j, i < j → c i → c j → R i j) → ∃ l : List (Fin n), l.length = m ∧ l.Pairwise R := by
    intro m c R hm hR
    obtain ⟨l, hl, hc, hmem⟩ := exists_sorted_list c
    refine ⟨l.take m, by rw [List.length_take]; omega, ?_⟩
    exact ((List.Pairwise.and_mem.1 hl).imp fun ⟨hi, hj, hij⟩ =>
      hR _ _ hij ((hmem _).1 hi) ((hmem _).1 hj)).sublist (List.take_sublist _ _)
  by_cases hh : r + 1 ≤ height (Fin n)
  · left
    obtain ⟨c, hc, hk⟩ := (height_spec (α := Fin n)).1
    refine take (r + 1) c _ (hk ▸ hh) fun i j hij hi hj => ⟨hij, ?_⟩
    rcases hc i j hi hj with h | h
    · exact h.2
    · exact absurd h.1 (Nat.not_le.2 hij)
  · right
    have h1 := size_le_height_mul_width (Fin n)
    rw [size_fin] at h1
    have h2 : s + 1 ≤ width (Fin n) := by
      apply Classical.byContradiction
      intro h2
      have := Nat.mul_le_mul (show height (Fin n) ≤ r by omega) (show width (Fin n) ≤ s by omega)
      omega
    obtain ⟨c, hc, hk⟩ := (width_spec (α := Fin n)).1
    refine take (s + 1) c _ (hk ▸ h2) fun i j hij hi hj => ⟨hij, ?_⟩
    have hne : ¬ a i ⊑ a j := fun h =>
      absurd (hc i j hi hj ⟨Nat.le_of_lt hij, h⟩) (fun e => by rw [e] at hij; exact Nat.lt_irrefl _ hij)
    exact ⟨(htot (a i) (a j)).resolve_left hne, fun e => hne (le_of_eq e.symm)⟩

/-- The natural numbers with their usual order. -/
@[instance_reducible] def natPoset : Poset Nat where
  le a b := a ≤ b
  le_refl := Nat.le_refl
  le_antisymm := Nat.le_antisymm
  le_trans := Nat.le_trans

/-- The sequence of `s` increasing blocks of length `r`, each block below the one before. -/
def blockSequence (r s : Nat) (i : Fin (r * s)) : Nat := (s - 1 - i.1 / r) * r + i.1 % r

/-- The bound is exact: `blockSequence r s` has length `r * s`, its increasing subsequences have
length at most `r`, and its decreasing ones have length at most `s`. -/
theorem erdos_szekeres_sharp (r s : Nat) :
    (∀ l : List (Fin (r * s)),
      (l.Pairwise fun i j => i < j ∧ blockSequence r s i ≤ blockSequence r s j) → l.length ≤ r) ∧
    ∀ l : List (Fin (r * s)),
      (l.Pairwise fun i j => i < j ∧ blockSequence r s j < blockSequence r s i) → l.length ≤ s := by
  have hq : ∀ i : Fin (r * s), 0 < r ∧ i.1 / r < s ∧ i.1 % r < r ∧ r * (i.1 / r) + i.1 % r = i.1 := by
    intro i
    have hr : 0 < r := Nat.pos_of_ne_zero fun h => by
      have h1 := i.2
      have h2 : r * s = 0 := by rw [h, Nat.zero_mul]
      omega
    exact ⟨hr, Nat.div_lt_of_lt_mul i.2, Nat.mod_lt _ hr, Nat.div_add_mod _ _⟩
  have hpig : ∀ (l : List (Fin (r * s))) (g : Fin (r * s) → Nat) (k : Nat), (∀ i, g i < k) →
      (l.map g).Nodup → l.length ≤ k := by
    intro l g k hg h
    have := h.length_le_of_subset (l₂ := List.range k) fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hg i)
    rwa [List.length_map, List.length_range] at this
  constructor
  · intro l hl
    refine hpig l (fun i => i.1 % r) r (fun i => (hq i).2.2.1) (List.pairwise_map.2 (hl.imp ?_))
    intro i j ⟨hij, hle⟩ e
    obtain ⟨hr, hi1, hi2, hi3⟩ := hq i
    obtain ⟨-, hj1, hj2, hj3⟩ := hq j
    have hij : i.1 < j.1 := hij
    have hlt : i.1 / r < j.1 / r := Nat.lt_of_not_le fun h => by
      have := Nat.mul_le_mul_left r h
      omega
    have h2 := Nat.mul_lt_mul_of_pos_right (show s - 1 - j.1 / r < s - 1 - i.1 / r by omega) hr
    simp only [blockSequence] at hle
    omega
  · intro l hl
    refine hpig l (fun i => i.1 / r) s (fun i => (hq i).2.1) (List.pairwise_map.2 (hl.imp ?_))
    intro i j ⟨hij, hlt⟩ e
    obtain ⟨hr, hi1, hi2, hi3⟩ := hq i
    obtain ⟨-, hj1, hj2, hj3⟩ := hq j
    have hij : i.1 < j.1 := hij
    simp only [blockSequence] at hlt
    rw [e] at hlt hi3
    omega

end OrderLatticeCombinatorics
