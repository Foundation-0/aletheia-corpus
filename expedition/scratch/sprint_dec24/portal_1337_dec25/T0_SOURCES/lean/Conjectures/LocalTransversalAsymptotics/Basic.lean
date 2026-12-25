import Mathlib.Tactic

/-!
# Local transversals: requests, costs and elementary tools

A request kills a vertex set by selecting an edge which misses it.  `Cost A c F` says that
at most `c` edges of `A` kill every set satisfying `F`.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

variable {V : Type*} [DecidableEq V]

/-- A property of `(T, k)` holding when `T` and `k / T` are both large. -/
def Ev (P : ℕ → ℕ → Prop) : Prop :=
  ∃ T0 q0 : ℕ, ∀ T k : ℕ, T0 ≤ T → q0 * T ≤ k → P T k

theorem Ev.of (T0 q0 : ℕ) {P : ℕ → ℕ → Prop}
    (h : ∀ T k : ℕ, T0 ≤ T → q0 * T ≤ k → P T k) : Ev P := ⟨T0, q0, h⟩

theorem Ev.and {P Q : ℕ → ℕ → Prop} (hP : Ev P) (hQ : Ev Q) :
    Ev fun T k => P T k ∧ Q T k := by
  obtain ⟨T1, q1, h1⟩ := hP
  obtain ⟨T2, q2, h2⟩ := hQ
  refine ⟨max T1 T2, max q1 q2, fun T k hT hk => ⟨h1 T k ?_ ?_, h2 T k ?_ ?_⟩⟩
  · exact le_trans (le_max_left _ _) hT
  · exact le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hk
  · exact le_trans (le_max_right _ _) hT
  · exact le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) hk

theorem Ev.mono {P Q : ℕ → ℕ → Prop} (hP : Ev P) (h : ∀ T k, P T k → Q T k) : Ev Q := by
  obtain ⟨T1, q1, h1⟩ := hP
  exact ⟨T1, q1, fun T k hT hk => h T k (h1 T k hT hk)⟩

/-- Large `T` and large ratio. -/
theorem Ev.large (a b : ℝ) : Ev fun T k => a ≤ (T : ℝ) ∧ b ≤ (k : ℝ) / T ∧ 1 ≤ T := by
  refine ⟨max ⌈a⌉₊ 1, ⌈b⌉₊, fun T k hT hk => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTa : ⌈a⌉₊ ≤ T := le_trans (le_max_left _ _) hT
  refine ⟨le_trans (Nat.le_ceil a) (by exact_mod_cast hTa), ?_, hT1⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  rw [le_div_iff₀ hTpos]
  have : (⌈b⌉₊ : ℝ) * T ≤ k := by exact_mod_cast hk
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil b) hTpos.le) this

theorem Ev.forall_lt {P : ℕ → ℕ → ℕ → Prop} (m : ℕ) (h : ∀ i, i < m → Ev (P i)) :
    Ev fun T k => ∀ i, i < m → P i T k := by
  induction m with
  | zero => exact ⟨0, 0, fun T k _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    refine ((ih fun i hi => h i (by omega)).and (h m (by omega))).mono ?_
    rintro T k ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h1 i hi
    · exact h2

/-- All edges have at most `k` vertices. -/
def RankLE (A : Set (Finset V)) (k : ℕ) : Prop := ∀ E ∈ A, E.card ≤ k

/-- Every set of at most `n` vertices is missed by some edge. -/
def NoCover (A : Set (Finset V)) (n : ℝ) : Prop :=
  ∀ S : Finset V, (S.card : ℝ) ≤ n → ∃ E ∈ A, Disjoint E S

/-- The edges missing `P`. -/
def avoid (A : Set (Finset V)) (P : Finset V) : Set (Finset V) := {E | E ∈ A ∧ Disjoint E P}

/-- The selected edges kill `t`. -/
def Kill (G : Finset (Finset V)) (t : Finset V) : Prop := ∃ E ∈ G, Disjoint E t

/-- At most `c` edges of `A` kill every set satisfying `F`. -/
def Cost (A : Set (Finset V)) (c : ℝ) (F : Finset V → Prop) : Prop :=
  ∃ G : Finset (Finset V), (∀ E ∈ G, E ∈ A) ∧ (G.card : ℝ) ≤ c ∧ ∀ t, F t → Kill G t

theorem avoid_rank {A : Set (Finset V)} {k : ℕ} (h : RankLE A k) (P : Finset V) :
    RankLE (avoid A P) k := fun E hE => h E hE.1

theorem avoid_noCover {A : Set (Finset V)} {n n' : ℝ} (h : NoCover A n) (P : Finset V)
    (hn : n' + P.card ≤ n) : NoCover (avoid A P) n' := by
  intro S hS
  have : ((S ∪ P).card : ℝ) ≤ n := by
    have h1 : ((S ∪ P).card : ℝ) ≤ S.card + P.card := by exact_mod_cast card_union_le S P
    linarith
  obtain ⟨E, hE, hd⟩ := h (S ∪ P) this
  rw [disjoint_union_right] at hd
  exact ⟨E, ⟨hE, hd.2⟩, hd.1⟩

theorem Kill.mono {G H : Finset (Finset V)} {t : Finset V} (h : Kill G t) (hGH : G ⊆ H) :
    Kill H t := by
  obtain ⟨E, hE, hd⟩ := h
  exact ⟨E, hGH hE, hd⟩

theorem Cost.weaken {A B : Set (Finset V)} {c d : ℝ} {F F' : Finset V → Prop}
    (h : Cost A c F) (hAB : ∀ E ∈ A, E ∈ B) (hcd : c ≤ d) (hF : ∀ t, F' t → F t) :
    Cost B d F' := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, fun E hE => hAB E (h1 E hE), le_trans h2 hcd, fun t ht => h3 t (hF t ht)⟩

theorem Cost.mono {A : Set (Finset V)} {c d : ℝ} {F : Finset V → Prop}
    (h : Cost A c F) (hcd : c ≤ d) : Cost A d F :=
  h.weaken (fun _ h => h) hcd fun _ h => h

theorem Cost.add {A : Set (Finset V)} {c d : ℝ} {F F' H : Finset V → Prop}
    (h : Cost A c F) (h' : Cost A d F') (hH : ∀ t, H t → F t ∨ F' t) : Cost A (c + d) H := by
  classical
  obtain ⟨G, h1, h2, h3⟩ := h
  obtain ⟨G', h1', h2', h3'⟩ := h'
  refine ⟨G ∪ G', fun E hE => ?_, ?_, fun t ht => ?_⟩
  · rcases mem_union.1 hE with hE | hE
    exacts [h1 E hE, h1' E hE]
  · have : ((G ∪ G').card : ℝ) ≤ G.card + G'.card := by exact_mod_cast card_union_le G G'
    linarith
  · rcases hH t ht with ht | ht
    exacts [(h3 t ht).mono subset_union_left, (h3' t ht).mono subset_union_right]

theorem Cost.biUnion {ι : Type*} {A : Set (Finset V)} (I : Finset ι) (c : ι → ℝ)
    (F : ι → Finset V → Prop) (H : Finset V → Prop) (h : ∀ i ∈ I, Cost A (c i) (F i))
    (hH : ∀ t, H t → ∃ i ∈ I, F i t) : Cost A (∑ i ∈ I, c i) H := by
  classical
  choose! G h1 h2 h3 using h
  refine ⟨I.biUnion G, fun E hE => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨i, hi, hE⟩ := mem_biUnion.1 hE
    exact h1 i hi E hE
  · have : ((I.biUnion G).card : ℝ) ≤ ∑ i ∈ I, ((G i).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    exact this.trans (sum_le_sum h2)
  · obtain ⟨i, hi, hF⟩ := hH t ht
    exact (h3 i hi t hF).mono (subset_biUnion_of_mem G hi)

theorem Cost.biUnion_const {ι : Type*} {A : Set (Finset V)} (I : Finset ι) (c n : ℝ)
    (hc : 0 ≤ c) (hn : (I.card : ℝ) ≤ n)
    (F : ι → Finset V → Prop) (H : Finset V → Prop) (h : ∀ i ∈ I, Cost A c (F i))
    (hH : ∀ t, H t → ∃ i ∈ I, F i t) : Cost A (n * c) H := by
  refine (Cost.biUnion I (fun _ => c) F H h hH).mono ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hc

/-- One edge kills every set which it misses. -/
theorem Cost.single {A : Set (Finset V)} {E : Finset V} (hE : E ∈ A) {F : Finset V → Prop}
    (hF : ∀ t, F t → Disjoint E t) : Cost A 1 F := by
  refine ⟨{E}, ?_, by simp, fun t ht => ⟨E, mem_singleton_self E, hF t ht⟩⟩
  intro E' hE'
  rw [mem_singleton] at hE'
  exact hE' ▸ hE

/-! ## Chunks -/

/-- The `i`-th block of at most `c` elements of `S`. -/
noncomputable def chunk (c : ℕ) (S : Finset V) (i : ℕ) : Finset V :=
  ((S.toList.drop (i * c)).take c).toFinset

/-- The number of blocks. -/
def cnt (c : ℕ) (S : Finset V) : ℕ := S.card / c + 1

theorem chunk_subset (c : ℕ) (S : Finset V) (i : ℕ) : chunk c S i ⊆ S := by
  intro x hx
  rw [chunk, List.mem_toFinset] at hx
  exact mem_toList.1 (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem card_chunk_le (c : ℕ) (S : Finset V) (i : ℕ) : (chunk c S i).card ≤ c :=
  le_trans (List.toFinset_card_le _) (List.length_take_le _ _)

theorem mem_chunk_iff {c : ℕ} {S : Finset V} {i : ℕ} {x : V} :
    x ∈ chunk c S i ↔ ∃ j, j < c ∧ S.toList[i * c + j]? = some x := by
  rw [chunk, List.mem_toFinset, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [List.getElem?_take] at hj
    split_ifs at hj with h
    rw [List.getElem?_drop] at hj
    exact ⟨j, h, hj⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by rw [List.getElem?_take, ite_eq_left hj, List.getElem?_drop]; exact h⟩

theorem exists_mem_chunk {c : ℕ} (hc : 0 < c) {S : Finset V} {x : V} (hx : x ∈ S) :
    ∃ i ∈ range (cnt c S), x ∈ chunk c S i := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (mem_toList.2 hx)
  have hlt : n < S.card := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hn
    simpa using h
  refine ⟨n / c, ?_, mem_chunk_iff.2 ⟨n % c, Nat.mod_lt _ hc, ?_⟩⟩
  · rw [mem_range, cnt, Nat.lt_succ_iff]
    exact Nat.div_le_div_right hlt.le
  · rwa [Nat.div_add_mod']

theorem chunk_disjoint {c : ℕ} {S : Finset V} {i j : ℕ} (h : i ≠ j) :
    Disjoint (chunk c S i) (chunk c S j) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, h1⟩ := mem_chunk_iff.1 hx
  obtain ⟨b, hb, h2⟩ := mem_chunk_iff.1 hy
  obtain ⟨l1, -⟩ := List.getElem?_eq_some_iff.1 h1
  have key : i * c + a = j * c + b :=
    ((nodup_toList S).getElem?_inj l1).1 (h1.trans h2.symm)
  apply h
  have hc : 0 < c := by omega
  have e : ∀ i a, a < c → (i * c + a) / c = i := by
    intro i a ha
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [← e i a ha, key, e j b hb]

theorem cnt_le (c : ℕ) (hc : 0 < c) (S : Finset V) (x : ℝ) (hx : 0 < x) (hcx : x ≤ c + 1) :
    (cnt c S : ℝ) ≤ 2 * S.card / x + 1 := by
  unfold cnt
  push_cast
  have h1 : ((S.card / c : ℕ) : ℝ) ≤ (S.card : ℝ) / c := Nat.cast_div_le
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : (S.card : ℝ) / c ≤ 2 * S.card / x := by
    rw [div_le_div_iff₀ (by linarith) hx]
    have : x ≤ 2 * c := by linarith
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) S.card)
    linarith
  linarith

/-- Blocks of size about `y`. -/
theorem exists_blocks (S : Finset V) (y : ℝ) (hy : 1 ≤ y) :
    ∃ (n : ℕ) (f : ℕ → Finset V), (n : ℝ) ≤ 2 * S.card / y + 1 ∧
      (∀ i, f i ⊆ S) ∧ (∀ i, ((f i).card : ℝ) ≤ y) ∧ ∀ x ∈ S, ∃ i ∈ range n, x ∈ f i := by
  have hc : 0 < ⌊y⌋₊ := Nat.floor_pos.2 hy
  refine ⟨cnt ⌊y⌋₊ S, chunk ⌊y⌋₊ S, ?_, chunk_subset _ _, fun i => ?_, fun x hx => ?_⟩
  · exact cnt_le _ hc S y (by linarith) (Nat.lt_floor_add_one y).le
  · exact le_trans (by exact_mod_cast card_chunk_le _ _ _) (Nat.floor_le (by linarith))
  · exact exists_mem_chunk hc hx

/-! ## The elementary bound -/

/-- All sets of at most `s` vertices cost `O(q ^ s)`. -/
theorem elementary (s : ℕ) : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
    Ev fun T k => ∀ (V : Type) [DecidableEq V] (A : Set (Finset V)), RankLE A k →
      NoCover A (θ * T) → Cost A (C * ((k : ℝ) / T) ^ s) fun t => t.card ≤ s := by
  induction s with
  | zero =>
    intro θ hθ
    refine ⟨1, zero_le_one, 0, 0, fun T k _ _ V _ A _ hA => ?_⟩
    have h0 : (((∅ : Finset V).card : ℕ) : ℝ) ≤ θ * T := by
      simpa using mul_nonneg hθ.le (Nat.cast_nonneg T)
    obtain ⟨E, hE, -⟩ := hA ∅ h0
    rw [pow_zero, mul_one]
    refine Cost.single hE fun t ht => ?_
    rw [card_eq_zero.1 (Nat.le_zero.1 ht)]
    exact disjoint_empty_right E
  | succ s ih =>
    intro θ hθ
    obtain ⟨C, hC, hE⟩ := ih (θ / 2) (by linarith)
    refine ⟨1 + (4 / θ + 1) * C, by positivity, ?_⟩
    refine (hE.and (Ev.large (2 / θ) 1)).mono ?_
    rintro T k ⟨hrec, hT, hq, hT1⟩ V _ A hA hN
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
    have hθT : 2 ≤ θ * T := by
      have := mul_le_mul_of_nonneg_left hT hθ.le
      rwa [mul_div_cancel₀ _ hθ.ne'] at this
    have h0 : (((∅ : Finset V).card : ℕ) : ℝ) ≤ θ * T := by simpa using by linarith
    obtain ⟨E, hEA, -⟩ := hN ∅ h0
    obtain ⟨n, f, hn, -, hf, hcov⟩ := exists_blocks E (θ * T / 2) (by linarith)
    set q : ℝ := (k : ℝ) / T with hqdef
    have hq0 : 0 ≤ q := le_trans zero_le_one hq
    have hEk : (E.card : ℝ) ≤ k := by exact_mod_cast hA E hEA
    have hn' : (n : ℝ) ≤ (4 / θ + 1) * q := by
      have h1 : 2 * (E.card : ℝ) / (θ * T / 2) ≤ 4 / θ * q := by
        have e : 4 / θ * q = 2 * (k : ℝ) / (θ * T / 2) := by
          rw [hqdef]; field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (4 / θ + 1) * q = 4 / θ * q + q := by ring
      linarith
    have hblocks : Cost A (n * (C * q ^ s)) fun t => ∃ i ∈ range n, ∃ x ∈ f i, x ∈ t ∧
        t.card ≤ s + 1 := by
      refine Cost.biUnion_const (range n) (C * q ^ s) n (by positivity) (by simp)
        (fun i t => ∃ x ∈ f i, x ∈ t ∧ t.card ≤ s + 1) _ (fun i _ => ?_) fun t ht => ht
      have hP : θ / 2 * T + (f i).card ≤ θ * T := by
        have := hf i; linarith
      obtain ⟨G, h1, h2, h3⟩ := hrec V (avoid A (f i)) (avoid_rank hA _) (avoid_noCover hN _ hP)
      refine ⟨G, fun e he => (h1 e he).1, h2, fun t ⟨x, hx, hxt, ht⟩ => ?_⟩
      have hcard : (t.erase x).card ≤ s := by rw [card_erase_of_mem hxt]; omega
      obtain ⟨e, he, hd⟩ := h3 _ hcard
      refine ⟨e, he, disjoint_left.2 fun y hye hyt => ?_⟩
      by_cases hyx : y = x
      · exact disjoint_left.1 (h1 e he).2 hye (hyx ▸ hx)
      · exact disjoint_left.1 hd hye (mem_erase.2 ⟨hyx, hyt⟩)
    have h1 : Cost A 1 fun t => Disjoint E t := Cost.single hEA fun t ht => ht
    refine (h1.add hblocks fun t ht => ?_).mono ?_
    · by_cases hd : Disjoint E t
      · exact Or.inl hd
      · obtain ⟨x, hxE, hxt⟩ := not_disjoint_iff.1 hd
        obtain ⟨i, hi, hx⟩ := hcov x hxE
        exact Or.inr ⟨i, hi, x, hx, hxt, ht⟩
    · have hqs : 1 ≤ q ^ (s + 1) := one_le_pow₀ hq
      have h2 : (n : ℝ) * (C * q ^ s) ≤ (4 / θ + 1) * C * q ^ (s + 1) := by
        have := mul_le_mul_of_nonneg_right hn' (show 0 ≤ C * q ^ s by positivity)
        refine this.trans_eq (by rw [pow_succ]; ring)
      have h3 : (1 + (4 / θ + 1) * C) * q ^ (s + 1)
          = q ^ (s + 1) + (4 / θ + 1) * C * q ^ (s + 1) := by ring
      linarith

/-! ## Two counting tools -/

/-- A greedy cover: if every `y ∈ H` lies in at least a fraction `l` of the sets indexed by `I`,
some `s` indices miss at most `(1 - l) ^ s * |H|` points. -/
theorem greedy {α ι : Type*} [DecidableEq α] [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (N : α → Finset ι)
    (l : ℝ) (hl1 : l ≤ 1) (s : ℕ) : ∀ H : Finset α,
    (∀ y ∈ H, N y ⊆ I ∧ l * I.card ≤ (N y).card) →
    ∃ J : List ι, J.length ≤ s ∧ (∀ i ∈ J, i ∈ I) ∧
      ((H.filter fun y => ∀ i ∈ J, i ∉ N y).card : ℝ) ≤ (1 - l) ^ s * H.card := by
  classical
  induction s with
  | zero =>
    intro H _
    refine ⟨[], le_rfl, by simp, ?_⟩
    simp
  | succ s ih =>
    intro H hH
    have hIpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
    have hsum : ∑ i ∈ I, ((H.filter fun y => i ∈ N y).card : ℝ)
        = ∑ y ∈ H, ((N y).card : ℝ) := by
      have : ∑ i ∈ I, (H.filter fun y => i ∈ N y).card
          = ∑ y ∈ H, (I.filter fun i => i ∈ N y).card := by
        simp only [card_filter]
        exact sum_comm
      have e : ∀ y ∈ H, (I.filter fun i => i ∈ N y) = N y := by
        intro y hy
        rw [filter_mem_eq_inter, inter_eq_right.2 (hH y hy).1]
      have e' : ∑ y ∈ H, (I.filter fun i => i ∈ N y).card = ∑ y ∈ H, (N y).card :=
        sum_congr rfl fun y hy => by rw [e y hy]
      rw [e'] at this
      exact_mod_cast this
    have hbest : ∃ i ∈ I, l * H.card ≤ ((H.filter fun y => i ∈ N y).card : ℝ) := by
      refine exists_le_of_sum_le hI ?_
      rw [hsum, sum_const, nsmul_eq_mul]
      have : ∑ _y ∈ H, l * (I.card : ℝ) ≤ ∑ y ∈ H, ((N y).card : ℝ) :=
        sum_le_sum fun y hy => (hH y hy).2
      rw [sum_const, nsmul_eq_mul] at this
      linarith
    obtain ⟨i, hi, hbi⟩ := hbest
    set H' := H.filter fun y => i ∉ N y with hH'
    have hH'card : (H'.card : ℝ) ≤ (1 - l) * H.card := by
      have := card_filter_add_card_filter_not (s := H) (fun y => i ∈ N y)
      have : ((H.filter fun y => i ∈ N y).card : ℝ) + H'.card = H.card := by
        exact_mod_cast this
      linarith
    obtain ⟨J, hJ, hJI, hrest⟩ := ih H' fun y hy => hH y (mem_of_mem_filter y hy)
    refine ⟨i :: J, by simpa using hJ, by simpa [hi] using hJI, ?_⟩
    have e : (H.filter fun y => ∀ j ∈ i :: J, j ∉ N y)
        = H'.filter fun y => ∀ j ∈ J, j ∉ N y := by
      rw [hH', filter_filter]
      exact filter_congr fun y _ => by simp
    rw [e]
    calc ((H'.filter fun y => ∀ j ∈ J, j ∉ N y).card : ℝ)
        ≤ (1 - l) ^ s * H'.card := hrest
      _ ≤ (1 - l) ^ s * ((1 - l) * H.card) :=
          mul_le_mul_of_nonneg_left hH'card (pow_nonneg (by linarith) s)
      _ = (1 - l) ^ (s + 1) * H.card := by rw [pow_succ]; ring

/-- Union bound with its second-order correction. -/
theorem sum_card_le_card_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α] (I : Finset ι)
    (A : ι → Finset α) :
    ∑ i ∈ I, (A i).card ≤ (I.biUnion A).card
      + ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else (A i ∩ A j).card := by
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [sum_insert ha, biUnion_insert]
    have h1 := card_union_add_card_inter (A a) (I.biUnion A)
    have h2 : (A a ∩ I.biUnion A).card ≤ ∑ j ∈ I, (A a ∩ A j).card := by
      rw [inter_biUnion]
      exact card_biUnion_le
    have h3 : ∑ j ∈ I, (A a ∩ A j).card
        ≤ ∑ j ∈ insert a I, if a = j then 0 else (A a ∩ A j).card := by
      rw [sum_insert ha, ite_eq_left rfl, zero_add]
      refine le_of_eq (sum_congr rfl fun j hj => ?_)
      rw [ite_eq_right]
      rintro rfl
      exact ha hj
    have h4 : (∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else (A i ∩ A j).card)
        ≤ ∑ i ∈ I, ∑ j ∈ insert a I, if i = j then 0 else (A i ∩ A j).card :=
      sum_le_sum fun i _ => sum_le_sum_of_subset (subset_insert _ _)
    rw [sum_insert ha (f := fun i => ∑ j ∈ insert a I, if i = j then 0 else (A i ∩ A j).card)]
    omega

end LocalTransversalAsymptotics
