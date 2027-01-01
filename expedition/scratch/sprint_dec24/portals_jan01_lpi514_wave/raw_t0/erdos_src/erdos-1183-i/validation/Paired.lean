import Erdos1183.Universal
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Max

/-!
## An optimal all-prefix witness for the paired rank problem

The two colours are maximized independently. We follow the paired
statistic used by Bhattacharjee, Mandal and Bhattacharya and the
normalization of Uyar's Theorem 2. No theorem about the paired
optimum is assumed here.

The auxiliary arguments use a shared endpoint in the concatenation
of two intervals and a maximum of the excess of a prefix. The solution
of 1183(i) above is independent of this file.
-/

namespace Erdos1183.Paired
open Finset Filter
open scoped Classical Topology
noncomputable section

abbrev Word := ℕ → Bool
abbrev Family (n : ℕ) := Finset (Finset (Fin n))
def shift (w : Word) (n : ℕ) : Word := fun i => w (n+i)

variable {n m : ℕ} {w u : Word} {b : Bool}

def Valid (w : Word) (b : Bool) (L : Family n) : Prop :=
  Explicit.closed L ∧ ∀ S ∈ L, w S.card = b

def sizes (w : Word) (n : ℕ) (b : Bool) : Set ℕ :=
  {k | ∃ L : Family n, Valid w b L ∧ L.card = k}

def best (w : Word) (n : ℕ) (b : Bool) := sSup (sizes w n b)
def score (w : Word) (n : ℕ) := best w n true + best w n false
def optimum (n : ℕ) := sInf (Set.range fun w => score w n)

theorem bounded (w : Word) (n : ℕ) (b : Bool) : BddAbove (sizes w n b) := by
  refine ⟨Fintype.card (Finset (Fin n)),?_⟩
  rintro k ⟨L,_,rfl⟩
  exact L.card_le_univ

theorem attained (w : Word) (n : ℕ) (b : Bool) :
    ∃ L : Family n, Valid w b L ∧ L.card = best w n b := by
  have ne : (sizes w n b).Nonempty := ⟨0,∅,by simp [Valid,Explicit.closed],rfl⟩
  exact Nat.sSup_mem ne (bounded w n b)

theorem Valid.le {L : Family n} (h : Valid w b L) :
    L.card ≤ best w n b :=
  le_csSup (bounded w n b) ⟨L,h,rfl⟩

theorem optimal (n : ℕ) : ∃ w, score w n = optimum n :=
  Nat.sInf_mem (Set.range_nonempty (fun w => score w n))

theorem optimum_le (w : Word) (n : ℕ) : optimum n ≤ score w n :=
  Nat.sInf_le (Set.mem_range_self (f := fun x => score x n) w)

theorem score_pos (w : Word) (n : ℕ) : 1 ≤ score w n := by
  have h : Valid w (w 0) ({∅} : Family n) := by simp [Valid,Explicit.closed]
  have g := h.le
  rw [card_singleton] at g
  unfold score
  cases hw : w 0 <;> rw [hw] at g <;> omega

theorem best_le_of_agree (h : ∀ k ≤ n, w k = u k) (b : Bool) :
    best w n b ≤ best u n b := by
  obtain ⟨L,hl,he⟩ := attained w n b
  rw [← he]
  apply Valid.le
  refine ⟨hl.1,fun S hs => ?_⟩
  have hc : S.card ≤ n := by simpa using S.card_le_univ
  exact (h _ hc).symm.trans (hl.2 _ hs)

theorem score_congr (h : ∀ k ≤ n, w k = u k) : score w n = score u n := by
  have hr : ∀ k ≤ n, u k = w k := fun k hk => (h k hk).symm
  exact le_antisymm (Nat.add_le_add (best_le_of_agree h _) (best_le_of_agree h _))
    (Nat.add_le_add (best_le_of_agree hr _) (best_le_of_agree hr _))

/-! Embed the first interval below the separating set and the second above it. -/

def base (n m : ℕ) : Finset (Fin (n+m)) :=
  (univ : Finset (Fin n)).map (Fin.castAddEmb m)

def left (m : ℕ) (A : Finset (Fin n)) : Finset (Fin (n+m)) :=
  A.map (Fin.castAddEmb m)

def right (n : ℕ) (B : Finset (Fin m)) : Finset (Fin (n+m)) :=
  base n m ∪ B.map (Fin.natAddEmb n)

theorem base_card (n m : ℕ) : (base n m).card = n := by simp [base]

theorem disjoint_base (B : Finset (Fin m)) :
    Disjoint (base n m) (B.map (Fin.natAddEmb n)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,he⟩ := mem_map.mp hy
  have hg : n+j.val = i.val := congrArg Fin.val he
  omega

theorem right_card (n : ℕ) (B : Finset (Fin m)) : (right n B).card = n + B.card := by
  rw [right,card_union_of_disjoint (disjoint_base B),base_card,card_map]

theorem right_inj (n m : ℕ) : Function.Injective (@right m n) := by
  intro A B he
  have test (S : Finset (Fin m)) (x : Fin m) : Fin.natAddEmb n x ∈ right n S ↔ x ∈ S := by
    have hn : Fin.natAddEmb n x ∉ base n m :=
      fun h => disjoint_left.mp (disjoint_base ({x} : Finset (Fin m))) h
        (mem_map.mpr ⟨x,mem_singleton_self _,rfl⟩)
    rw [right,mem_union,Finset.mem_map',or_iff_right hn]
  ext x
  rw [← test,he,test]

theorem valid_left {L : Family n} (h : Valid w b L) (m : ℕ) :
    Valid w b (L.image (left m)) := by
  constructor
  · intro A ha B hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hb
    exact ⟨mem_image.mpr ⟨S ∪ T,(h.1 _ hs _ ht).1,map_union _ _⟩,
      mem_image.mpr ⟨S ∩ T,(h.1 _ hs _ ht).2,map_inter _ _⟩⟩
  · intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    simpa [left] using h.2 S hs

theorem valid_right {L : Family m} (h : Valid (shift w n) b L) :
    Valid w b (L.image (right n)) := by
  constructor
  · intro A ha B hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hb
    refine ⟨mem_image.mpr ⟨S ∪ T,(h.1 _ hs _ ht).1,?_⟩,
      mem_image.mpr ⟨S ∩ T,(h.1 _ hs _ ht).2,?_⟩⟩
    · unfold right
      rw [map_union,union_union_distrib_left]
    · unfold right
      rw [map_inter,union_inter_distrib_left]
  · intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    rw [right_card]
    exact h.2 S hs

theorem valid_union {A B : Family n} (ha : Valid w b A) (hb : Valid w b B)
    (hc : ∀ S ∈ A, ∀ T ∈ B, S ⊆ T) : Valid w b (A ∪ B) := by
  constructor
  · intro S hs T ht
    rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht
    · exact ⟨mem_union_left _ (ha.1 _ hs _ ht).1,mem_union_left _ (ha.1 _ hs _ ht).2⟩
    · rw [union_eq_right.mpr (hc S hs T ht),inter_eq_left.mpr (hc S hs T ht)]
      exact ⟨mem_union_right _ ht,mem_union_left _ hs⟩
    · rw [union_eq_left.mpr (hc T ht S hs),inter_eq_right.mpr (hc T ht S hs)]
      exact ⟨mem_union_right _ hs,mem_union_left _ ht⟩
    · exact ⟨mem_union_right _ (hb.1 _ hs _ ht).1,mem_union_right _ (hb.1 _ hs _ ht).2⟩
  · intro S hs
    exact (mem_union.mp hs).elim (ha.2 S) (hb.2 S)

theorem best_glue (w : Word) (n m : ℕ) (b : Bool) :
    best w n b + best (shift w n) m b ≤ best w (n+m) b + if w n = b then 1 else 0 := by
  obtain ⟨A,hA,eA⟩ := attained w n b
  obtain ⟨B,hB,eB⟩ := attained (shift w n) m b
  let U := A.image (left m)
  let V := B.image (right n)
  have hu : Valid w b U := valid_left hA m
  have hv : Valid w b V := valid_right hB
  have hl (S) (h : S ∈ U) : S ⊆ base n m := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact map_subset_map.mpr (subset_univ _)
  have hr (T) (h : T ∈ V) : base n m ⊆ T := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact subset_union_left
  have hc := (valid_union hu hv fun S hs T ht => (hl S hs).trans (hr T ht)).le
  have hi : (U ∩ V).card ≤ if w n = b then 1 else 0 := by
    have eq (S) (h : S ∈ U ∩ V) : S = base n m :=
      Subset.antisymm (hl S (mem_inter.mp h).1) (hr S (mem_inter.mp h).2)
    split
    · exact card_le_one.mpr fun _ hs _ ht => (eq _ hs).trans (eq _ ht).symm
    · next h =>
      refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun S hs => ?_))
      have he := hu.2 S (mem_inter.mp hs).1
      rw [eq S hs,base_card] at he
      exact h he
  have hs := Nat.add_le_add hc hi
  rw [card_union_add_card_inter] at hs
  have eu : U.card = A.card := card_image_of_injective _ (map_injective _)
  have ev : V.card = B.card := card_image_of_injective _ (right_inj n m)
  rwa [eu,ev,eA,eB] at hs

theorem glue (w : Word) (n m : ℕ) :
    score w n + score (shift w n) m ≤ score w (n+m) + 1 := by
  have ht := best_glue w n m true
  have hf := best_glue w n m false
  unfold score
  cases h : w n <;> simp only [h, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at ht hf <;> omega


theorem score_mono (w : Word) : Monotone (score w) := by
  intro n N hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have ha := glue w n m
  have hb := score_pos (shift w n) m
  omega

/-! A slope with finite additive loss for all finite optima is achievable
on every prefix of one infinite word, with only the shared endpoint lost. -/

theorem cut {C B ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (h : ∀ N, ∃ w, (score w N : ℝ) ≤ C*N + B) (m : ℕ) :
    ∃ w, ∀ n ≤ m, (score w n : ℝ) ≤ (C+ε)*n+1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((C+ε)*m+B)/ε)
  have hN' := (div_lt_iff₀ he).mp hN
  obtain ⟨w,hw⟩ := h N
  let E (j : ℕ) := (score w j : ℝ) - (C+ε)*j
  have h₀ : 0 ∈ range (N+1) := mem_range.mpr (by omega)
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ E ⟨0,h₀⟩
  have hj' : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp : 0 ≤ E j := le_trans (by simp [E]) (hmax _ h₀)
  have hs : (score w j : ℝ) ≤ score w N := Nat.cast_le.mpr (score_mono w hj')
  have room : j+m ≤ N := by
    by_contra hh
    have ha : (N : ℝ) ≤ (j : ℝ)+m := by exact_mod_cast (le_of_not_ge hh)
    have hb := mul_le_mul_of_nonneg_left ha (add_nonneg hc he.le)
    unfold E at hp
    linarith only [hp,hb,hN',hs,hw]
  refine ⟨shift w j,?_⟩
  intro n hn
  have hh := hmax (j+n) (mem_range.mpr (by omega))
  unfold E at hh
  rw [Nat.cast_add] at hh
  have hd : (score w j : ℝ) + score (shift w j) n ≤ score w (j+n) + (1:ℝ) := by
    exact_mod_cast glue w j n
  linarith only [hh,hd]

theorem all_prefixes {C B : ℝ} (hc : 0 ≤ C)
    (h : ∀ N, ∃ w, (score w N : ℝ) ≤ C*N + B) :
    ∃ w, ∀ n, (score w n : ℝ) ≤ C*n + 1 := by
  have H (m : ℕ) : ∃ w, ∀ n ≤ m, (score w n : ℝ) ≤ (C+1/((m:ℝ)+1))*n+1 :=
    cut hc (by positivity) h m
  choose ws hw using H
  obtain ⟨w,φ,hs,hl⟩ := CompactSpace.tendsto_subseq ws
  refine ⟨w,fun n => ?_⟩
  have stable : ∀ᶠ j in atTop, ∀ i : Fin (n+1), ws (φ j) i = w i := by
    refine eventually_all.mpr fun i => ?_
    have hm : {w i} ∈ 𝓝 (w i) := mem_nhds_discrete.mpr rfl
    exact (tendsto_pi_nhds.mp hl (i:ℕ)) hm
  by_contra! bad
  let δ := (score w n : ℝ) - (C*n+1)
  have hd : 0 < δ := sub_pos.mpr bad
  obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/δ)
  obtain ⟨j,hj,hn,hjk⟩ :=
    (stable.and ((eventually_ge_atTop n).and (eventually_ge_atTop k))).exists
  have hδ : (1 / ((φ j:ℝ)+1))*n < δ := by
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm δ]
    apply (div_lt_iff₀ hd).mp
    exact hk.trans ((Nat.cast_le.mpr (hjk.trans (hs.id_le _))).trans_lt
      (lt_add_one _))
  have eq : score (ws (φ j)) n = score w n :=
    score_congr fun i hi => hj ⟨i,by omega⟩
  have hb := hw (φ j) n (hn.trans (hs.id_le _))
  rw [eq,add_mul] at hb
  unfold δ at hδ
  linarith only [hb,hδ]


/-! The normalized paired rank supremum in Uyar's Theorem 2. -/

def normalized (n : ℕ) : ℝ := optimum n / ((n:ℝ)+1)
def gamma : ℝ := sSup (Set.range normalized)

theorem finite_bound : ∃ K : ℕ, ∀ n : ℕ, optimum n ≤ K*(n+1) := by
  obtain ⟨C,w,hw⟩ := one_rank_colouring
  refine ⟨C+C,fun n => (optimum_le w n).trans ?_⟩
  have hh (b : Bool) : best w n b ≤ C*(n+1) := by
    obtain ⟨L,hL,he⟩ := attained w n b
    rw [← he]
    exact hw n L b hL.2 hL.1
  rw [Nat.add_mul]
  exact Nat.add_le_add (hh true) (hh false)

theorem normalized_bounded : BddAbove (Set.range normalized) := by
  obtain ⟨K,hK⟩ := finite_bound
  refine ⟨(K : ℝ),?_⟩
  rintro x ⟨n,rfl⟩
  unfold normalized
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hK n)

theorem normalized_le (n : ℕ) : normalized n ≤ gamma :=
  le_csSup normalized_bounded (Set.mem_range_self n)

theorem optimum_bound (n : ℕ) : (optimum n : ℝ) ≤ gamma * n + gamma := by
  have h : (optimum n : ℝ) ≤ gamma * ((n:ℝ)+1) :=
    (div_le_iff₀ (by positivity)).mp (normalized_le n)
  rwa [mul_add,mul_one] at h

theorem gamma_nonneg : 0 ≤ gamma :=
  le_trans (by unfold normalized; positivity) (normalized_le 0)

/-- One rank colouring attains the optimal paired coefficient with
a single shared endpoint on each prefix, simultaneously for every n. -/
theorem sharp_prefixes :
    ∃ w : Word, ∀ n : ℕ, (score w n : ℝ) ≤ gamma*n + 1 := by
  apply all_prefixes (B := gamma) gamma_nonneg
  intro n
  obtain ⟨w,hw⟩ := optimal n
  exact ⟨w,hw.symm ▸ optimum_bound n⟩

theorem sharp_families :
    ∃ w : Word, ∀ n : ℕ, ∀ R B : Family n, Explicit.closed R → Explicit.closed B →
      (∀ A ∈ R, w A.card = true) → (∀ A ∈ B, w A.card = false) →
      (R.card:ℝ) + B.card ≤ gamma*n + 1 := by
  obtain ⟨w,hw⟩ := sharp_prefixes
  refine ⟨w,?_⟩
  intro n R B hR hB hr hb
  have hu : R.card + B.card ≤ score w n :=
    Nat.add_le_add (Valid.le ⟨hR,hr⟩) (Valid.le ⟨hB,hb⟩)
  exact (show (R.card:ℝ) + B.card ≤ score w n by exact_mod_cast hu).trans (hw n)

/-! A single step contains the two comparable elements ∅ and univ. -/
theorem one_step (w : Word) : 2 ≤ score w 1 := by
  let U : Finset (Fin 1) := univ
  have hU : U.card = 1 := by simp [U]
  have d : (∅ : Finset (Fin 1)) ≠ U := by
    intro h
    rw [← h,card_empty] at hU
    omega
  have h₀ : Valid w (w 0) ({∅} : Family 1) := by simp [Valid,Explicit.closed]
  have h₁ : Valid w (w 1) ({U} : Family 1) := by simp [Valid,Explicit.closed,hU]
  by_cases h : w 0 = w 1
  · rw [← h] at h₁
    have hh := (valid_union h₀ h₁ (by simp)).le
    have he : (({∅} : Family 1) ∪ {U}).card = 2 := by simp [d]
    rw [he] at hh
    unfold score
    cases h₂ : w 0 <;> rw [h₂] at hh <;> omega
  · have ha := h₀.le
    have hb := h₁.le
    rw [card_singleton] at ha hb
    unfold score
    cases h₂ : w 0 <;> cases h₃ : w 1 <;> simp [h₂,h₃] at h ha hb <;> omega

theorem one_le_gamma : 1 ≤ gamma := by
  obtain ⟨w,he⟩ := optimal 1
  have h₁ := one_step w
  rw [he] at h₁
  have h₂ := optimum_bound 1
  norm_num only [Nat.cast_one, mul_one] at h₂
  linarith only [h₂,show (2:ℝ) ≤ optimum 1 by exact_mod_cast h₁]

theorem separated (k m : ℕ) : optimum k + optimum m ≤ optimum (k+1+m) := by
  obtain ⟨w,hw⟩ := optimal (k+1+m)
  have ha := glue w k 1
  have hb := one_step (shift w k)
  have hc := glue w (k+1) m
  have hd := optimum_le w k
  have he := optimum_le (shift w (k+1)) m
  omega


/-- A block can be repeated along any rank word at cost k+1 per block. -/
theorem block_bound (k n : ℕ) :
    normalized k * n ≤ (optimum n : ℝ) + optimum k := by
  have h₁ : 0 ≤ normalized k := by unfold normalized; positivity
  have h₂ : normalized k * ((k:ℝ)+1) = optimum k :=
    div_mul_cancel₀ _ (by positivity)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : k+1 ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      have hh := ih m (by omega)
      have ht : (optimum k : ℝ) + optimum m ≤ optimum (k+1+m) := by
        exact_mod_cast separated k m
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,h₂]
      linarith only [hh,ht]
    · have hn : (n:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast le_of_not_ge h
      exact (mul_le_mul_of_nonneg_left hn h₁).trans
        (h₂.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem lower_eventually {x : ℝ} (hx : x < gamma) :
    ∀ᶠ n : ℕ in atTop, x < normalized n := by
  obtain ⟨y,⟨k,rfl⟩,hk⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty normalized) hx
  have hd : 0 < normalized k - x := sub_pos.mpr hk
  obtain ⟨N,hN⟩ := exists_nat_gt ((x + optimum k) / (normalized k - x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  unfold normalized
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hh,block_bound k n]

/-- The paired rank minimum has a finite limit. -/
theorem optimum_limit : Tendsto normalized atTop (𝓝 gamma) := by
  refine tendsto_order.mpr ⟨fun _ hx => lower_eventually hx,?_⟩
  exact fun _ hx => Eventually.of_forall fun n => (normalized_le n).trans_lt hx

theorem score_limit (hw : ∀ n : ℕ, (score w n : ℝ) ≤ gamma*n+1) :
    Tendsto (fun n : ℕ => (score w n : ℝ) / ((n:ℝ)+1)) atTop (𝓝 gamma) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    filter_upwards [lower_eventually hx] with n hn
    exact hn.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (optimum_le w n)) (by positivity))
  · intro x hx
    refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hx
    rw [div_le_iff₀ (by positivity),mul_add,mul_one]
    exact (hw n).trans (add_le_add le_rfl one_le_gamma)

/-- The coefficient is optimal even among infinite rank words.
Both colours are measured together. -/
theorem least_coefficient :
    IsLeast {C : ℝ | ∃ w : Word, ∀ n : ℕ, (score w n : ℝ) ≤ C*n + 1} gamma := by
  refine ⟨sharp_prefixes,?_⟩
  rintro C ⟨w,hw⟩
  have h₁ : 1 ≤ C := by
    have h := hw 1
    rw [Nat.cast_one,mul_one] at h
    linarith only [h,show (2:ℝ) ≤ score w 1 by exact_mod_cast one_step w]
  apply csSup_le (Set.range_nonempty normalized)
  rintro y ⟨k,rfl⟩
  unfold normalized
  rw [div_le_iff₀ (by positivity),mul_add,mul_one]
  exact (Nat.cast_le.mpr (optimum_le w k)).trans
    ((hw k).trans (add_le_add le_rfl h₁))

/-- Uniform prefix bound and asymptotic optimality, for a single word. -/
theorem universal_optimal :
    ∃ w : Word, (∀ n : ℕ, (score w n : ℝ) ≤ gamma*n + 1) ∧
      Tendsto (fun n : ℕ => (score w n : ℝ) / ((n:ℝ)+1)) atTop (𝓝 gamma) := by
  obtain ⟨w,hw⟩ := sharp_prefixes
  exact ⟨w,hw,score_limit hw⟩

#print axioms sharp_families
#print axioms least_coefficient
#print axioms optimum_limit
#print axioms universal_optimal


end
end Erdos1183.Paired

