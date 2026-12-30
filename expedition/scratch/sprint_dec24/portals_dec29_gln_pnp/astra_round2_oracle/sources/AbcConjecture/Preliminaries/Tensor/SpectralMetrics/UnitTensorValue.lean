module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Degeneration
public import Mathlib.Data.Nat.Choose.Sum
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.RandomExtension
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.ThreePoints
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.WalshHadamard
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Identities
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace SpectralPoints
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : BundledTensor K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def un (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  ind (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def gs (φ : BundledTensor K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (tn (un K Bool Q))) / Real.log 2

lemma Sp.value_unitTensor_mono (h : Sp φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (tn (un K X Q)) ≤ φ (tn (un K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.res (Res.sub' (fun _ => e) fun x => by simp [un])

lemma Sp.value_unitTensor_pow (h : Sp φ) (n Q) :
    φ (tn (un K (Fin n → X) Q)) = φ (tn (un K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [un, pw, prod_ind, funext_iff]; congr 1; grind

lemma Sp.one_le_value_unitTensor (h : Sp φ) [Nonempty X] (Q) : 1 ≤ φ (tn (un K X Q)) :=
  h.one_le _ (fun _ => Classical.arbitrary X) (by simp [un])

lemma Sp.unitTensorExponent_nonneg (h : Sp φ) (Q) : 0 ≤ gs φ Q :=
  div_nonneg (Real.log_nonneg (h.one_le_value_unitTensor Q)) (Real.log_nonneg one_le_two)

lemma Sp.unitTensor_bool_value (h : Sp φ) (Q) : φ (tn (un K Bool Q)) = 2 ^ gs φ Q := by
  rw [gs, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_value_unitTensor Q))]

lemma Sp.value_unitTensor_eq_card_rpow (h : Sp φ) [Nonempty X] (Q) :
    φ (tn (un K X Q)) = (Fintype.card X : ℝ) ^ gs φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.unitTensorExponent_nonneg Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ gs φ Q) ^ n = (a ^ n) ^ gs φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow (C := 2 ^ gs φ Q) 0 (by positivity) fun n => ?_)
    (le_of_pow (C := 2 ^ gs φ Q) 0 (one_pos.trans_le (h.one_le_value_unitTensor Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.value_unitTensor_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.value_unitTensor_mono (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.value_unitTensor_pow, h.unitTensor_bool_value, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.value_unitTensor_mono (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.value_unitTensor_pow, h.unitTensor_bool_value, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma gs3 (u v w : V) : gs φ {u, v, w} = g φ u v w := by
  unfold gs g; congr 4; ext x; simp only [un, uni]; congr 1; simp; grind
lemma gs2 (u v : V) : gs φ {u, v} = d φ u v := by rw [d, ← gs3]; simp
lemma unitTensor_insert (ha : a ∈ Q) (x : V → X) :
    un K X (insert c Q) x = ind (x a = x c) * un K X Q x := by
  simp only [un, ind_mul, mem_insert]; congr 1; grind
lemma Sp.gs_insert_le (h : Sp φ) (ha : a ∈ Q) (c) : gs φ (insert c Q) ≤ d φ a c + gs φ Q := by
  refine le_of_two ?_
  rw [← h.unitTensor_bool_value, funext (unitTensor_insert ha)]
  exact h.pointwise_mul_le _ _ (by simpa using h.eq_le (Y := Bool) (r := 1) (by simp) a c id id) (h.unitTensor_bool_value Q).le

omit [Fintype X] in
lemma Res.res_sum_kronecker_unit {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, Res (S t) T) :
    Res (∑ t, S t) (kr (un K ι univ) T) :=
  Res.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [kr, un] using h t)
    fun z hz v => SortingNetworks.ind_ne (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma Sp.pull (h : Sp φ) (σ : W → V) : ∃ ψ : BundledTensor K W → ℝ, Sp ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : Sp fun S : BundledTensor K W => φ (tn (push σ S.f)) := ⟨⟨fun S T R => h.res (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.loc_le default fun _ => 1) (h.one_le _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.sub (S := push _ (kr S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.sub (T := push _ (kr S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (le_of_two ?_) (le_of_two ?_)⟩
  · rw [d, ← hψ.uni_bool]
    have := h.eq_le (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.sub (fun _ s => s) fun x => by simp [push, uni]) this
  · rw [d, d, ← h.uni_bool, ← hψ.uni_bool]; exact h.sub (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma exists_eqv {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma prod_add_sub (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma prod_eqv {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma sub_ne {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma Sp.value_add_le_two_rpow (h : Sp φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (tn F) ≤ 2 ^ A) (hG : φ (tn G) ≤ 2 ^ A) :
    φ (tn (F + G)) ≤ 2 ^ (gs φ univ + A) := by
  refine le_of_pow (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.sum_le (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [pw, prod_add_sub])
    (b := (2 ^ (gs φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := exists_eqv e
  have := sub_ne (Nat.le_of_lt_succ j.2)
  refine (h.res (Res.res_sum_kronecker_unit (T := kr (pw j F) (pw l G)) fun B => Res.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    prod_eqv (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.value_unitTensor_eq_card_rpow, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.nonneg (tn F); have := h.nonneg (tn G); have := h.unitTensorExponent_nonneg univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def q4 {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma Sp.q4_move {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : Sp φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (tn (q4 a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (tn (q4 b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.res (Res.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma Sp.q4_le (h : Sp φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (tn (q4 a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.q4_move hl a b c e b _).trans ?_; gcongr
  refine (h.q4_move hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.q4_move hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.q4_move hm _ _ _ _ q _).trans ?_; gcongr
  exact h.rank hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem weyl (m v : ℕ) (hv : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : BundledTensor K V → ℝ), Sp φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' hv]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l := 
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, cast_two]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← cast_two]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← cast_two, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.q4_le hl.le hY.le r1 0 1 2 3 4 (fun s t => ind (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => ind (t = s.2 ::ₛ s.1)
  have t2 := h.q4_le hl.le hY.le r2 0 3 2 1 5 (fun s t => ind (s.1 = s.2 ::ₛ t))
    fun s t => ind (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have t3 := (h.sub (S := q4 0 1 2 3 fun x y z w => ∑ t : Sym Y i, ind (x = w ::ₛ t) *
    (ind (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.uni_ge hl.ge 0 2 2) (h.uni_ge hY.ge 1 3 3) (by positivity) (h.nonneg _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := le_of_two (lo.trans (le_trans (h.sub (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.value_add_le_two_rpow _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (t3.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.gs_insert_le (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.gs_insert_le (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have g3 := h.gs_insert_le (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have g4 := h.gs_insert_le (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [gs2] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at g4
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.d_self] at this
    simp only [eq, Matrix.cons_val, d_comm c, d_comm e b'] at this g1 g2 g3 g4
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [kr, uni, q4, Pi.add_apply, and_self, mul_assoc, sum_ind]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, ind (A = w ::ₛ t) * (ind (C = y ::ₛ t) * -(C.1.count y : K)) =
        ind (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (ind (A = _)), sum_ind, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [ind_mul, ind_neg q, ind_neg fun e => q (by rw [e.1, e.2])]; simp

end SpectralPoints
