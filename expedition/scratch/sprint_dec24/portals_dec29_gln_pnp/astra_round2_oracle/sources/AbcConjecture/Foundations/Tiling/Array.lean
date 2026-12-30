module

public import AbcConjecture.Foundations.Tiling.Gluing
public import AbcConjecture.Foundations.Tiling.ThickTiles
import AbcConjecture.Foundations.Tiling.OneBody.Basic

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
set_option linter.unusedSectionVars false
variable {V : Type} {Zi Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)]

def tileAt {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev Free (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, tileAt q s.2 = s.1}

def slotPlace (y : V → E2) {m : ℕ} (s : (V → Fin (m + 1)) × V) : E2 := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def arrayObj (T : (∀ v, Zi v × Wo v) → ℚ) (m R : ℕ) :
    Fam (V → Fin m) ((∀ v, Zi v) × Fin R) (∀ v, Wo v) (Free V m) fun s => Zi s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, tileAt q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem tileAt_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => tileAt q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [tileAt, huv] using hu

private theorem exists_tileAt {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, tileAt q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (Free V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [tileAt, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_free_le (m : ℕ) :
    Fintype.card (Free V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : Free V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (exists_tileAt (not_exists.1 h))
  choose u hu using hu
  let f : Free V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨hv, huu⟩, ht⟩ := h
    rw [← huu] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) hv)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, hv, huu, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem norm_slotPlace_le (y : V → E2) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖slotPlace y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section oneBody
open OneBody
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def holder (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × Tuple node) : Free V m ⊕ A :=
  if h : ∃ q : V → Fin m, tileAt q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem holder_tileAt (q : V → Fin m) (v : V) (a : Tuple node) :
    holder node (tileAt q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, tileAt q' v = tileAt q v := ⟨q, rfl⟩
  rw [holder, dite_eq_left h, tileAt_injective v h.choose_spec]

private theorem holder_free (s : Free V m) (a : Tuple node) : holder node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem copiedArray_apply {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : Fam B Z W P X) {node : A → B} (a₀ : Tuple node) (x : ∀ p, legs X (fun _ : A => Z × W) p) :
    S.copied node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [Fam.copied, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro zw hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (zw.1 b, zw.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem product_res (T : (∀ v, Zi v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    Res (kr (tensorProdFamily (X := fun _ _ => ∀ v, Zi v × Wo v) fun t => oneBodyTensor (holder node t) T)
      (tensorProdFamily (X := fun _ _ => Fin R) fun q => unitOn (({a | node a = q} : Finset A).map .inr)))
      ((arrayObj T m R).copied node) := by
  classical
  obtain ⟨a₀⟩ := nonempty_tuple hn
  refine Res.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (tileAt (node a) v) v).1, x.2 (node a)), fun v => (x.1 (tileAt (node a) v) v).2))
    fun z => ?_
  simp only [copiedArray_apply _ a₀, kr, tensorProdFamily, oneBodyTensor, thicken_apply T a₀, unitOn, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have hleg : ∀ v, (z (.inr a)).1 (tileAt q v) v = (z (.inr (a₀ q))).1 (tileAt q v) v := fun v => by
      simpa only [holder_tileAt, Function.update_self] using h.1 (tileAt q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, hleg, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, tileAt q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [holder_tileAt, holder_tileAt]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [holder_free ⟨(t, v), ht⟩, holder_free ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, tileAt q v = t
    · simp only [holder, dite_eq_left ht, ht.choose_spec]
    · simp only [holder, dite_eq_right ht]

private theorem val_add_sum_le_val_copied_arrayObj (G : Flat) {T : (∀ v, Zi v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : Free V m → E2) (pos : A → E2) :
    ∑ t, G.val (at' (thicken T (Tuple node)) (Sum.elim y pos ∘ holder node t)) +
      (∑ q, HalfPerimeter (body node pos q)) * Real.log R ≤ G.val (at' ((arrayObj T m R).copied node) (Sum.elim y pos)) := by
  have := nonempty_tuple hn
  refine le_trans ?_ (G.res (product_res T R hn) _)
  rw [G.mul _ _ _ (kroneckerPi_ne_zero fun t => held_ne_zero_of_ne_zero _ h0) (kroneckerPi_ne_zero fun q => unitOn_ne_zero _),
    G.val_kroneckerPi _ fun t => held_ne_zero_of_ne_zero _ h0, G.val_kroneckerPi _ fun q => unitOn_ne_zero _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => val_thicken_le_val_held _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [val_unit_fibre G hn, Fintype.card_fin]

private theorem slotPlace_tileAt (y : V → E2) (q : V → Fin m) (v : V) :
    slotPlace y (tileAt q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [slotPlace, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [tileAt, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem sum_displacement (y : V → E2) (pos : A → E2) (p : V × Tuple node) :
    ∑ t, (Sum.elim (fun s : Free V m => slotPlace y s.1) pos (holder node t p) - slotPlace y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (tileAt_injective p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [holder_free ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [holder_tileAt, slotPlace_tileAt, Sum.elim_inr]

private theorem one_body (G : Flat) {T : (∀ v, Zi v × Wo v) → ℚ} (y : V → E2) {c : ℝ} (hth : ThickAt G T y c)
    (hn : Function.Surjective node) (pos : A → E2) :
    (m + 1) ^ Fintype.card V * G.val (at' T y) + (∑ q, HalfPerimeter (body node pos q)) * c ≤ ∑ t,
      G.val (at' (thicken T (Tuple node)) (Sum.elim (fun s => slotPlace y s.1) pos ∘ holder node t)) := by
  have := nonempty_tuple hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : Tuple node → E2 := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.V1 k = ∑ q, HalfPerimeter (body node pos q) := by
    rw [V1_smul _ (inv_pos.2 hN0).le, V1_translate, V1_tuple hn, mul_inv_cancel_left₀ hN0.ne']
  refine le_trans ?_ (mean_le_sum G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (hth _ k) hN0.le]
  · rw [hN, smul_add, smul_inv_smul₀ hN0.ne', ← sub_eq_add_neg, ← sum_displacement, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [slotPlace, Function.comp_apply]; abel

end oneBody

theorem array_lower (G : Flat) [Nonempty V] {T : (∀ v, Zi v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → E2) {c : ℝ}
    (hth : ThickAt G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((arrayObj T m R).pw ν).close u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (at' T y) - ε) ≤
        G.val (at' (((arrayObj T m R).pw ν).close u θ) fun s => slotPlace y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hne : arrayObj T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [arrayObj] using hx
  refine glue G hne _ _ (fun A _ _ node pos hn => ?_) hε
  have hlog : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have hbody : 0 ≤ ∑ q, HalfPerimeter (body node pos q) :=
    sum_nonneg fun q _ => firstIntrinsicVolume_nonneg ((Set.toFinite _).image _).isBounded
  have hcost := mul_le_mul_of_nonneg_left hc hbody
  have hprod := val_add_sum_le_val_copied_arrayObj G h0 R hn (fun s => slotPlace y s.1) pos
  have htiles := one_body G y hth hn pos
  rw [hlog]
  linarith

end AbcFoundations.Tiling
