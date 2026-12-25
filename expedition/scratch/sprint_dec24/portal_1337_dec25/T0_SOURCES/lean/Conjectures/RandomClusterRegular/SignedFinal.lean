import Conjectures.RandomClusterRegular.SignedEnd
import Conjectures.RandomClusterRegular.Base

/-!
# The range `0 ≤ x < 1`, `y ≥ 1`

On the line `x = 0` the graphs are assumed to have no bridges when the degree is at least `3`; a
graph of degree `2` has none. For degree at least `3` this follows `signed.md`. For degree `2` a direct comparison with `x = 1`
is used instead, and `y = 1` follows from `y > 1` by a two-sided bound.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w x y : ℝ} {E : Finset (Sym2 (Fin n))}

/-- The parameters of the signed cluster sum at `(x, 1 + w)`. -/
lemma prm_of (w0 : 0 < w) (x0 : 0 ≤ x) (x1 : x < 1) : Prm w (w * x - w - 1) := by
  refine ⟨w0, ?_, ?_⟩
  · have := mul_nonneg w0.le x0
    linarith
  · have := mul_le_of_le_one_right w0.le x1.le
    linarith

lemma card_add_kc_ge (A : Finset (Sym2 (Fin n))) : n ≤ A.card + kc A := by
  obtain ⟨R, _, h, _⟩ := exists_remove A
  omega

lemma card_pins (E : Finset (Sym2 (Fin n))) : (pins E).card = kc E := by
  refine le_antisymm card_pins_le ?_
  refine card_le_card_of_surjOn (comp E) fun X hX => ?_
  obtain ⟨y, _, rfl⟩ := mem_image.1 hX
  obtain ⟨p, pP, r⟩ := exists_pin (E := E) y
  exact ⟨p, pP, comp_eq_iff.2 r.symm⟩

/-- The sum with every component pinned is the Tutte value, up to a power of `w`. -/
lemma Zh_pins (x : ℝ) :
    Zh w (w * x - w - 1) E (pins E) = w ^ (n - kc E) * T E x (1 + w) := by
  set c := w * x - w - 1 with hc
  unfold Zh Zs Zg T
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  rw [union_empty]
  have kA : kc E ≤ kc A := kc_anti hA
  have count : ∏ X ∈ comps A univ, phi c (zq (pins E)) X = (1 + c) ^ (kc A - kc E) := by
    have val : ∀ X ∈ comps A univ, phi c (zq (pins E)) X
        = if Disjoint X (pins E) then 1 + c else 1 := by
      intro X _
      split_ifs with d
      · have : th (zq (pins E)) X = 1 :=
          prod_eq_one fun y hy => ite_eq_right (Finset.disjoint_left.1 d hy)
        rw [phi, this, mul_one]
      · obtain ⟨y, hy, yP⟩ := not_disjoint_iff.1 d
        have : th (zq (pins E)) X = 0 := prod_eq_zero hy (ite_eq_left yP)
        rw [phi, this, mul_zero, add_zero]
    have img : (comps A univ).filter (fun X => ¬ Disjoint X (pins E))
        = (pins E).image (comp A) := by
      ext X
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hX, d⟩
        obtain ⟨y, hy, yP⟩ := not_disjoint_iff.1 d
        exact ⟨y, yP, (comp_of_mem_comps hX hy).symm⟩
      · rintro ⟨p, pP, rfl⟩
        exact ⟨mem_image_of_mem _ (mem_univ _), not_disjoint_iff.2 ⟨p, self_mem_comp _ _, pP⟩⟩
    have inj : Set.InjOn (comp A) (pins E : Set (Fin n)) := fun p hp q hq h =>
      pin_unique hp hq (reach_mono hA (comp_eq_iff.1 h))
    have n1 : ((comps A univ).filter (fun X => ¬ Disjoint X (pins E))).card = kc E := by
      rw [img, card_image_of_injOn inj, card_pins]
    have n2 : ((comps A univ).filter (fun X => Disjoint X (pins E))).card = kc A - kc E := by
      have h := card_filter_add_card_filter_not (s := comps A univ)
        (fun X => Disjoint X (pins E))
      change _ = kc A at h
      omega
    rw [prod_congr rfl val, prod_ite, prod_const, prod_const, one_pow, mul_one, n2]
  have q : 1 + c = w * (x - 1) := by rw [hc]; ring
  have h1 := card_add_kc_ge A
  have h2 := kc_le_n E
  have ex : A.card + (kc A - kc E) = (n - kc E) + (A.card + kc A - n) := by omega
  rw [count, q, term, mul_pow, show (1 + w - 1) = w by ring, ← mul_assoc, ← pow_add, ex,
    pow_add]
  ring

lemma ZH_limit_data (w0 : 0 < w) (G : SimpleGraph (Fin n)) (nn : 0 < n)
    (Z0 : 0 < Zh w (w * x - w - 1) G.edgeFinset (pins G.edgeFinset)) :
    0 < T G.edgeFinset x (1 + w) ∧
      Real.log (T G.edgeFinset x (1 + w)) / n
        = Real.log (Zh w (w * x - w - 1) G.edgeFinset (pins G.edgeFinset)) / n
          - (1 - (kc G.edgeFinset : ℝ) / n) * Real.log w := by
  have e := Zh_pins (w := w) (E := G.edgeFinset) x
  have pk : 0 < w ^ (n - kc G.edgeFinset) := pow_pos w0 _
  have T0 : 0 < T G.edgeFinset x (1 + w) := pos_of_mul_pos_right (e ▸ Z0) pk.le
  refine ⟨T0, ?_⟩
  have h2 := kc_le_n G.edgeFinset
  have n0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast nn
    exact this.ne'
  rw [e, Real.log_mul pk.ne' T0.ne', Real.log_pow, Nat.cast_sub h2]
  field_simp
  ring

/-- Section 6 of `signed.md`: removing the multiplier `z`. -/
lemma pinned_endpoint {c C : ℝ} (hp : Prm w c) (clt : c < -1) (C1 : 1 < C) (d : ℕ) (hd : 3 ≤ d) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (∀ i, Pinned (G i).edgeFinset (Zh w c (G i).edgeFinset) C) →
      (∀ i, 0 < Zh w c (G i).edgeFinset (pins (G i).edgeFinset)) ∧
        Tendsto (fun i => Real.log (Zh w c (G i).edgeFinset (pins (G i).edgeFinset)) / n i)
          atTop (𝓝 t) := by
  have C0 : 0 < C := zero_lt_one.trans C1
  set zm : ℕ → ℝ := fun m => 1 - 1 / ((m + 2) * C ^ (2 * m)) with hzm
  have big : ∀ m : ℕ, 1 < ((m : ℝ) + 2) * C ^ (2 * m) := by
    intro m
    have h1 : (1 : ℝ) ≤ C ^ (2 * m) := one_le_pow₀ C1.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    nlinarith
  have zm0 : ∀ m, 0 < zm m := by
    intro m
    have := (div_lt_one (zero_lt_one.trans (big m))).2 (big m)
    simp only [hzm]; linarith
  have zm1 : ∀ m, zm m < 1 := by
    intro m
    have := div_pos zero_lt_one (zero_lt_one.trans (big m))
    simp only [hzm]; linarith
  choose tm htm using fun m => pinned_limit hp clt d (by omega) (zm0 m) (zm1 m)
  set e : ℕ → ℝ := fun m =>
    (2 * m + 1) * Real.log C * (2 * (1 / 2) ^ m) + Real.log (1 + 1 / (m + 2)) with he
  have e0 : Tendsto e atTop (𝓝 0) := by
    have a : Tendsto (fun m : ℕ => (m : ℝ) * (1 / 2) ^ m) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
    have b : Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have a' := (a.const_mul (4 * Real.log C)).add (b.const_mul (2 * Real.log C))
    rw [mul_zero, mul_zero, add_zero] at a'
    have f : Tendsto (fun m : ℕ => 1 + 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h := this.const_add 1
      rw [add_zero] at h
      refine h.congr fun m => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have g := f.log one_ne_zero
    rw [Real.log_one] at g
    have s := a'.add g
    rw [add_zero] at s
    refine s.congr fun m => ?_
    simp only [he]
    ring
  refine ⟨limUnder atTop tm, fun n G hG hF => ?_⟩
  have sand : ∀ m i, ∃ (Y : Finset (Fin (n i))) (K base : ℝ),
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ p : (gr (G i).edgeFinset).Walk a b, 2 * m < p.length) ∧
      K = C ^ ((2 * m + 1) * Y.card) ∧ 1 ≤ base ∧ base ≤ 1 + 1 / (m + 2) ∧
      0 < Zh w c (G i).edgeFinset (pins (G i).edgeFinset) ∧
      Zh w c (G i).edgeFinset (pins (G i).edgeFinset) ≤ Zp w c (G i).edgeFinset (zm m) ∧
      Zp w c (G i).edgeFinset (zm m)
        ≤ K * base ^ (n i) * Zh w c (G i).edgeFinset (pins (G i).edgeFinset) := by
    intro m i
    set E := (G i).edgeFinset with hE
    set P := pins E with hP
    have hw : Wf univ E := wf_graph (G i)
    have F := hF i
    rw [← hE] at F
    obtain ⟨Q, Y, PQ, near, sep, cost⟩ := cover F m
    set z := zm m with hz
    have z0 : 0 < z := zm0 m
    have z1 : z < 1 := zm1 m
    have Z0n : 0 ≤ Zh w c E P := F.nonneg _ (Subset.refl _)
    have expand : Zp w c E z = ∑ S ∈ Pᶜ.powerset, (1 - z) ^ S.card * z ^ (Pᶜ \ S).card *
        Zh w c E (P ∪ S) := by
      have a : tP E z = fun y => if y ∈ Pᶜ then z else (0 : ℝ) := by
        funext y
        unfold tP
        by_cases h : y ∈ P
        · rw [ite_eq_left (hP ▸ h), ite_eq_right (by rwa [mem_compl, not_not])]
        · rw [ite_eq_right (hP ▸ h), ite_eq_left (mem_compl.2 h)]
      unfold Zp
      rw [a, mix w c z E Pᶜ fun _ => 0]
      refine sum_congr rfl fun S hS => ?_
      have b : (fun y => if y ∈ S then (0 : ℝ) else if y ∈ Pᶜ then 1 else 0) = zq (P ∪ S) := by
        funext y
        unfold zq
        by_cases h1 : y ∈ S
        · rw [ite_eq_left h1, ite_eq_left (mem_union_right _ h1)]
        by_cases h2 : y ∈ P
        · rw [ite_eq_right h1, ite_eq_right (by rwa [mem_compl, not_not]),
            ite_eq_left (mem_union_left _ h2)]
        · rw [ite_eq_right h1, ite_eq_left (mem_compl.2 h2),
            ite_eq_right (by rw [mem_union, not_or]; exact ⟨h2, h1⟩)]
      rw [b]
      rfl
    have weights : ∀ a b : ℝ, ∑ S ∈ Pᶜ.powerset, a ^ S.card * b ^ (Pᶜ \ S).card
        = (a + b) ^ Pᶜ.card := fun a b => by
      rw [← sum_pow_mul_eq_add_pow]
      exact sum_congr rfl fun S hS => by rw [card_sdiff_of_subset (mem_powerset.1 hS)]
    have wnn : ∀ S : Finset (Fin (n i)), 0 ≤ (1 - z) ^ S.card * z ^ (Pᶜ \ S).card := fun S =>
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg z0.le _)
    have low : Zh w c E P ≤ Zp w c E z := by
      have : Zh w c E P = ∑ S ∈ Pᶜ.powerset, (1 - z) ^ S.card * z ^ (Pᶜ \ S).card
          * Zh w c E P := by
        rw [← sum_mul, weights, sub_add_cancel, one_pow, one_mul]
      rw [expand, this]
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
        (F.mono _ _ (Subset.refl _) subset_union_left) (wnn S)
    set K := C ^ ((2 * m + 1) * Y.card) with hK
    set base := z + (1 - z) * C ^ (2 * m) with hbase
    have base1 : 1 ≤ base := by
      have h1 : (1 : ℝ) ≤ C ^ (2 * m) := one_le_pow₀ C1.le
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - z by linarith)
      linarith
    have baseu : base ≤ 1 + 1 / (m + 2) := by
      have p : C ^ (2 * m) ≠ 0 := (pow_pos C0 _).ne'
      have m2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have : (1 - z) * C ^ (2 * m) = 1 / (m + 2) := by
        rw [hz]
        simp only [hzm]
        field_simp
        ring
      rw [hbase, this]
      linarith
    have up : Zp w c E z ≤ K * base ^ (n i) * Zh w c E P := by
      have each : ∀ S : Finset (Fin (n i)), Zh w c E (P ∪ S)
          ≤ C ^ (2 * m * S.card) * (K * Zh w c E P) := by
        intro S
        have h1 : Zh w c E (P ∪ S) ≤ Zh w c E (Q ∪ S) :=
          F.mono _ _ subset_union_left (union_subset_union PQ (Subset.refl _))
        have h2 := Zh_near F PQ (S := S) (r := 2 * m) fun y _ => near y
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left cost (pow_nonneg C0.le _)))
      have h : Zp w c E z ≤ ∑ S ∈ Pᶜ.powerset,
          ((1 - z) * C ^ (2 * m)) ^ S.card * z ^ (Pᶜ \ S).card * (K * Zh w c E P) := by
        rw [expand]
        refine sum_le_sum fun S _ => ?_
        refine (mul_le_mul_of_nonneg_left (each S) (wnn S)).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul]
        ring
      rw [← sum_mul, weights] at h
      refine h.trans ?_
      have pc : Pᶜ.card ≤ n i := (card_le_univ _).trans_eq (Fintype.card_fin _)
      have m1 : ((1 - z) * C ^ (2 * m) + z) ^ Pᶜ.card ≤ base ^ (n i) := by
        rw [add_comm, ← hbase]
        exact pow_le_pow_right₀ base1 pc
      refine (mul_le_mul_of_nonneg_right m1 (mul_nonneg (pow_nonneg C0.le _) Z0n)).trans
        (le_of_eq ?_)
      ring
    have Z0 : 0 < Zh w c E P :=
      pos_of_mul_pos_right ((Zp_pos hp hw z0.le z1).trans_le up)
        (mul_nonneg (pow_nonneg C0.le _) (pow_nonneg (zero_le_one.trans base1) _))
    exact ⟨Y, K, base, sep, hK, base1, baseu, Z0, low, up⟩
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, Z0, _⟩ := sand 0 i
    exact Z0
  · refine limit_of_approx (b := fun m i => Real.log (Zp w c (G i).edgeFinset (zm m)) / n i)
      (fun m => ?_) e0 (fun m => htm m n G hG)
    have bad : ∀ᶠ i in atTop, ((badSet (G i) (2 * m + 1)).card : ℝ) / n i ≤ (1 / 2) ^ m := by
      have lim := (hG.short (2 * (2 * m + 1) + 2)).mul_const
        (((d + 1) ^ (2 * m + 1) : ℕ) : ℝ)
      rw [zero_mul] at lim
      filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2) ^ m by positivity))]
        with i hi
      refine le_trans ?_ hi.le
      have h : ((badSet (G i) (2 * m + 1)).card : ℝ)
          ≤ (shortSet (G i) (2 * (2 * m + 1) + 2)).card * (((d + 1) ^ (2 * m + 1) : ℕ) : ℝ) := by
        exact_mod_cast card_badSet (fun u => hG.reg i u) (2 * m + 1)
      refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      change _ = ((shortSet (G i) (2 * (2 * m + 1) + 2)).card : ℝ) / n i * _
      ring
    filter_upwards [bad, hG.top.eventually_ge_atTop 1] with i hb hn
    have nn : (0 : ℝ) < n i := by exact_mod_cast hn
    obtain ⟨Y, K, base, sep, hK, base1, baseu, Z0, low, up⟩ := sand m i
    set E := (G i).edgeFinset with hE
    set P := pins E with hP
    set z := zm m with hz
    have K0 : 0 < K := hK ▸ pow_pos C0 _
    have b0 : 0 < base ^ (n i) := pow_pos (zero_lt_one.trans_le base1) _
    have Zp0 : 0 < Zp w c E z := Z0.trans_le low
    have l1 := Real.log_le_log Z0 low
    have l2 := Real.log_le_log Zp0 up
    rw [Real.log_mul (mul_pos K0 b0).ne' Z0.ne', Real.log_mul K0.ne' b0.ne', hK,
      Real.log_pow, Real.log_pow] at l2
    have Yb := card_sep hd (fun v => hG.reg i v) Y sep
    have Yn : (Y.card : ℝ) / n i ≤ 2 * (1 / 2) ^ m := by
      rw [div_le_iff₀ nn]
      refine Yb.trans ?_
      have h1 := (div_le_iff₀ nn).1 hb
      have h2 : (n i : ℝ) / 2 ^ m = (1 / 2) ^ m * n i := by rw [one_div_pow]; ring
      rw [h2]
      linarith
    have lC : 0 ≤ Real.log C := Real.log_nonneg C1.le
    have lb : Real.log base ≤ Real.log (1 + 1 / (m + 2)) :=
      Real.log_le_log (zero_lt_one.trans_le base1) baseu
    have nonneg : Real.log (Zh w c E P) / n i ≤ Real.log (Zp w c E z) / n i :=
      div_le_div_of_nonneg_right l1 nn.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 nonneg), ← sub_div, div_le_iff₀ nn]
    have t1 : (((2 * m + 1) * Y.card : ℕ) : ℝ) * Real.log C
        ≤ (2 * m + 1) * Real.log C * (2 * (1 / 2) ^ m) * n i := by
      push_cast
      have h := (div_le_iff₀ nn).1 Yn
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 * (m : ℝ) + 1) * Real.log C from
        mul_nonneg (by positivity) lC)
      linear_combination this
    have t2 : (n i : ℝ) * Real.log base ≤ Real.log (1 + 1 / (m + 2)) * n i := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right lb nn.le
    simp only [he]
    linear_combination l2 + t1 + t2

/-- The bridgeless condition, needed on the line `x = 0`. -/
def Bridgeless (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v

lemma gr_erase (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    gr (G.edgeFinset.erase e) = G.deleteEdges {e} := by
  ext a b
  rw [gr, fromEdgeSet_adj, deleteEdges_adj, mem_coe, mem_erase, mem_edgeFinset, mem_edgeSet,
    Set.mem_singleton_iff]
  exact ⟨fun h => ⟨h.1.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1⟩, h.1.ne⟩⟩

/-- Degree at least `3`, `0 ≤ x < 1`, `y > 1`; on the line `x = 0` without bridges. -/
lemma mid_limit (d : ℕ) (hd : 3 ≤ d) (w0 : 0 < w) (x0 : 0 ≤ x) (x1 : x < 1) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (x = 0 → ∀ i, Bridgeless (G i)) →
      (∀ i, 0 < n i → 0 < T (G i).edgeFinset x (1 + w)) ∧
        Tendsto (fun i => Real.log (T (G i).edgeFinset x (1 + w)) / n i) atTop (𝓝 t) := by
  have hp := prm_of w0 x0 x1
  have clt : w * x - w - 1 < -1 := by
    have := mul_lt_mul_of_pos_left x1 w0
    linarith
  obtain ⟨C, C1, hC⟩ : ∃ C : ℝ, 1 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (x = 0 → Bridgeless G) → Pinned G.edgeFinset (Zh w (w * x - w - 1) G.edgeFinset) C := by
    rcases x0.eq_or_lt with h | h
    · refine ⟨(1 + w) / w, (one_lt_div w0).2 (by linarith), fun n G bl => ?_⟩
      have e : w * x - w - 1 = -1 - w := by rw [← h]; ring
      rw [e]
      refine pinned_axis w0 (wf_graph G) fun u v he => ?_
      rw [gr_erase]
      exact bl h.symm u v (by simpa using he)
    have lo : 0 < 1 + w + (w * x - w - 1) := by
      have := mul_pos w0 h
      linarith
    refine ⟨(1 + w) / (1 + w + (w * x - w - 1)), (one_lt_div lo).2 (by linarith),
      fun n G _ => pinned_strict hp lo (wf_graph G)⟩
  obtain ⟨t, ht⟩ := pinned_endpoint hp clt C1 d hd
  refine ⟨t - Real.log w, fun n G hG bl => ?_⟩
  obtain ⟨pos, lim0⟩ := ht n G hG fun i => hC _ (G i) fun h => bl h i
  refine ⟨fun i hn => (ZH_limit_data w0 (G i) hn (pos i)).1, ?_⟩
  have lim := lim0.sub
    (((kc_div_tendsto (by omega : 2 ≤ d) hG).const_sub 1).mul_const (Real.log w))
  rw [sub_zero, one_mul] at lim
  refine lim.congr' ?_
  filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
  exact (ZH_limit_data w0 (G i) hn (pos i)).2.symm

/-! ## Degree two -/

lemma act_le_y (G : Finset (Sym2 (Fin n))) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y1 : 1 ≤ y)
    (σ : {e // e ∈ G} ≃ Fin G.card) {F : Finset (Sym2 (Fin n))} :
    (graphic n).act (keyOf G σ) x y G F ≤ (graphic n).act (keyOf G σ) 1 y G F ∧
      (graphic n).act (keyOf G σ) 1 y G F ≤ y ^ (G \ F).card ∧
      (graphic n).act (keyOf G σ) x y G F
        ≤ y ^ (G \ F).card * (graphic n).act (keyOf G σ) x 1 G F := by
  have sub : (graphic n).EA (keyOf G σ) G F ⊆ G \ F := fun e he => ((graphic n).mem_EA.1 he).1
  have le := pow_le_pow_right₀ y1 (card_le_card sub)
  have y0 : 0 ≤ y := zero_le_one.trans y1
  unfold Rk.act
  rw [one_pow, one_pow, one_mul, mul_one]
  refine ⟨?_, le, ?_⟩
  · exact mul_le_of_le_one_left (pow_nonneg y0 _) (pow_le_one₀ x0 x1)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right le (pow_nonneg x0 _)

lemma T_le_of_act {G : Finset (Sym2 (Fin n))} {x y x' y' K : ℝ}
    (h : ∀ σ : {e // e ∈ G} ≃ Fin G.card, ∀ F ∈ (graphic n).bases G,
      (graphic n).act (keyOf G σ) x y G F ≤ K * (graphic n).act (keyOf G σ) x' y' G F) :
    T G x y ≤ K * T G x' y' := by
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ G} ≃ Fin G.card) := by
    exact_mod_cast orders_nonempty G
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, tut_average, tut_average, mul_sum]
  refine sum_le_sum fun F hF => ?_
  rw [mul_sum]
  exact sum_le_sum fun σ _ => h σ F hF

lemma basis_data {G F : Finset (Sym2 (Fin n))}
    (hF : F ∈ (graphic n).bases G) : F ⊆ G ∧ Forest F ∧ kc F = kc G ∧ (G \ F).card + n
      = G.card + kc G := by
  rw [(graphic n).mem_bases] at hF
  obtain ⟨hFE, hFi, hFr⟩ := hF
  change n - kc F = F.card at hFi
  change F.card = n - kc G at hFr
  have hkF := kc_le_n F
  have hkE := kc_le_n G
  have hsp : kc F = kc G := by omega
  have hforest : Forest F := by
    intro a b hab _ hr
    have h1 := (graphic n).indep_subset (erase_subset s(a, b) F) hFi
    change n - kc (F.erase s(a, b)) = (F.erase s(a, b)).card at h1
    have h2 := kc_insert_reach hr
    rw [insert_erase hab] at h2
    have h3 := card_erase_add_one hab
    omega
  refine ⟨hFE, hforest, hsp, ?_⟩
  have := card_sdiff_add_card_eq_card hFE
  omega

/-- A graph all of whose degrees are `2` has no bridge. -/
lemma no_bridge {G : SimpleGraph (Fin n)} (reg : ∀ v, G.degree v = 2) {a b : Fin n}
    (ab : G.Adj a b) : (G.deleteEdges {s(a, b)}).Reachable a b := by
  by_contra h
  set H := G.deleteEdges {s(a, b)} with hH
  set K : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => H.Adj u v ∧ H.Reachable a u
    with hK
  have adj : ∀ u v, K.Adj u v ↔ H.Adj u v ∧ H.Reachable a u := by
    intro u v
    rw [hK, fromRel_adj]
    constructor
    · rintro ⟨_, h1 | ⟨h1, h2⟩⟩
      · exact h1
      · exact ⟨h1.symm, h2.trans h1.reachable⟩
    · intro h1
      exact ⟨h1.1.ne, Or.inl h1⟩
  have nb : ∀ u, K.neighborFinset u
      = if H.Reachable a u then H.neighborFinset u else ∅ := by
    intro u
    ext v
    rw [mem_neighborFinset, adj]
    split_ifs with r
    · rw [mem_neighborFinset]
      exact and_iff_left r
    · simp [r]
  have Hnb : ∀ u, H.neighborFinset u
      = (G.neighborFinset u).filter fun v => s(u, v) ≠ s(a, b) := by
    intro u
    ext v
    rw [mem_neighborFinset, mem_filter, mem_neighborFinset, hH, deleteEdges_adj,
      Set.mem_singleton_iff]
  have deg : ∀ u, Odd (K.degree u) ↔ u = a := by
    intro u
    rw [← card_neighborFinset_eq_degree, nb]
    split_ifs with r
    swap
    · rw [card_empty]
      refine ⟨fun o => absurd o (by decide), fun e => absurd (show H.Reachable a u by rw [e]) r⟩
    by_cases ua : u = a
    · subst ua
      have e : H.neighborFinset u = (G.neighborFinset u).erase b := by
        rw [Hnb]
        ext v
        rw [mem_filter, mem_erase, and_comm, Ne, Sym2.congr_right]
      rw [e, card_erase_of_mem ((mem_neighborFinset _ _ _).2 ab),
        card_neighborFinset_eq_degree, reg]
      exact ⟨fun _ => rfl, fun _ => by decide⟩
    · have ub : u ≠ b := fun e => h (e ▸ r)
      have e : H.neighborFinset u = G.neighborFinset u := by
        rw [Hnb]
        refine filter_true_of_mem fun v _ c => ?_
        rcases Sym2.eq_iff.1 c with ⟨c, _⟩ | ⟨c, _⟩
        exacts [ua c, ub c]
      rw [e, card_neighborFinset_eq_degree, reg]
      exact ⟨fun o => absurd o (by decide), fun e => absurd e ua⟩
  have even := K.even_card_odd_degree_vertices
  have one : univ.filter (fun u => Odd (K.degree u)) = {a} := by
    ext u
    rw [mem_filter, mem_singleton, deg]
    simp
  rw [one, card_singleton] at even
  exact absurd even (by decide)

/-- A forest edge which is not a bridge lies on the cycle of an edge outside the forest. -/
lemma exchange_reach {G : SimpleGraph (Fin n)}
    {F : Finset (Sym2 (Fin n))} (hF : F ∈ (graphic n).bases G.edgeFinset)
    {e : Sym2 (Fin n)} (eF : e ∈ F) (br : Bridgeless G) :
    ∃ g ∈ G.edgeFinset \ F,
      (graphic n).r (insert g (F.erase e)) = (graphic n).r G.edgeFinset := by
  obtain ⟨FE, forest, sp, _⟩ := basis_data hF
  set E := G.edgeFinset with hE
  induction e using Sym2.ind with | _ a b =>
  have ab : G.Adj a b := by
    have := FE eF
    rwa [hE, mem_edgeFinset] at this
  set F' := F.erase s(a, b) with hF'
  have cut : ¬ (gr F').Reachable a b := forest a b eF ab.ne
  -- walk around the edge and find where the forest must be left
  have find : ∃ c d : Fin n, G.Adj c d ∧ s(c, d) ≠ s(a, b) ∧ (gr F').Reachable a c ∧
      ¬ (gr F').Reachable a d := by
    obtain ⟨p⟩ := br _ _ ab
    obtain ⟨t, _, t1, t2⟩ := p.exists_boundary_dart {u | (gr F').Reachable a u}
      (Reachable.refl a) cut
    have h := (deleteEdges_adj.1 t.adj)
    exact ⟨t.fst, t.snd, h.1, fun c => h.2 (Set.mem_singleton_iff.2 c), t1, t2⟩
  obtain ⟨c, d, cd, ne, ac, ad⟩ := find
  have cdE : s(c, d) ∈ E := by rw [hE, mem_edgeFinset]; exact cd
  have cdF : s(c, d) ∉ F := fun h => ad (ac.trans (Adj.reachable
    ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_erase.2 ⟨ne, h⟩), cd.ne⟩)))
  refine ⟨s(c, d), Finset.mem_sdiff.2 ⟨cdE, cdF⟩, ?_⟩
  have Fcd : (gr F).Reachable c d := by
    have r : (gr E).Reachable c d :=
      Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 cdE, cd.ne⟩)
    -- the forest spans the graph
    have eqc : ∀ u v, (gr E).Reachable u v → (gr F).Reachable u v := by
      intro u v h
      by_contra hn
      have lt : kc E < kc F := by
        have img : ∀ X ∈ comps F univ, ∀ u ∈ X, X = comp F u := fun X hX u hu =>
          comp_of_mem_comps hX hu
        have surj : Set.SurjOn (fun X : Finset (Fin n) => comp E (if h : X.Nonempty then h.choose
            else u)) (comps F univ) (comps E univ) := by
          intro Y hY
          obtain ⟨y, _, rfl⟩ := mem_image.1 hY
          have ne : (comp F y).Nonempty := ⟨y, self_mem_comp _ _⟩
          refine ⟨comp F y, mem_image_of_mem _ (mem_univ y), ?_⟩
          dsimp only
          rw [dite_eq_left ne]
          exact comp_eq_iff.2 (reach_mono FE (mem_comp.1 ne.choose_spec)).symm
        refine lt_of_le_of_ne (kc_anti FE) fun eq => hn ?_
        have inj := injOn_of_surjOn_of_card_le _ (fun X _ => mem_image_of_mem _ (mem_univ _))
          surj (le_of_eq eq.symm)
        have val : ∀ y, comp E (if h : (comp F y).Nonempty then h.choose else u) = comp E y := by
          intro y
          have ne : (comp F y).Nonempty := ⟨y, self_mem_comp _ _⟩
          rw [dite_eq_left ne]
          exact comp_eq_iff.2 (reach_mono FE (mem_comp.1 ne.choose_spec)).symm
        have := inj (mem_image_of_mem (comp F) (mem_univ u))
          (mem_image_of_mem (comp F) (mem_univ v))
          (show _ = _ by dsimp only; rw [val u, val v]; exact comp_eq_iff.2 h)
        exact comp_eq_iff.1 this
      omega
    exact eqc c d r
  -- the path from `c` to `d` in the forest uses the removed edge
  have joined : (gr (insert s(c, d) F')).Reachable a b := by
    have e1 : F = insert s(a, b) F' := (insert_erase eF).symm
    rw [e1] at Fcd
    have mono : F' ⊆ insert s(c, d) F' := subset_insert _ _
    have adj : (gr (insert s(c, d) F')).Reachable c d :=
      Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_insert_self _ _), cd.ne⟩)
    have ac' := reach_mono mono ac
    rcases reach_insert Fcd with h | ⟨h1, h2⟩
    · exact absurd (ac.trans h) ad
    have db : (gr F').Reachable d b := by
      rcases h2 with h2 | h2
      · exact absurd h2.symm ad
      · exact h2
    exact ac'.trans (adj.trans (reach_mono mono db))
  change n - kc (insert s(c, d) F') = n - kc E
  have h1 := kc_insert_reach joined
  have h2 : kc (insert s(a, b) (insert s(c, d) F')) = kc E := by
    rw [insert_comm, hF', insert_erase eF]
    have a1 := kc_anti (show F ⊆ insert s(c, d) F from subset_insert _ _)
    have a2 := kc_anti (show insert s(c, d) F ⊆ E from insert_subset cdE FE)
    omega
  omega

/-- Degree `2`: the number of spanning forests is not much larger than the value at `(x, 1)`. -/
lemma T_two {G : SimpleGraph (Fin n)} (reg : ∀ v, G.degree v = 2) (x0 : 0 ≤ x) :
    T G.edgeFinset 1 1 ≤ (G.edgeFinset.card.choose (kc G.edgeFinset) : ℝ)
      * T G.edgeFinset x 1 := by
  set E := G.edgeFinset with hE
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ E} ≃ Fin E.card) := by
    exact_mod_cast orders_nonempty E
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, tut_average, tut_average, mul_sum]
  refine sum_le_sum fun F hF => ?_
  obtain ⟨FE, _, _, card⟩ := basis_data hF
  have nE : E.card = n := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => reg v, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, ← hE] at h
    omega
  have Dk : (E \ F).card = kc E := by omega
  set H' : Finset {e // e ∈ E} := univ.filter fun e => e.1 ∈ E \ F with hH'
  have hH'c : H'.card = kc E := by
    rw [← Dk]
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun a _ b _ h => Subtype.ext h) fun e he => ?_
    exact ⟨⟨e, (Finset.mem_sdiff.1 he).1⟩, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
  have hm : Fintype.card {e // e ∈ E} = E.card := Fintype.card_coe E
  set g : ({e // e ∈ E} ≃ Fin E.card) → ℝ :=
    fun σ => (graphic n).act (keyOf E σ) x 1 E F with hg
  have g0 : ∀ σ, 0 ≤ g σ := fun σ => by
    simp only [hg, Rk.act, one_pow, mul_one]; exact pow_nonneg x0 _
  have front1 : ∀ σ, g (front hm H' σ) = 1 := by
    intro σ
    set τ := front hm H' σ with hτ
    have key : ∀ (a b : Sym2 (Fin n)) (ha : a ∈ E) (hb : b ∈ E),
        (keyOf E τ a < keyOf E τ b
          ↔ frontKey H' σ ⟨a, ha⟩ < frontKey H' σ ⟨b, hb⟩) := by
      intro a b ha hb
      simp only [keyOf, dite_eq_left ha, dite_eq_left hb]
      rw [← Fin.lt_def, hτ, front, ordOf_lt]
    have IA0 : (graphic n).IA (keyOf E τ) E F = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨eF, minimal⟩ := (graphic n).mem_IA.1 he
      obtain ⟨f, fD, hr⟩ := exchange_reach hF eF fun _ _ => no_bridge reg
      have le := minimal f fD hr
      have fE := (Finset.mem_sdiff.1 fD).1
      have lt : keyOf E τ f < keyOf E τ e := by
        have mf : (⟨f, fE⟩ : {e // e ∈ E}) ∈ H' := mem_filter.2 ⟨mem_univ _, fD⟩
        have me : (⟨e, FE eF⟩ : {e // e ∈ E}) ∉ H' := fun h =>
          (Finset.mem_sdiff.1 (mem_filter.1 h).2).2 eF
        rw [key f e fE (FE eF), frontKey, frontKey, ite_eq_left mf, ite_eq_right me]
        exact lt_of_lt_of_le (σ _).isLt (Nat.le_add_right _ _)
      omega
    simp only [hg, Rk.act, one_pow, mul_one, IA0, card_empty, pow_zero]
  have h := sum_front_le hm H' g g0
  rw [sum_congr rfl fun σ _ => front1 σ, hH'c] at h
  refine le_trans (sum_le_sum fun σ _ => ?_) h
  simp [Rk.act]

lemma log_choose_le {m k : ℕ} (hk : k ≤ m) {t : ℝ} (t0 : 0 < t) :
    Real.log (m.choose k) ≤ m * Real.log (1 + t) - k * Real.log t := by
  have pos : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  have h : (m.choose k : ℝ) * t ^ k ≤ (1 + t) ^ m := by
    rw [add_comm, add_pow]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => t ^ j * 1 ^ (m - j) * m.choose j)
      (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hk)))
    rw [one_pow]; ring
  have l := Real.log_le_log (mul_pos pos (pow_pos t0 _)) h
  rw [Real.log_mul pos.ne' (pow_pos t0 _).ne', Real.log_pow, Real.log_pow] at l
  linarith

/-- Degree `2`, `0 ≤ x < 1`, `y ≥ 1`. -/
lemma two_limit (x0 : 0 ≤ x) (x1 : x < 1) (y1 : 1 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq 2 n G →
      (∀ i, 0 < T (G i).edgeFinset x y) ∧
        Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  obtain ⟨t, ht⟩ := log_limit_of_one_le 2 le_rfl 1 y le_rfl y1
  refine ⟨t, fun n G hG => ?_⟩
  obtain ⟨_, lim⟩ := ht n G hG
  have y0 : 0 < y := zero_lt_one.trans_le y1
  have pos : ∀ i, 0 < T (G i).edgeFinset x y := by
    intro i
    have h1 := T_one_pos (G i).edgeFinset one_pos
    have h2 := h1.trans_le (T_two (fun v => hG.reg i v) x0)
    exact (pos_of_mul_pos_right h2 (Nat.cast_nonneg _)).trans_le
      (T_mono_y _ x0 zero_le_one y1)
  refine ⟨pos, ?_⟩
  have upper : ∀ i, T (G i).edgeFinset x y ≤ T (G i).edgeFinset 1 y := by
    intro i
    refine (T_le_of_act (x' := 1) (y' := y) (K := 1) fun σ F _ => ?_).trans_eq (one_mul _)
    rw [one_mul]
    exact (act_le_y _ x0 x1.le y1 σ).1
  have lower : ∀ i, T (G i).edgeFinset 1 y ≤ (y ^ kc (G i).edgeFinset
      * ((G i).edgeFinset.card.choose (kc (G i).edgeFinset) : ℝ)) * T (G i).edgeFinset x y := by
    intro i
    have h1 : T (G i).edgeFinset 1 y ≤ y ^ kc (G i).edgeFinset * T (G i).edgeFinset 1 1 := by
      refine T_le_of_act fun σ F hF => ?_
      obtain ⟨_, _, _, card⟩ := basis_data hF
      have nE : (G i).edgeFinset.card = n i := by
        have h := card_edges hG i
        omega
      have Dk : ((G i).edgeFinset \ F).card = kc (G i).edgeFinset := by omega
      have h := (act_le_y (x := 1) _ zero_le_one le_rfl y1 σ (F := F)).2.1
      rw [Dk] at h
      refine h.trans_eq ?_
      simp [Rk.act]
    have h2 := T_two (fun v => hG.reg i v) x0
    have h3 := T_mono_y (G i).edgeFinset x0 zero_le_one y1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
      (pow_nonneg y0.le _)
  have diff : Tendsto (fun i => Real.log (T (G i).edgeFinset 1 y) / n i
      - Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    set s := ε / 2 with hs
    have s0 : 0 < s := half_pos ε0
    have kl := (kc_div_tendsto (le_refl 2) hG).mul_const (Real.log y - Real.log s)
    rw [zero_mul] at kl
    filter_upwards [kl.eventually (gt_mem_nhds (half_pos ε0)),
      hG.top.eventually_ge_atTop 1] with i hi hn
    have nn : (0 : ℝ) < n i := by exact_mod_cast hn
    have nE : (G i).edgeFinset.card = n i := by
      have h := card_edges hG i
      omega
    set k := kc (G i).edgeFinset with hk
    have kn : k ≤ (G i).edgeFinset.card := nE.symm ▸ kc_le_n _
    have T1 : 0 < T (G i).edgeFinset 1 y := (pos i).trans_le (upper i)
    have ch : (0 : ℝ) < (G i).edgeFinset.card.choose k := by exact_mod_cast Nat.choose_pos kn
    have l1 := Real.log_le_log (pos i) (upper i)
    have l2 := Real.log_le_log T1 (lower i)
    rw [Real.log_mul (mul_pos (pow_pos y0 _) ch).ne' (pos i).ne',
      Real.log_mul (pow_pos y0 _).ne' ch.ne', Real.log_pow] at l2
    have l3 := log_choose_le kn s0
    rw [nE] at l3 l2
    have l4 : Real.log (1 + s) ≤ s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + s by linarith)
      linarith
    have l5 := mul_le_mul_of_nonneg_left l4 (Nat.cast_nonneg (α := ℝ) (n i))
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 l1) nn.le),
      div_lt_iff₀ nn]
    rw [div_mul_eq_mul_div, div_lt_iff₀ nn] at hi
    have e : ε = s + s := by rw [hs]; ring
    have e' : ε / 2 = s := hs.symm
    rw [e'] at hi
    rw [e]
    linear_combination l2 + l3 + l5 + hi
  have h := lim.sub diff
  rw [sub_zero] at h
  exact h.congr fun i => by ring

/-! ## All degrees, `y > 1` and `y = 1` -/

lemma above_limit (d : ℕ) (hd : 2 ≤ d) (w0 : 0 < w) (x0 : 0 ≤ x) (x1 : x < 1) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (x = 0 → ∀ i, Bridgeless (G i)) →
      (∀ i, 0 < n i → 0 < T (G i).edgeFinset x (1 + w)) ∧
        Tendsto (fun i => Real.log (T (G i).edgeFinset x (1 + w)) / n i) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    obtain ⟨t, ht⟩ := two_limit x0 x1 (show 1 ≤ 1 + w by linarith)
    exact ⟨t, fun n G hG _ => ⟨fun i _ => (ht n G hG).1 i, (ht n G hG).2⟩⟩
  · exact mid_limit d h w0 x0 x1

lemma endpoint_limit (d : ℕ) (hd : 2 ≤ d) (x0 : 0 ≤ x) (x1 : x < 1) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (x = 0 → ∀ i, Bridgeless (G i)) →
      (∀ i, 0 < n i → 0 < T (G i).edgeFinset x 1) ∧
        Tendsto (fun i => Real.log (T (G i).edgeFinset x 1) / n i) atTop (𝓝 t) := by
  choose tm htm using fun m : ℕ => above_limit (w := 1 / (m + 1)) (x := x) d hd
    (by positivity) x0 x1
  set e : ℕ → ℝ := fun m => d / 2 * Real.log (1 + 1 / (m + 1)) with he
  have e0 : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h
    have g := (h.log one_ne_zero).const_mul ((d : ℝ) / 2)
    rwa [Real.log_one, mul_zero] at g
  have up : ∀ (m : ℕ) (E : Finset (Sym2 (Fin m))) (y : ℝ), 1 ≤ y →
      T E x y ≤ y ^ E.card * T E x 1 := by
    intro m E y y1
    refine T_le_of_act fun σ F _ => ?_
    refine (act_le_y _ x0 x1.le y1 σ).2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ y1 (card_le_card sdiff_subset)) ?_)
    exact mul_nonneg (pow_nonneg x0 _) (pow_nonneg zero_le_one _)
  refine ⟨limUnder atTop tm, fun n G hG bl => ?_⟩
  have pos : ∀ i, 0 < n i → 0 < T (G i).edgeFinset x 1 := by
    intro i hn
    have h := ((htm 0 n G hG bl).1 i hn).trans_le
      (up _ (G i).edgeFinset _ (le_add_of_nonneg_right (by positivity)))
    exact pos_of_mul_pos_right h (pow_nonneg (add_nonneg zero_le_one (by positivity)) _)
  refine ⟨pos, ?_⟩
  refine limit_of_approx (b := fun m i =>
    Real.log (T (G i).edgeFinset x (1 + 1 / (m + 1))) / n i) (fun m => ?_) e0
    (fun m => (htm m n G hG bl).2)
  filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
  have nn : (0 : ℝ) < n i := by exact_mod_cast hn
  set E := (G i).edgeFinset with hE
  set y := 1 + 1 / ((m : ℝ) + 1) with hy
  have y1 : 1 ≤ y := by
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have y0 : 0 < y := zero_lt_one.trans_le y1
  have p1 := pos i hn
  rw [← hE] at p1
  have low : T E x 1 ≤ T E x y := T_mono_y _ x0 zero_le_one y1
  have l1 := Real.log_le_log p1 low
  have l2 := Real.log_le_log (p1.trans_le low) (up _ E y y1)
  rw [Real.log_mul (pow_pos y0 _).ne' p1.ne', Real.log_pow] at l2
  have card : (2 : ℝ) * E.card = n i * d := by exact_mod_cast card_edges hG i
  have ce : (E.card : ℝ) = n i * d / 2 := by linarith
  rw [ce] at l2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (div_le_div_of_nonneg_right l1 nn.le)),
    ← sub_div, div_le_iff₀ nn]
  simp only [he, ← hy]
  linear_combination l2

/-- The limit of the normalised logarithm for `0 ≤ x < 1`, `y ≥ 1`; on the line `x = 0` for graphs
without bridges. -/
theorem log_limit_of_lt_one (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (x0 : 0 ≤ x) (x1 : x < 1)
    (y1 : 1 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (x = 0 → ∀ i, Bridgeless (G i)) →
      (∀ i, 0 < n i → 0 < T (G i).edgeFinset x y) ∧
        Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le y1 with h | h
  · subst h
    exact endpoint_limit d hd x0 x1
  · obtain ⟨t, ht⟩ := above_limit (w := y - 1) d hd (by linarith) x0 x1
    rw [show 1 + (y - 1) = y by ring] at ht
    exact ⟨t, ht⟩

end RandomClusterRegular
