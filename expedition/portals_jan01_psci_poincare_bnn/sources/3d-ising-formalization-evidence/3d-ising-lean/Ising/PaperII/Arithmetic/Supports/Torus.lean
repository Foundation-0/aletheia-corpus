import Ising.PaperII.Arithmetic.Supports.Lattice

set_option autoImplicit false

/-!
# Paper II, stage P2J: connected supports on the torus, lifting and placements

Source: `appendices/A-finite-lattice.tex`, l.143-171 (the proof of (eq:stable)), of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. The paper assumes `L > 2m`; `L ≥ 2m`
suffices and is what the statements use.

* `p2J_step_unique`: for `L ≥ 3` "each oriented edge has a unique signed unit step";
* `p2J_closed_walk`: a closed walk with fewer than `L` steps has displacement zero;
* `p2J_lift`, `p2J_lift_path`, `p2J_lift_unique`: the lift of a rooted connected support with at
  most `m` vertices: existence, independence of the path, injectivity, preservation of the induced
  edges, uniqueness;
* `p2J_reduce`: reduction modulo `L` introduces neither coincidences nor new adjacencies in a
  connected set of at most `m` sites of `ℤ³`;
* `p2J_card_placements`, `p2J_card_placements_at`, `p2J_card_rooted`: a class of `s` vertices has
  exactly `V = L³` placements, `s` of them through a given torus vertex, `Vs` rooted ones;
* `p2J_placements_disjoint`, `p2J_torus_supports`: different classes have different placements,
  and every connected torus support with at most `m` vertices is a placement;
* `p2J_stable` (eq:stable).
-/

open Polynomial

namespace Ising3D

/-! ### The torus graph -/

/-- A signed unit step of `ℤ³`: `e = ±e_i`. -/
def p2J_isStep (e : Site) : Prop := ∃ i, e = unitVec i ∨ e = -unitVec i

/-- Adjacency on the torus of side `L ≥ 2`. -/
theorem p2J_torus_adj (L : ℕ) (hL : 2 ≤ L) (x y : InfraSite L) :
    (p2J_torus L).Adj x y ↔ ∃ i, y = x + infraUnit L i ∨ x = y + infraUnit L i := by
  rw [p2J_torus, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨fun h ↦ infraUnit_ne_zero hL i (left_eq_add.mp h), Or.inl ⟨i, rfl⟩⟩
    · exact ⟨fun h ↦ infraUnit_ne_zero hL i (left_eq_add.mp h.symm), Or.inr ⟨i, rfl⟩⟩

open Classical in
/-- `e(S) ≤ 3|S|` on the torus. -/
theorem p2J_edgesIn_torus_le (L : ℕ) (S : Finset (InfraSite L)) :
    p2B_edgesIn (p2J_torus L) S ≤ 3 * S.card := by
  have hsub : S.sym2.filter (fun e ↦ e ∈ (p2J_torus L).edgeSet) ⊆
      (exAH_cBonds (infraUnit L) S).image fun q ↦ s(q.1, q.1 + infraUnit L q.2) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet] at he
      rw [p2J_torus, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_image]
      obtain ⟨⟨hx, hy⟩, -, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := he
      · exact ⟨(x, i), by simp [exAH_cBonds, hx, hy], rfl⟩
      · exact ⟨(y, i), by simp [exAH_cBonds, hx, hy], Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (exAH_cBonds_card_le (infraUnit L) S))

open Classical in
/-- For `L ≥ 3` the weight `y^{3|S| - e(S)}` of the torus graph is the one of the library's
torus polynomial `exAH_Q L`. -/
theorem p2J_wt_torus (L : ℕ) (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    p2J_wt (p2J_torus L) S = exAH_cW (infraUnit L) S := by
  have h : p2B_edgesIn (p2J_torus L) S = (exAH_cBonds (infraUnit L) S).card := by
    symm
    refine Finset.card_bij (fun q _ ↦ s(q.1, q.1 + infraUnit L q.2)) ?_
      (fun q _ q' _ h ↦ infra_bond_injective L hL h) ?_
    · rintro ⟨x, i⟩ hq
      simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hq
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
      exact ⟨hq, (p2J_torus_adj L (by omega) _ _).2 ⟨i, Or.inl rfl⟩⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet,
          p2J_torus_adj L (by omega : 2 ≤ L)] at he
        obtain ⟨⟨hx, hy⟩, i, rfl | rfl⟩ := he
        · exact ⟨(x, i), by simp [exAH_cBonds, hx, hy], rfl⟩
        · exact ⟨(y, i), by simp [exAH_cBonds, hx, hy], Sym2.eq_swap⟩
  rw [p2J_wt, p2J_gwt, h, exAH_cW]

/-! ### Lifting -/

/-- The coordinates of a signed unit step are at most one in absolute value. -/
theorem p2J_isStep_abs_le {e : Site} (he : p2J_isStep e) (j : Fin 3) : |e j| ≤ 1 := by
  obtain ⟨i, rfl | rfl⟩ := he <;> by_cases h : j = i <;> simp [unitVec, h]

/-- A signed unit step has `ℓ¹`-norm one. -/
theorem p2J_isStep_norm {e : Site} (he : p2J_isStep e) : ∑ j, |e j| = 1 := by
  obtain ⟨i, rfl | rfl⟩ := he
  · rw [Finset.sum_eq_single i]
    · simp [unitVec]
    · intro j _ hj
      simp [unitVec, hj]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp [unitVec]
    · intro j _ hj
      simp [unitVec, hj]
    · simp

/-- Reduction modulo `L` commutes with negation. -/
theorem p2J_embed_neg (L : ℕ) (x : Site) : infraEmbed L (-x) = -infraEmbed L x := by
  rw [← zero_sub, infraEmbed_sub, infraEmbed_zero, zero_sub]

/-- **"Each oriented edge has a unique signed unit step since `L ≥ 3`."** -/
theorem p2J_step_unique (L : ℕ) (hL : 3 ≤ L) (x y : InfraSite L) (h : (p2J_torus L).Adj x y) :
    ∃! e : Site, p2J_isStep e ∧ y = x + infraEmbed L e := by
  obtain ⟨i, hi⟩ := (p2J_torus_adj L (by omega) x y).1 h
  have huniq : ∀ e e' : Site, p2J_isStep e → p2J_isStep e' →
      infraEmbed L e = infraEmbed L e' → e = e' := by
    intro e e' he he' hee
    refine exAH_embed_eq L e e' (fun j ↦ ?_) hee
    have h1 := abs_le.1 (p2J_isStep_abs_le he j)
    have h2 := abs_le.1 (p2J_isStep_abs_le he' j)
    rw [abs_lt]
    constructor <;> omega
  rcases hi with rfl | rfl
  · refine ⟨unitVec i, ⟨⟨i, Or.inl rfl⟩, by rw [infraEmbed_unitVec]⟩, ?_⟩
    rintro e ⟨he, h1⟩
    refine huniq e _ he ⟨i, Or.inl rfl⟩ ?_
    rw [infraEmbed_unitVec]
    exact (add_left_cancel h1).symm
  · refine ⟨-unitVec i, ⟨⟨i, Or.inr rfl⟩, ?_⟩, ?_⟩
    · rw [p2J_embed_neg, infraEmbed_unitVec, add_neg_cancel_right]
    · rintro e ⟨he, h1⟩
      refine huniq e _ he ⟨i, Or.inr rfl⟩ ?_
      rw [p2J_embed_neg, infraEmbed_unitVec, eq_neg_iff_add_eq_zero, add_comm]
      rw [add_assoc] at h1
      exact left_eq_add.1 h1

/-- **"The displacement of a simple cycle belongs to `Lℤ³` and has `ℓ¹`-norm at most `m < L`, so
it is zero"**, for any closed walk with `n < L` steps `s_1, …, s_n`. -/
theorem p2J_closed_walk (L n : ℕ) (hn : n < L) (s : Fin n → Site) (hs : ∀ j, p2J_isStep (s j))
    (h : infraEmbed L (∑ j, s j) = 0) :
    (∀ i, (L : ℤ) ∣ (∑ j, s j) i) ∧ ∑ i, |(∑ j, s j) i| ≤ (n : ℤ) ∧ ∑ j, s j = 0 := by
  have hdvd : ∀ i, (L : ℤ) ∣ (∑ j, s j) i := by
    intro i
    have h1 : (((∑ j, s j) i : ℤ) : ZMod L) = 0 := congrFun h i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have hnorm : ∑ i, |(∑ j, s j) i| ≤ (n : ℤ) := by
    calc ∑ i, |(∑ j, s j) i| ≤ ∑ i, ∑ j, |s j i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_apply]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, ∑ i, |s j i| := Finset.sum_comm
      _ = ∑ _j : Fin n, 1 := Finset.sum_congr rfl fun j _ ↦ p2J_isStep_norm (hs j)
      _ = (n : ℤ) := by simp
  refine ⟨hdvd, hnorm, ?_⟩
  funext i
  refine Int.eq_zero_of_abs_lt_dvd (hdvd i) (lt_of_le_of_lt ?_ (by exact_mod_cast hn :
    (n : ℤ) < L))
  exact (Finset.single_le_sum (f := fun k ↦ |(∑ j, s j) k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans hnorm

/-- In a connected set of at most `m` vertices, every vertex is reached from any other one in at
most `m - 1` steps. -/
theorem p2J_conn_reach {W : Type*} [DecidableEq W] (adj : W → W → Prop) (G : SimpleGraph W)
    (hG : ∀ a b, G.Adj a b → adj a b ∨ adj b a) (m : ℕ) (B : Finset W) (hB : p2J_conn G B)
    (hc : B.card ≤ m) (b : W) (hb : b ∈ B) (v : W) (hv : v ∈ B) :
    exAH_reach adj (m - 1) b v := by
  classical
  refine exAH_comp_reach adj hb hc ?_
  rw [exAH_comp, Finset.mem_filter]
  refine ⟨hv, Relation.ReflTransGen.mono ?_ _ _ (((p2J_conn_iff G B).1 hB).2 b hb v hv)⟩
  exact fun a c h ↦ ⟨hG a c h.1, h.2⟩

/-- The same on the torus, for the adjacency relation of the library. -/
theorem p2J_torus_reach (L m : ℕ) (B : Finset (InfraSite L)) (hB : p2J_conn (p2J_torus L) B)
    (hc : B.card ≤ m) (b : InfraSite L) (hb : b ∈ B) (v : InfraSite L) (hv : v ∈ B) :
    exAH_reach (exAH_cAdj (infraUnit L)) (m - 1) b v :=
  p2J_conn_reach _ (p2J_torus L) (fun a c h ↦ by
    rw [p2J_torus, SimpleGraph.fromRel_adj] at h
    exact h.2) m B hB hc b hb v hv

/-- A connected set of at most `m` sites of `ℤ³` containing the origin lies in the
graph-distance ball of radius `m - 1`. -/
theorem p2J_subset_ball (m : ℕ) (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A)
    (hc : A.card ≤ m) (h0 : (0 : Site) ∈ A) : A ⊆ exAH_ball 0 (m - 1) := by
  intro v hv
  have h := p2J_conn_reach (exAH_cAdj unitVec) (p2J_lat 3)
    (fun a c h ↦ by
      obtain ⟨i, h | h⟩ := h
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩) m A hA hc 0 h0 v hv
  obtain ⟨x, hx, rfl⟩ := exAH_reach_cayley unitVec (fun x : Site ↦ x) (fun _ _ ↦ rfl) 0 (m - 1) v h
  exact hx

/-- **The lift of a rooted torus support.** A connected support `B` of at most `m` vertices with
root `b` on the torus of side `L ≥ 2m` has a lift `ℓ : B → ℤ³` with `ℓ(b) = 0` that follows the
signed unit steps, is injective, projects back to `B`, and preserves every induced edge. -/
theorem p2J_lift (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (B : Finset (InfraSite L))
    (hB : p2J_conn (p2J_torus L) B) (hc : B.card ≤ m) (b : InfraSite L) (hb : b ∈ B) :
    ∃ ℓ : InfraSite L → Site, ℓ b = 0 ∧ (∀ v ∈ B, infraEmbed L (ℓ v) + b = v) ∧
      Set.InjOn ℓ B ∧
      (∀ u ∈ B, ∀ v ∈ B, ∀ e, p2J_isStep e → v = u + infraEmbed L e → ℓ v = ℓ u + e) ∧
      ∀ u ∈ B, ∀ v ∈ B, (p2J_lat 3).Adj (ℓ u) (ℓ v) ↔ (p2J_torus L).Adj u v := by
  classical
  set φ : Site → InfraSite L := fun x ↦ infraEmbed L x + b with hφ
  have hφ0 : φ 0 = b := by
    show infraEmbed L 0 + b = b
    rw [infraEmbed_zero, zero_add]
  have hstep : ∀ x d, φ (x + unitVec d) = φ x + infraUnit L d := exAH_chart_add L b
  have hinj := exAH_chart_injOn L m hm hL b
  have hex : ∀ v ∈ B, ∃ x ∈ exAH_ball 0 (m - 1), φ x = v := by
    intro v hv
    have h := p2J_torus_reach L m B hB hc b hb v hv
    rw [← hφ0] at h
    exact exAH_reach_cayley (infraUnit L) φ hstep 0 (m - 1) v h
  choose! ℓ hball hℓ using hex
  have h0 : ℓ b = 0 := hinj (hball b hb) (exAH_self_mem_ball 0 (m - 1))
    ((hℓ b hb).trans hφ0.symm)
  have hst : ∀ u ∈ B, ∀ v ∈ B, ∀ e, p2J_isStep e → v = u + infraEmbed L e → ℓ v = ℓ u + e := by
    intro u hu v hv e he h
    refine exAH_embed_eq L _ _ (fun i ↦ ?_) ?_
    · have h1 := abs_le.1 (exAH_ball_coord (m - 1) _ (hball u hu) i)
      have h2 := abs_le.1 (exAH_ball_coord (m - 1) _ (hball v hv) i)
      have h3 := abs_le.1 (p2J_isStep_abs_le he i)
      rw [Pi.add_apply, abs_lt]
      constructor <;> omega
    · have h1 : infraEmbed L (ℓ v) + b = v := hℓ v hv
      have h2 : infraEmbed L (ℓ u) + b = u := hℓ u hu
      rw [infraEmbed_add]
      refine add_right_cancel (b := b) ?_
      rw [h1, add_right_comm, h2, h]
  refine ⟨ℓ, h0, hℓ, ?_, hst, ?_⟩
  · intro u hu v hv h
    rw [← hℓ u hu, ← hℓ v hv, h]
  · intro u hu v hv
    rw [p2J_torus_adj L (by omega)]
    constructor
    · rintro ⟨i, h | h⟩
      · refine ⟨i, Or.inl ?_⟩
        calc v = φ (ℓ v) := (hℓ v hv).symm
          _ = φ (ℓ u + unitVec i) := congrArg φ h
          _ = φ (ℓ u) + infraUnit L i := hstep _ i
          _ = u + infraUnit L i := by rw [hℓ u hu]
      · refine ⟨i, Or.inr ?_⟩
        calc u = φ (ℓ u) := (hℓ u hu).symm
          _ = φ (ℓ v + unitVec i) := congrArg φ h
          _ = φ (ℓ v) + infraUnit L i := hstep _ i
          _ = v + infraUnit L i := by rw [hℓ v hv]
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inl (hst u hu v hv (unitVec i) ⟨i, Or.inl rfl⟩ (by
          rw [infraEmbed_unitVec, h]))⟩
      · exact ⟨i, Or.inr (hst v hv u hu (unitVec i) ⟨i, Or.inl rfl⟩ (by
          rw [infraEmbed_unitVec, h]))⟩

/-- **"Lifting along paths is independent of the chosen path."** Two walks inside a connected
support `B` of at most `m ≤ L/2` vertices with the same end points have the same displacement in
`ℤ³`; the walks are `p_0, …, p_n` and `p'_0, …, p'_{n'}` with signed unit steps `s_i`, `s'_i`. -/
theorem p2J_lift_path (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (B : Finset (InfraSite L))
    (hB : p2J_conn (p2J_torus L) B) (hc : B.card ≤ m) (n n' : ℕ) (p p' : ℕ → InfraSite L)
    (s s' : ℕ → Site) (hp : ∀ i ≤ n, p i ∈ B) (hp' : ∀ i ≤ n', p' i ∈ B)
    (hs : ∀ i < n, p2J_isStep (s i) ∧ p (i + 1) = p i + infraEmbed L (s i))
    (hs' : ∀ i < n', p2J_isStep (s' i) ∧ p' (i + 1) = p' i + infraEmbed L (s' i))
    (h0 : p 0 = p' 0) (h1 : p n = p' n') :
    ∑ i ∈ Finset.range n, s i = ∑ i ∈ Finset.range n', s' i := by
  obtain ⟨ℓ, -, -, -, hst, -⟩ := p2J_lift L m hm hL B hB hc (p 0) (hp 0 (Nat.zero_le n))
  have key : ∀ (N : ℕ) (q : ℕ → InfraSite L) (r : ℕ → Site), (∀ i ≤ N, q i ∈ B) →
      (∀ i < N, p2J_isStep (r i) ∧ q (i + 1) = q i + infraEmbed L (r i)) →
      ∀ k ≤ N, ℓ (q k) = ℓ (q 0) + ∑ i ∈ Finset.range k, r i := by
    intro N q r hq hr k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := hr k (by omega)
      rw [hst (q k) (hq k (by omega)) (q (k + 1)) (hq (k + 1) hk) (r k) h1 h2, ih (by omega),
        Finset.sum_range_succ, add_assoc]
  have h2 := key n p s hp hs n le_rfl
  have h3 := key n' p' s' hp' hs' n' le_rfl
  rw [h1, h0, h3] at h2
  exact (add_left_cancel h2).symm

/-- **"Uniqueness of the rooted lift."** For a connected support `B` of at most `m` vertices with
root `b` on the torus of side `L ≥ 2m` there is exactly one connected `A ⊆ ℤ³` containing `0`, with
as many points as `B`, whose placement at `b` is `B`. -/
theorem p2J_lift_unique (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (B : Finset (InfraSite L))
    (hB : p2J_conn (p2J_torus L) B) (hc : B.card ≤ m) (b : InfraSite L) (hb : b ∈ B) :
    ∃! A : Finset Site, 0 ∈ A ∧ p2J_conn (p2J_lat 3) A ∧ A.card = B.card ∧
      p2J_place L b A = B := by
  classical
  obtain ⟨ℓ, h0, hℓ, hinj, -, hadj⟩ := p2J_lift L m hm hL B hB hc b hb
  refine ⟨B.image ℓ, ⟨?_, ?_, Finset.card_image_of_injOn hinj, ?_⟩, ?_⟩
  · exact h0 ▸ Finset.mem_image_of_mem ℓ hb
  · exact p2J_conn_image _ _ ℓ B (fun u hu v hv h ↦ (hadj u hu v hv).2 h) hB
  · rw [p2J_place, Finset.image_image]
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Function.comp_apply, hℓ v hv]
      exact hv
    · exact fun hw ↦ ⟨w, hw, hℓ w hw⟩
  · rintro A ⟨hA0, hAc, hAcard, hAB⟩
    have h1 : B.image ℓ ⊆ exAH_ball 0 (m - 1) := by
      refine p2J_subset_ball m _ (p2J_conn_image _ _ ℓ B
        (fun u hu v hv h ↦ (hadj u hu v hv).2 h) hB) ?_ (h0 ▸ Finset.mem_image_of_mem ℓ hb)
      rwa [Finset.card_image_of_injOn hinj]
    have h2 : A ⊆ exAH_ball 0 (m - 1) := p2J_subset_ball m A hAc (hAcard.le.trans hc) hA0
    refine exAH_image_injOn_powerset _ _ (exAH_chart_injOn L m hm hL b)
      (Finset.mem_coe.2 (Finset.mem_powerset.2 h2)) (Finset.mem_coe.2 (Finset.mem_powerset.2 h1)) ?_
    have h3 : (B.image ℓ).image (fun x : Site ↦ infraEmbed L x + b) = B := by
      rw [Finset.image_image]
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [Function.comp_apply, hℓ v hv]
        exact hv
      · exact fun hw ↦ ⟨w, hw, hℓ w hw⟩
    rw [h3]
    exact hAB

/-- The coordinate differences within a connected set of at most `m` sites are at most
`m - 1`. -/
theorem p2J_diff_le (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A) (m : ℕ) (hc : A.card ≤ m) :
    ∀ u ∈ A, ∀ v ∈ A, ∀ i, |u i - v i| ≤ (m : ℤ) - 1 := by
  intro u hu v hv i
  have h1 := p2J_side_le_card A hA i
  have h2 := p2J_lo_le hu i
  have h3 := p2J_le_hi hu i
  have h4 := p2J_lo_le hv i
  have h5 := p2J_le_hi hv i
  rw [p2J_side] at h1
  rw [abs_le]
  constructor <;> omega

/-- A placement is injective on a connected set of at most `m < L` sites. -/
theorem p2J_place_injOn (L m : ℕ) (hL : m < L) (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A)
    (hc : A.card ≤ m) (x : InfraSite L) :
    Set.InjOn (fun v : Site ↦ infraEmbed L v + x) A := by
  intro u hu v hv h
  refine exAH_embed_eq L u v (fun i ↦ ?_) (add_right_cancel h)
  have h1 := p2J_diff_le A hA m hc u hu v hv i
  omega

/-- A placement reflects the generators on a connected set of at most `m < L` sites. -/
theorem p2J_place_refl (L m : ℕ) (hL : m < L) (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A)
    (hc : A.card ≤ m) (x : InfraSite L) (u : Site) (hu : u ∈ A) (v : Site) (hv : v ∈ A)
    (i : Fin 3) (h : infraEmbed L v + x = infraEmbed L u + x + infraUnit L i) :
    v = u + unitVec i := by
  rw [← exAH_chart_add] at h
  refine exAH_embed_eq L v (u + unitVec i) (fun j ↦ ?_) (add_right_cancel h)
  have h1 := abs_le.1 (p2J_diff_le A hA m hc u hu v hv j)
  have h2 : unitVec i j = 0 ∨ unitVec i j = 1 := by
    by_cases hj : j = i
    · subst hj
      exact Or.inr (by simp [unitVec])
    · exact Or.inl (by simp [unitVec, hj])
  rw [Pi.add_apply, abs_lt]
  rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> omega

/-- **"Reduction modulo `L` introduces neither coincidences nor new adjacencies."** In a
connected set `A` of at most `m < L` sites of `ℤ³` the coordinate differences are at most `m - 1`;
hence every placement on the torus is injective on `A` and preserves and reflects adjacency. -/
theorem p2J_reduce (L m : ℕ) (hL : m < L) (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A)
    (hc : A.card ≤ m) (x : InfraSite L) :
    (∀ u ∈ A, ∀ v ∈ A, ∀ i, |u i - v i| ≤ (m : ℤ) - 1) ∧
      Set.InjOn (fun v : Site ↦ infraEmbed L v + x) A ∧
      (∀ u ∈ A, ∀ v ∈ A, (p2J_torus L).Adj (infraEmbed L u + x) (infraEmbed L v + x) ↔
        (p2J_lat 3).Adj u v) ∧
      p2J_conn (p2J_torus L) (p2J_place L x A) := by
  have hdiff := p2J_diff_le A hA m hc
  have hinj := p2J_place_injOn L m hL A hA hc x
  have hadj : ∀ u ∈ A, ∀ v ∈ A,
      (p2J_torus L).Adj (infraEmbed L u + x) (infraEmbed L v + x) ↔ (p2J_lat 3).Adj u v := by
    intro u hu v hv
    rw [p2J_torus, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
      · exact ⟨i, Or.inl (p2J_place_refl L m hL A hA hc x u hu v hv i h)⟩
      · exact ⟨i, Or.inr (p2J_place_refl L m hL A hA hc x v hv u hu i h)⟩
    · intro h
      refine ⟨fun h' ↦ h.ne (hinj hu hv h'), ?_⟩
      obtain ⟨i, h | h⟩ := h
      · left
        refine ⟨i, ?_⟩
        rw [h]
        exact exAH_chart_add L x u i
      · right
        refine ⟨i, ?_⟩
        rw [h]
        exact exAH_chart_add L x v i
  exact ⟨hdiff, hinj, hadj, p2J_conn_image _ _ _ A (fun u hu v hv h ↦ (hadj u hu v hv).2 h) hA⟩

/-! ### Placements -/

/-- The placements on the torus of a finite set `A ⊆ ℤ³`. -/
def p2J_placements (L : ℕ) [NeZero L] (A : Finset Site) : Finset (Finset (InfraSite L)) :=
  Finset.univ.image fun x ↦ p2J_place L x A

/-- The placement of a translate. -/
theorem p2J_place_add (L : ℕ) (x : InfraSite L) (A : Finset Site) (t : Site) :
    p2J_place L x (A.image (· + t)) = p2J_place L (infraEmbed L t + x) A := by
  rw [p2J_place, p2J_place, Finset.image_image]
  congr 1
  funext v
  rw [Function.comp_apply, infraEmbed_add, add_assoc]

/-- Two classes with a common placement are equal, and so are the base points: both sets, rooted
at a common point, are the rooted lift of the placement. -/
theorem p2J_place_eq_classes (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) (A A' : Finset Site)
    (hA : A ∈ p2J_classes 3 m) (hA' : A' ∈ p2J_classes 3 m) (x x' : InfraSite L)
    (h : p2J_place L x A = p2J_place L x' A') : A = A' ∧ x = x' := by
  obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
  obtain ⟨hc', hcard', h0'⟩ := p2J_mem_classes.1 hA'
  obtain ⟨v, hv⟩ := p2J_conn_nonempty hc
  have hb : infraEmbed L v + x ∈ p2J_place L x' A' := h ▸ Finset.mem_image_of_mem _ hv
  obtain ⟨v', hv', hvv⟩ := Finset.mem_image.1 hb
  have hball : ∀ (C : Finset Site) (w : Site), p2J_conn (p2J_lat 3) C → C.card ≤ m → w ∈ C →
      C.image (· + -w) ⊆ exAH_ball 0 (m - 1) := by
    intro C w hC hCm hw
    refine p2J_subset_ball m _ ((p2J_conn_add C _).2 hC) ?_ ?_
    · rwa [Finset.card_image_of_injective _ (add_left_injective _)]
    · exact Finset.mem_image.2 ⟨w, hw, add_neg_cancel w⟩
  have hpl : ∀ (C : Finset Site) (w : Site) (z : InfraSite L),
      p2J_place L (infraEmbed L w + z) (C.image (· + -w)) = p2J_place L z C := by
    intro C w z
    rw [p2J_place_add, ← add_assoc, ← infraEmbed_add, neg_add_cancel, infraEmbed_zero, zero_add]
  have heq : A.image (· + -v) = A'.image (· + -v') := by
    refine exAH_image_injOn_powerset _ _ (exAH_chart_injOn L m hm hL (infraEmbed L v + x))
      (Finset.mem_coe.2 (Finset.mem_powerset.2 (hball A v hc hcard hv)))
      (Finset.mem_coe.2 (Finset.mem_powerset.2 (hball A' v' hc' hcard' hv'))) ?_
    have h1 := hpl A v x
    have h2 := hpl A' v' x'
    rw [hvv, ← h, ← h1] at h2
    exact h2.symm
  have hlo : v = v' := by
    funext i
    have h1 := congrArg (fun C ↦ p2J_lo C i) heq
    simp only [p2J_lo_add A (p2J_conn_nonempty hc), p2J_lo_add A' (p2J_conn_nonempty hc'), h0,
      h0', Pi.neg_apply, zero_add, neg_inj] at h1
    exact h1
  subst hlo
  exact ⟨Finset.image_injective (add_left_injective _) heq, (add_left_cancel hvv).symm⟩

/-- **"`Vs/s = V` placements per class."** A class of connected sets with at most `m` points has
exactly `V = L³` placements on the torus of side `L ≥ 2m`. -/
theorem p2J_card_placements (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) (A : Finset Site)
    (hA : A ∈ p2J_classes 3 m) : (p2J_placements L A).card = L ^ 3 := by
  obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
  have hinj : Function.Injective fun x ↦ p2J_place L x A := fun x x' h ↦
    (p2J_place_eq_classes L m hm hL A A hA hA x x' h).2
  rw [p2J_placements, Finset.card_image_of_injective _ hinj, Finset.card_univ, exAH_card_torus]

/-- **"For a translation class of `s` vertices there are `s` ways to put a root at a given torus
vertex. They are distinct."** Exactly `s = |A|` placements of `A` contain a given vertex `v`. -/
theorem p2J_card_placements_at (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (A : Finset Site) (hA : A ∈ p2J_classes 3 m) (v : InfraSite L) :
    ((p2J_placements L A).filter fun B ↦ v ∈ B).card = A.card := by
  obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
  symm
  refine Finset.card_bij (fun u _ ↦ p2J_place L (v - infraEmbed L u) A) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, p2J_placements]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact Finset.mem_image.2 ⟨u, hu, add_sub_cancel _ _⟩
  · intro u hu u' hu' h
    have h1 := (p2J_place_eq_classes L m hm hL A A hA hA _ _ h).2
    exact p2J_place_injOn L m (by omega) A hc hcard 0 hu hu' (by
      show infraEmbed L u + 0 = infraEmbed L u' + 0
      rw [sub_right_inj.1 h1])
  · intro B hB
    rw [Finset.mem_filter, p2J_placements, Finset.mem_image] at hB
    obtain ⟨⟨x, -, rfl⟩, hv⟩ := hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨u, hu, by rw [add_sub_cancel_left]⟩

/-- **"Each unrooted placement has `s` roots"**, and there are `Vs` rooted placements. -/
theorem p2J_card_rooted (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) (A : Finset Site)
    (hA : A ∈ p2J_classes 3 m) :
    (∀ B ∈ p2J_placements L A, B.card = A.card) ∧
      ((p2J_placements L A).sigma fun B ↦ B).card = L ^ 3 * A.card := by
  obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
  have h1 : ∀ B ∈ p2J_placements L A, B.card = A.card := by
    intro B hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    exact Finset.card_image_of_injOn (p2J_place_injOn L m (by omega) A hc hcard x)
  refine ⟨h1, ?_⟩
  rw [Finset.card_sigma, Finset.sum_congr rfl h1, Finset.sum_const,
    p2J_card_placements L m hm hL A hA, smul_eq_mul]

/-- **"Uniqueness of the rooted lift also distinguishes different classes."** -/
theorem p2J_placements_disjoint (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (A A' : Finset Site) (hA : A ∈ p2J_classes 3 m) (hA' : A' ∈ p2J_classes 3 m)
    (hne : A ≠ A') : Disjoint (p2J_placements L A) (p2J_placements L A') := by
  refine Finset.disjoint_left.2 fun B hB hB' ↦ hne ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨x', -, h⟩ := Finset.mem_image.1 hB'
  exact (p2J_place_eq_classes L m hm hL A A' hA hA' x x' h.symm).1

open Classical in
/-- The connected supports with at most `m` vertices on the torus of side `L ≥ 2m` are exactly
the placements of the classes of `ℤ³`. -/
theorem p2J_torus_supports (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    (Finset.univ : Finset (InfraSite L)).powerset.filter
        (fun B ↦ p2J_conn (p2J_torus L) B ∧ 1 ≤ B.card ∧ B.card ≤ m) =
      (p2J_classes 3 m).biUnion (p2J_placements L) := by
  ext B
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, hB, -, hcard⟩
    obtain ⟨b, hb⟩ := p2J_conn_nonempty hB
    obtain ⟨A, ⟨-, hAc, hAcard, hAB⟩, -⟩ := p2J_lift_unique L m hm hL B hB hcard b hb
    obtain ⟨⟨A₀, t⟩, ⟨hA₀, ht⟩, -⟩ := p2J_classes_unique m A hAc (hAcard.le.trans hcard)
    refine ⟨A₀, hA₀, ?_⟩
    dsimp only at ht
    rw [← hAB, ← ht, p2J_place_add]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨A, hA, hB⟩
    obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    have h1 := (p2J_reduce L m (by omega) A hc hcard x).2.2.2
    refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), h1, p2J_conn_card_pos h1, ?_⟩
    exact Finset.card_image_le.trans hcard

/-! ### (eq:stable) -/

/-- **(eq:stable), before the division by `V`.** `H_m[Q_V](y) = V Σ_{[A] connected, |A| ≤ m}
U_m(A)` for the torus of side `L ≥ 2m`, `V = L³`. -/
theorem p2J_stable_torus (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    p2B_H (exAH_Q L) m =
      (L : ℤ[X]) ^ 3 * ∑ A ∈ p2J_classes 3 m, p2J_U (p2J_wt (p2J_lat 3)) m A := by
  classical
  have hmul : ∀ S₁ S₂ : Finset (InfraSite L), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_torus L).Adj a b) →
      exAH_cW (infraUnit L) (S₁ ∪ S₂) = exAH_cW (infraUnit L) S₁ * exAH_cW (infraUnit L) S₂ := by
    intro S₁ S₂ hd hsep
    refine exAH_cW_mul (infraUnit L) S₁ S₂ hd fun a ha b hb ↦ ?_
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.1 hd ha (h ▸ hb)
    have h := hsep a ha b hb
    rw [p2J_torus, SimpleGraph.fromRel_adj] at h
    exact ⟨fun h1 ↦ h ⟨hab, Or.inl h1⟩, fun h1 ↦ h ⟨hab, Or.inr h1⟩⟩
  have hwt : p2J_wt (p2J_lat 3) = exAH_cW unitVec := funext p2J_wt_lat3
  rw [exAH_Q_eq_cgen, p2J_H_eq_sum_conn (p2J_torus L) _ (exAH_cW_empty _) hmul,
    p2J_torus_supports L m hm hL, Finset.sum_biUnion, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨hc, hcard, h0⟩ := p2J_mem_classes.1 hA
    have h1 : ∀ B ∈ p2J_placements L A,
        p2J_U (exAH_cW (infraUnit L)) m B = p2J_U (p2J_wt (p2J_lat 3)) m A := by
      intro B hB
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
      have hinj := p2J_place_injOn L m (by omega) A hc hcard x
      rw [hwt]
      refine p2J_U_image _ _ _ A hinj (fun S hS ↦ ?_) m
      exact exAH_cW_image unitVec (infraUnit L) _ (exAH_chart_add L x) S
        (hinj.mono (Finset.coe_subset.2 hS)) fun u hu v hv i h ↦
          p2J_place_refl L m (by omega) A hc hcard x u (hS hu) v (hS hv) i h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, p2J_card_placements L m hm hL A hA,
      nsmul_eq_mul]
    push_cast
    rfl
  · intro A hA A' hA' hne
    exact p2J_placements_disjoint L m hm hL A A' hA hA' hne

/-- **(eq:stable).** `-G_m(y) = Σ_{[A] connected, |A| ≤ m} U_m(A)` in `ℤ[y]`, for `m ≥ 1`;
`G_m` is the library's `exAE_q m`. -/
theorem p2J_stable (m : ℕ) (hm : 1 ≤ m) :
    -exAE_q m = ∑ A ∈ p2J_classes 3 m, p2J_U (p2J_wt (p2J_lat 3)) m A := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 := p2J_stable_torus (2 * m) m hm le_rfl
  rw [p2B_H_torus (2 * m) m hm le_rfl, ← mul_neg] at h1
  refine mul_left_cancel₀ (pow_ne_zero 3 ?_) h1
  rw [Nat.cast_ne_zero]
  omega

end Ising3D
