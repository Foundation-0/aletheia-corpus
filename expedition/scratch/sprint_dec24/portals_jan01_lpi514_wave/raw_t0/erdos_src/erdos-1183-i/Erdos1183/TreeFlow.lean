import Erdos1183.TreeTelescope

/-!
Finite accounting for random product trees. We work with edge weights and
expected occupancies, so distinct expansions of the same node may have
different children and no probabilistic independence is needed.
-/

namespace Erdos1183.Tree
open Finset
open scoped BigOperators Classical

/-- The edges encode expected numbers of immediate children per visit.
The root contributes one extra incoming visit. -/
structure Flow (V : Type*) [Fintype V] where
  root : V
  edge : V → V → ℝ
  visit : V → ℝ
  edge_nonneg : ∀ v w, 0 ≤ edge v w
  visit_nonneg : ∀ v, 0 ≤ visit v
  balance : ∀ w, visit w = (if w = root then 1 else 0) + ∑ v, visit v * edge v w

namespace Flow

variable {V : Type*} [Fintype V] (D : Flow V)

noncomputable def out (f : V → ℝ) (v : V) : ℝ := ∑ w, D.edge v w * f w

noncomputable def total (f : V → ℝ) : ℝ := ∑ v, D.visit v * f v

theorem total_balance (f : V → ℝ) : D.total f = f D.root + D.total (D.out f) := by
  calc
    _ = ∑ w, (((if w = D.root then 1 else 0) : ℝ) +
        ∑ v, D.visit v * D.edge v w) * f w := by
      exact sum_congr rfl fun w _ => congrArg (· * f w) (D.balance w)
    _ = _ := by
      simp only [add_mul, sum_add_distrib, sum_mul]
      rw [sum_comm (f := fun w v => D.visit v * D.edge v w * f w)]
      simp [total, out, mul_sum, mul_assoc]

theorem total_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) : D.total f ≤ D.total g :=
  sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (D.visit_nonneg v)

theorem total_add (f g : V → ℝ) :
    D.total (fun v => f v + g v) = D.total f + D.total g := by
  simp [total, mul_add, sum_add_distrib]

theorem total_const_mul (k : ℝ) (f : V → ℝ) :
    D.total (fun v => k * f v) = k * D.total f := by
  simp [total, mul_sum, mul_left_comm k]

theorem telescope {f g h : V → ℝ} (hs : ∀ v, f v + D.out g v ≤ g v + h v) :
    D.total f ≤ g D.root + D.total h := by
  have hu := D.total_mono hs
  rw [total_add, total_add, total_balance D g] at hu
  linarith

theorem score_telescope {s g : V → ℝ} (hs : ∀ v, s v ≤ g v + D.out s v) :
    s D.root ≤ D.total g := by
  have hu := D.total_mono hs
  rw [total_add, total_balance D s] at hu
  linarith

/-- Relative losses are bounded by one half and at least quadruple as
the logarithm of the length contracts. On a finite interval of scales this
may be arranged with the reciprocal square root of the logarithm. -/
structure Rates (r : V → ℝ) (stop : V → Prop) : Prop where
  low : ∀ v, 0 ≤ r v
  high : ∀ v, r v ≤ 1/2
  grows : ∀ v w, 0 < D.edge v w → 4 * r v ≤ r w
  terminal : ∀ v, stop v → ∀ w, D.edge v w = 0

noncomputable def price (r : V → ℝ) (stop : V → Prop) (f : V → ℝ) (v : V) : ℝ :=
  if stop v then f v else r v * f v

noncomputable def ongoing (stop : V → Prop) (f : V → ℝ) (v : V) : ℝ :=
  if stop v then 0 else f v

noncomputable def credit (r f : V → ℝ) (v : V) : ℝ := (2-r v) * f v


variable {D : Flow V} {r f : V → ℝ} {stop : V → Prop}

theorem Rates.out_credit (h : D.Rates r stop) (hf : ∀ v, 0 ≤ f v) (v : V) :
    D.out (credit r f) v ≤ (2 - 4*r v) * D.out f v := by
  unfold out credit
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rcases (D.edge_nonneg v w).eq_or_lt with he|he
  · rw [← he, zero_mul, zero_mul, mul_zero]
  · rw [mul_left_comm (D.edge v w)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (h.grows v w he) _)
      (mul_nonneg he.le (hf w))

theorem Rates.earn (h : D.Rates r stop) (hf : ∀ v, 0 ≤ f v)
    (hout : ∀ v, D.out f v ≤ (1+r v) * f v) (v : V) :
    price r stop f v + D.out (credit r f) v ≤ credit r f v := by
  by_cases hs : stop v
  · have hzero : D.out (credit r f) v = 0 := by simp [out,h.terminal v hs]
    rw [hzero, add_zero]
    simp only [price,hs,↓reduceIte,credit]
    exact le_mul_of_one_le_left (hf v) (by linarith [h.high v])
  · have hle := (h.out_credit hf v).trans
      (mul_le_mul_of_nonneg_left (hout v) (show 0 ≤ 2 - 4*r v by linarith [h.high v]))
    simp only [price,hs,↓reduceIte,credit]
    calc
      _ ≤ r v * f v + (2 - 4*r v) * ((1 + r v) * f v) := add_le_add_right hle _
      _ = (2 - r v) * f v - (4 * r v ^ 2) * f v := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (by positivity) (hf v))

theorem Rates.budget (h : D.Rates r stop) (hf : ∀ v, 0 ≤ f v)
    (hout : ∀ v, D.out f v ≤ (1+r v) * f v) :
    D.total (price r stop f) ≤ 2 * f D.root := by
  have hsum := D.total_mono (h.earn hf hout)
  rw [total_add, total_balance D (credit r f)] at hsum
  apply le_trans (le_of_add_le_add_right hsum)
  exact mul_le_mul_of_nonneg_right (sub_le_self 2 (h.low _)) (hf _)


variable {n Φ score W cross : V → ℝ}

/-- Any child on which expansion continues is covered in the estimate of
the entering weight W. A parent may therefore count an uncovered tile a
second time if the child is already terminal. -/
theorem Rates.uncovered (h : D.Rates r stop) (hn : ∀ v, 0 ≤ n v)
    (hout : ∀ v, D.out n v ≤ (1+r v) * n v)
    (hW : ∀ v, W v + D.out (ongoing stop n) v ≤
        ongoing stop n v + price r stop n v) :
    D.total W ≤ 3 * n D.root := by
  have he : ongoing stop n D.root ≤ n D.root := by
    unfold ongoing
    split
    · exact hn _
    · exact le_rfl
  linarith [D.telescope hW, h.budget hn hout]

/-- A linear overall estimate, with all three classes of charges visible.
The global terms are allowed to be paid by different ancestors. -/
theorem Rates.assembly (h : D.Rates r stop) (hn : ∀ v, 0 ≤ n v)
    (hΦ : ∀ v, 0 ≤ Φ v) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ v, D.out n v ≤ (1+r v) * n v)
    (hp : ∀ v, D.out Φ v ≤ (1+r v) * Φ v)
    (hW : ∀ v, W v + D.out (ongoing stop n) v ≤
        ongoing stop n v + price r stop n v)
    (hs : ∀ v, score v ≤ cross v + K *
        (W v + price r stop n v + price r stop Φ v) + D.out score v) :
    score D.root ≤ D.total cross + K * (5 * n D.root + 2 * Φ D.root) := by
  have hsum := D.score_telescope hs
  rw [total_add, total_const_mul, total_add, total_add] at hsum
  refine hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hK) _)
  linarith [h.budget hn hl,h.budget hΦ hp,h.uncovered hn hl hW]


/-- Occupancies do exist for every finite acyclic choice graph.
Depth can record any strictly increasing label along edges. -/
theorem exists_of_depth (root : V) (edge : V → V → ℝ) (depth : V → ℕ)
    (hn : ∀ v w, 0 ≤ edge v w)
    (inc : ∀ v w, 0 < edge v w → depth v < depth w) :
    ∃ D : Flow V, D.root = root ∧ D.edge = edge := by
  let update (a : V → ℝ) (w : V) :=
    (if w = root then (1 : ℝ) else 0) + ∑ v, a v * edge v w
  have inductBal : ∀ k : ℕ, ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧
      ∀ v, depth v < k → a v = update a v := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨a,ha,hk⟩ := ih
      refine ⟨update a,?_,?_⟩
      · intro v
        refine add_nonneg ?_ (sum_nonneg fun w _ => mul_nonneg (ha w) (hn w v))
        split <;> simp
      · intro w hw
        unfold update
        refine congrArg (_ + ·) (sum_congr rfl fun v _ => ?_)
        rcases (hn v w).eq_or_lt with he|he
        · rw [← he,mul_zero,mul_zero]
        · have hv := inc v w he
          exact congrArg (· * edge v w) (hk v (by omega))
  obtain ⟨a,ha,hk⟩ := inductBal ((∑ v, depth v) + 1)
  have complete : ∀ w, a w = update a w := by
    intro w
    refine hk w (Nat.lt_succ_of_le ?_)
    exact single_le_sum (f := depth) (fun _ _ => Nat.zero_le _) (mem_univ w)
  exact ⟨⟨root,edge,a,hn,ha,complete⟩,rfl,rfl⟩

theorem Rates.deliver (h : D.Rates r stop) (hn : ∀ v, 0 ≤ n v)
    (hΦ : ∀ v, 0 ≤ Φ v) {K H : ℝ} (hK : 0 ≤ K)
    (hl : ∀ v, D.out n v ≤ (1+r v) * n v)
    (hp : ∀ v, D.out Φ v ≤ (1+r v) * Φ v)
    (hW : ∀ v, W v + D.out (ongoing stop n) v ≤
        ongoing stop n v + price r stop n v)
    (hs : ∀ v, score v ≤ cross v + K *
        (W v + price r stop n v + price r stop Φ v) + D.out score v)
    (hcross : D.total cross ≤ H * n D.root) :
    score D.root ≤ (H + 5*K) * n D.root + 2*K * Φ D.root := by
  refine (h.assembly hn hΦ hK hl hp hW hs).trans ?_
  linarith


theorem out_mono {f g : V → ℝ} (hle : ∀ v, f v ≤ g v) (v : V) :
    D.out f v ≤ D.out g v :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (D.edge_nonneg v w)

/-- A path stopping line, including lines which some paths never reach.
Live contains the line and all its ancestors, with no edge from the line
back into Live. This form also permits markers for selected generations. -/
theorem Rates.line_budget (h : D.Rates r stop) (hn : ∀ v, 0 ≤ n v)
    (hout : ∀ v, D.out n v ≤ (1+r v) * n v)
    (Live Line : V → Prop)
    (incl : ∀ v, Line v → Live v)
    (up : ∀ v w, 0 < D.edge v w → Live w → Live v ∧ ¬ Line v) :
    D.total (fun v => if Line v then n v else 0) ≤ 2 * n D.root := by
  let F v := if Live v then credit r n v else 0
  let G v := if Line v then n v else 0
  have hf : ∀ v, F v ≤ credit r n v := by
    intro v
    dsimp [F]
    split
    · exact le_rfl
    · exact mul_nonneg (by linarith [h.high v]) (hn v)
  have hz : ∀ v, (¬ Live v ∨ Line v) → D.out F v = 0 := by
    intro v hbad
    apply sum_eq_zero
    intro w _
    rcases (D.edge_nonneg v w).eq_or_lt with hw|hw
    · rw [← hw,zero_mul]
    · have hne : ¬ Live w := by
        intro hlive
        obtain ⟨hv,hnl⟩ := up v w hw hlive
        exact hbad.elim (fun h0 => h0 hv) hnl
      simp [F,hne]
  have hearn : ∀ v, G v + D.out F v ≤ F v := by
    intro v
    by_cases hv : Line v
    · rw [hz v (Or.inr hv)]
      simp only [F,G,hv,incl v hv,↓reduceIte,add_zero,credit]
      exact le_mul_of_one_le_left (hn v) (by linarith [h.high v])
    by_cases hlive : Live v
    · simp only [F,G,hv,hlive,↓reduceIte,zero_add]
      have hp : 0 ≤ price r stop n v := by
        unfold price
        split
        · exact hn v
        · exact mul_nonneg (h.low v) (hn v)
      exact (out_mono hf v).trans ((le_add_of_nonneg_left hp).trans (h.earn hn hout v))
    · rw [hz v (Or.inl hlive)]
      simp [G,F,hlive,hv]
  have hsum := D.total_mono hearn
  rw [total_add, total_balance D F] at hsum
  exact (le_of_add_le_add_right hsum).trans ((hf D.root).trans
    (mul_le_mul_of_nonneg_right (sub_le_self 2 (h.low _)) (hn _)))

end Flow
end Erdos1183.Tree

