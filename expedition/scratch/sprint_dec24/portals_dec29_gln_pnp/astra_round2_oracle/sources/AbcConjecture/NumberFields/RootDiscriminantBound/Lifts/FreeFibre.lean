import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FreeFibreLemmas
import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FreeFibreInequalities

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open AbcNumberFields.DegreeFree.Layer.LiftSharp NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app Sep)

namespace LiftSpread
theorem planeCount_le {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ} (inj : Function.Injective top) (o : σ → ℕ) :
    planeCount top o ≤ ∑ α, o α := by
  classical
  rw [planeCount, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem most_red (most : PairCountingLaws) (house : HouseFacts) {A : Host} {n : ℕ} {L : LiftScale A n} (hN : L.Units) {K k : ℕ}
    (un : Numbers L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F} (C : A.Curve (K + 2) L.ρ (K + 2) N u) {s : A.O}
    {q m : ℕ} (hq : 0 < q) (hqx : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top) (hs : lh s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp (2 * L.J)) :
    L.S.Most L.μ₁ fun P => ∃ t : Witt P.1, IsUnit ((q ^ m : ℕ) : Witt P.1) ∧ (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : Witt P.1))) ∧ dist (A.reduceFiltration₂ P (fibAt C s (q ^ m)))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (u v)) (residuePoint t)) ≤ 1 := by
  have M := most L.S
  have J1 := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.sharp.1.red C
  have int := (house (0 : A.O) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P => IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.O) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.O) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (hqx.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.of_below below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.η_pos) (M.and units prime))
    (by rw [Finset.card_fin]; exact un.lost.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : Witt P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : Witt P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : Witt P.1), ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.track.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end LiftSpread
open LiftSpread

set_option maxHeartbeats 600000 in
theorem liftSpreadOf : LiftSpreadOf := by
  intro most house point move boxes metric gram half finish order plane full aux untwist A n L hN 𝒜 σ _ _ _ _ B _ z w o top
    bot s Y D c room planes moves hs hY off lift Z conf
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z conf
  obtain ⟨K, k, un⟩ : ∃ K k, Numbers L K k := ⟨_, _, numbers hN⟩
  have M := most L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o room.order
  obtain ⟨h0, loss0, hT, below, errs, -, Dm, T4⟩ := un.height
  obtain ⟨-, μJ, lostμ, space⟩ := un.lost
  obtain ⟨rg, ex₁, ex₂, x1, xJ⟩ := un.range
  have sep : Sep top bot := ⟨fun β β' h => Sum.inl_injective (planes.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (planes.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have cU : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast room.cnt
  have oU : ∑ α, o α ≤ L.U := le_of_add_le_left room.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left room.card
  have π0 := hN.prob.1
  have ε1 := un.track.1
  have μ0 : 0 ≤ L.μ₁ := by linarith
  have cε : c * L.ε + 10 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cU (by linarith))
  have cμ : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cU μ0)
  have fam : ∀ p, L.π ≤ p → L.S.Fam Z p := fun p hp P hP => ((boxes Z _ L.x conf).1 L.S room.big P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.prob).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, FrameAt P w → ∀ t, FrameAt P (shearO top bot (fun _ => t) w) := fun P hP f t =>
    let ⟨E, hE⟩ := fam _ le_rfl P hP
    ((point L.S P w E hP f hE.1).shear top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, lab, hD.trans (by push_cast; linarith)⟩, M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).shear top bot _ sep).2 _ fun β => .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have k0 := L.S.κ_nonneg
  have oU' : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 oU
  have μr : planeCount top o * L.S.κ ≤ gd L.S (orders o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (planeCount_le sep.1 o)) k0
  have rU : gd L.S (orders o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right oU' k0
  obtain ⟨small, rlam, rate, crude⟩ := un.norm (gd L.S (orders o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left k0 (by exact_mod_cast pos)) rU
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have r0 : 0 < gd L.S (orders o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ek := un.weight.1
  have ek' : ∑ v : Fin (K + 2), share v = (k : ℝ≥0) := NNReal.eq (by rw [NNReal.coe_sum, sum_share, NNReal.coe_natCast, ek])
  have obj : A.Obj L.ρ L.top y := ⟨fin, lab, hD.trans (below D c room.ht (by linarith))⟩
  have T0 := h0.trans hT
  have kT : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) := le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.Obj (R * L.ρ) X x → R ≤ K + 2 → X ≤ k * ((L.U : ℝ) ^ 32 * L.top) → L.S.Low x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans rg), h.2.2.trans (hX.trans Dm)⟩
  have same : Off (mvF 1 (app id Z)) Z L.π :=
    le_trans (show pr (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [JetTheory.pr]) π0.le
  have pulls : Pulls id (shearO top bot (fun _ => s) w) (shearO top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, carries⟩ := moves Z conf
  have label : ∀ P ∈ L.S.W, L.S.RepAt P Z w (orders o) y (c * L.ε) (100 * L.π) → ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.RepAt P Z (shearO top bot (fun _ => N) w) (orders o) (g N • y) (c * L.ε) (95 * L.π) := fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := carries N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ conf.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ lh s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have U13 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast ex₂
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y (fun v => g (-((v : ℕ) + 1))) c _ room.order oU planes obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (U13.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨obj₀, rep₀⟩ := hC₀ s (by linarith) fun v hv => off _ (by exact_mod_cast node hv)
  obtain ⟨y', obj', rep'⟩ := finish L hN Z Z id _ _ (orders o) (C₀.fib s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0) ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) obj₀.1
    (obj₀.2.2.trans_eq (by push_cast; ring)) (M.mono rep₀ le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩) (fam _ le_rfl) conf.1 same
    pulls card (weights.trans oU')
  have low₁ : L.S.Low y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have low₂ : L.S.Low y' := low (R := 1) (by rwa [one_mul]) (by omega) kT
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (fam _ (by linarith)) low₁ low₁ rep rep (by linarith)).2.2.1
  have ny' := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (fam _ (by linarith)) low₂ low₂ rep' rep' (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, qbig, qx, cop, twist⟩ := aux L hN Z z w o top bot y y' g (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c conf
    ⟨room.card, room.big, room.order, room.sum, le_trans (by simp) room.ht, le_of_add_le_right room.cnt⟩
    (le_of_add_le_left room.cnt) planes obj rep carries hY (by simpa using un.weight.2.2.1) (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans U13) ex₂ (by positivity) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [ny'.2]) sne (by linarith)
  have q1 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := exists_pow_between (a := NumberField.house (s : A.F)) q1 ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have fits : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul ex₁ (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (lh s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_) (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have fit : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans fits
  have mq : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans fits).trans (Real.exp_le_exp.2 hY)
  have mq0 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨sees, near⟩ := twist m m0
  obtain ⟨N, hNv⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) := ⟨_, rfl⟩
  have N0 : ∀ v, N v ≠ 0 := fun v => by rw [hNv]; simp only; omega
  have NQ : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, hNv]
    exact fit v
  choose p piece close using exists_pieces fin lab un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → GG, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.laws.curve.exist (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [hNv] at h; simp only at h; omega)) (fun v => by rw [hNv]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(piece v).1.mv _, TameOperations.intLab_mv (piece v).2.1 _⟩
  have sumD : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ => (A.D_mv (G v) (piece v).1).trans_le (piece v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, sum_share, ek]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) := fun v => ne_mul (pow_pos q.2.pos m) (N0 v) (by exact_mod_cast lo)
  have kD := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (most_red most house hN un C q.2.pos qx (sumD.trans kD) (by linarith) ne fun v =>
    (NQ v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨CohomologyFiniteIndex, labh⟩ := hN.sharp.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (share v • G v • y) ≤ 2 := fun v => by
    rw [show (share v • G v • y : A.M.F) = G v • share v • y from (A.toLeveledPartitionPartyModel.mv_smul _ _ _).symm, _root_.dist_smul]
    exact close v
  have labels : ∀ P ∈ L.S.W, L.S.RepAt P Z w (orders o) y (c * L.ε) (100 * L.π) → ∀ E, HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.reduceFiltration₂ P (G v • y))
        (L.S.pt (shearO top bot (fun _ => (N v : A.O) * ((q : ℕ) ^ m : ℕ)) w) (orders o) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFiltration₂ P (G v • p v)) (share v • A.reduceFiltration₂ P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨hNv ▸ nodes_injective ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (NQ v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← Host.reduceFiltration_smul]
      exact ((Host.lipschitzWith_reduceFiltration P).dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have reph : L.S.IsRep Z (shearO top bot (fun _ => s) w) ((k : ℝ≥0) • orders o) (fibAt C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := labels P hP h E hE
      have := dist_le_of_fibre l₁ l₂ hx inj (((plane L.S P w E top bot o hP h.1 hE.1 planes room.order).fibre K _ N share s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by unfold share; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (μr.trans rU) zero_le_two)))
      rw [ek', ← ek] at this
      rw [Window.pt, (L.S.cont P hP).jets.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.track.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.exist (M.and (M.and good rep')
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := fam (90 * L.π) (by linarith) P hP
  have hE' : HatAt ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := labels P hP h E hE
  have laws := plane L.S P w E top bot o hP h.1 hE.1 planes room.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (orders o) (orders o)).2
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have moved : ∀ (a : GG) (x : A.M.F), nrm (a • x) = nrm x := fun a x =>
    (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by rw [← coneInner_self, ← coneInner_self]; exact A.toLeveledPartitionPartyModel.inner_move_move₃ a x x)
  have lower := le_nrm_mul_of_curve (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx half r0 small
    (fun v => (Host.norm_reduceFiltration P _).trans (moved _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (laws.curve _ _ N _ s t unit ht inj nodes)
  rw [← reduction_center_comm, Host.norm_reduceFiltration] at lower
  have upper : nrm (fibAt C s ((q : ℕ) ^ m)).ctr ≤ k * (gd L.S (orders o) 0 + L.U * L.ε) := by
    have d := dist_le_of_fibre l₁ l₂ hx inj ((laws.fibre K _ N share s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold share; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (μr.trans rU) zero_le_two)))
    have tri : nrm (A.reduceFiltration₂ P (fibAt C s ((q : ℕ) ^ m))) ≤ _ + HCone.nrm ((∑ v : Fin (K + 2), share v) •
      L.S.pt (shearO top bot (fun _ => s) w) (orders o) P E) := dist_triangle _ _ 0
    rw [Host.norm_reduceFiltration, nrm_smul, (hr s).1] at tri
    rw [ek', ← ek] at d
    rw [ek', NNReal.coe_natCast] at tri
    linarith [Fil.norm_centered_le hm (fibAt C s ((q : ℕ) ^ m)), un.track.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith) (Nat.cast_nonneg (α := ℝ) k)]
  have sumN : ∑ v, nrm (G v • p v).ctr ≤ (2 + K / 2) * nrm y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * nrm y + 2) fun v _ => ?_).trans_eq ?_
    · have tri : nrm (p v) ≤ _ + HCone.nrm (share v • y) := dist_triangle (p v) (share v • y) 0
      rw [nrm_smul] at tri
      linarith [Fil.norm_centered_le hm (G v • p v), moved (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
      simp
      ring
  have prod := inner_centered_le_inner_add P (e := L.U * L.ε) ((h.2 E hE').trans (by linarith)) ((h'.2 E hE').trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (orders o) (orders o)).2.2.1
  have gram₀ := laws.gram s us
  simp only [show shearO top bot (fun _ => (0 : A.O)) w = w by funext α l; simp [shearO]] at gram₀
  rw [gram₀, (hr s).1] at prod
  obtain ⟨sm₁, sm₂⟩ := un.small
  have μ₀ : 0 ≤ planeCount top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) k0
  generalize planeCount top o * L.S.κ = μ at *
  generalize gd L.S (orders o) 0 = r at μr small rlam rate crude r0 ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have re₀ := mul_le_mul_of_nonneg_right (show nrm y.ctr ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg r0.le e1
  have gain := mul_sub_le (S := ∑ v, nrm (G v • p v).ctr) (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (nrm_nonneg _) (Nat.cast_nonneg k) e1 (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right sumN r0.le, mul_le_mul_of_nonneg_left sm₂ r0.le]) (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.sharp.1.gain C q m R s x f l (by have := un.weight.2.2.1; omega) N0
    cop.pow_right lo).trans (show _ ≤ _ + (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left gain mq0) errs))
  have k1 : (1 : ℝ) ≤ k := by linarith
  have kh := mul_le_mul_of_nonneg_right k1 h0
  have lowh : L.S.Low (fibAt C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (lab.smul 0)
    simp only [Host.TwistedHeight, Nat.cast_zero, HCone.zero_smul, Place.nu_zero, Place.b_o, mul_zero, sub_zero] at flat
    refine low ⟨CohomologyFiniteIndex, labh, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mq (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans crude) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left T4 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have lowk : L.S.Low ((k : ℝ≥0) • y') := low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.D_addConst _ 0, A.D_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have apart := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (fam _ (by linarith)) lowh lowk reph (M.mono rep' le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at apart
  have total := untwist q y y' _ _ G share m _ _ (5 * (L.U * L.ε)) 2 _ (law ((m : ℝ≥0) • y) _ (fin.smul _) (lab.smul m)) rfl
    close' (fun v => by rw [hG, hNv, Nat.cast_pow]; exact near v (fit v)) (by
      rw [ek', NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) sees
  rw [ek', NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (ip y.ctr y'.ctr + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - nrm y.ctr ^ 2 + 2 * (5 * (L.U * L.ε)) * nrm y.ctr) +
      (K + 2 : ℕ) * 2 * nrm y.ctr ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ nrm y.ctr by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * nrm y.ctr ≤ k * (nrm y.ctr * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith) (nrm_nonneg _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (nrm_nonneg _) e1) k1)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (fibAt C s ((q : ℕ) ^ m)) ≤ (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.loss + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket mq0
    have b := mul_le_mul_of_nonneg_right mq (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.loss = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [LiftScale.loss]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) loss0]
  obtain ⟨x, objx, repx⟩ := finish L hN Z Z id _ _ (orders o) _ 1 k _ _ _ (by exact_mod_cast one_pos.trans_le k1) CohomologyFiniteIndex height
    reph (fam _ le_rfl) conf.1 same pulls card (weights.trans oU')
  refine ⟨x, objx, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at repx

end AbcNumberFields.DegreeFree.Layer.Bounded
