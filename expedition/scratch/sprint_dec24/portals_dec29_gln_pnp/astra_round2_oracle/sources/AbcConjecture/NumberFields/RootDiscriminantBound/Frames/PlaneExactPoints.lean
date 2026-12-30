import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.Frames.PlaneFrame

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone PlaneFrame

section Pair
variable {A : Host} {n : ℕ} {S : Window A n} {P : A.FieldPair} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.O} {E : Hat A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem Planes.top_injective (planes : Planes top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (planes.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem Planes.bot_injective (planes : Planes top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (planes.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem Planes.top_ne_bot (planes : Planes top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (planes.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem Planes.swap_involutive (planes : Planes top bot o) :
    Function.Involutive (planeSwap top bot) :=
  planeSwap_involutive planes.top_injective planes.bot_injective planes.top_ne_bot

omit [DecidableEq σ] in
private theorem sum_min_swap_add (planes : Planes top bot o) :
    ∑ α, min (o α) (o (planeSwap top bot α)) + planeCount top o = ∑ α, o α := by
  classical
  have ht := planes.top_injective
  have key : ∀ α, min (o α) (o (planeSwap top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [planeSwap_top ht, planes.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [planeSwap_bot planes.bot_injective planes.top_ne_bot, planes.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [planes.top_ne_bot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [planeSwap_of_forall_ne h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = planeCount top o := by
    rw [Finset.sum_comm, planeCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem lev_bot_le (planes : Planes top bot o)
    (hlev : ∀ α l, lev (fun j : Fin n => orders o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    lev (fun j : Fin n => orders o (bot β, j)) l ≤
      lev (fun j : Fin n => orders o (top β, j)) l := by
  rw [hlev, hlev, planes.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem gam_add_right (S : Window A n) (f g h : σ × Fin n → ℝ) :
    Gam S f (fun q => g q + h q) = Gam S f g + Gam S f h := by
  simp only [Gam, mul_add, Finset.sum_add_distrib]

private theorem gam_add_left (S : Window A n) (f g h : σ × Fin n → ℝ) :
    Gam S (fun q => f q + g q) h = Gam S f h + Gam S g h := by
  simp only [Gam, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem gam_self (order : OrderFacts) (S : Window A n) (ho : ∀ α, o α ≤ n) :
    Gam S (fun q => (orders o q : ℝ)) (fun q => (orders o q : ℝ)) = gd S (orders o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem gam_swap (order : OrderFacts) (S : Window A n) (planes : Planes top bot o)
    (ho : ∀ α, o α ≤ n) :
    Gam S (fun q => (orders o q : ℝ)) (fun q => (orders (o ∘ planeSwap top bot) q : ℝ)) =
      gd S (orders o) 0 ^ 2 - planeCount top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ planeSwap top bot) (fun α => ho _), (order S o ho).1,
    ← sum_min_swap_add planes]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem gam_swap_left (order : OrderFacts) (S : Window A n) (planes : Planes top bot o)
    (ho : ∀ α, o α ≤ n) :
    Gam S (fun q => (orders (o ∘ planeSwap top bot) q : ℝ)) (fun q => (orders o q : ℝ)) =
      gd S (orders o) 0 ^ 2 - planeCount top o * S.κ := by
  rw [(order S (o ∘ planeSwap top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← sum_min_swap_add planes]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem gam_swap_self (order : OrderFacts) (S : Window A n) (planes : Planes top bot o)
    (ho : ∀ α, o α ≤ n) :
    Gam S (fun q => (orders (o ∘ planeSwap top bot) q : ℝ))
      (fun q => (orders (o ∘ planeSwap top bot) q : ℝ)) = gd S (orders o) 0 ^ 2 := by
  rw [(order S (o ∘ planeSwap top bot) (fun α => ho _)).2.2.2.1 (o ∘ planeSwap top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (planes.swap_involutive.toPerm _) o

variable (point : ExactPointLaws) (order : OrderFacts) (hP : P ∈ S.W) (unif : Unif fun ω α => E α ω)
  (planes : Planes top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP unif planes in
private theorem frameAt_shearO [Finite σ] (frame : FrameAt P w) (t : A.O) :
    FrameAt P (shearO top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame unif).shear top bot (fun _ => t)
    ⟨planes.top_injective, planes.top_ne_bot⟩).1

include point order hP unif planes ho in
private theorem pt_shearO_eq_pairFrame (frame : FrameAt P w) (x y : A.O)
    (hd : IsUnit (P.2 (y - x))) :
    FrameAt P (pairFrame top bot x y w) ∧ S.pt (shearO top bot (fun _ => x) w) (orders o) P E =
      S.pt (pairFrame top bot x y w) (orders o) P E := by
  have f1 := frameAt_shearO point hP unif planes frame x
  have hu := isUnit_botFactor P planes.bot_injective hd
  have f2 := frameAt_scaleRows P f1 hu
  obtain ⟨f3, e3⟩ := (point S P _ E hP f2 unif).shear bot top (fun _ => 1)
    ⟨planes.bot_injective, fun β β' e => planes.top_ne_bot β' β e.symm⟩
  refine ⟨f3, ?_⟩
  rw [pairFrame, e3 _ fun β => .inr (lev_bot_le planes (order S o ho).2.2.1 β),
    pt_scaleRows S hP unif f1 hu]

include point hP unif planes in
private theorem pt_pairFrame_swap (x y : A.O) (f : FrameAt P (pairFrame top bot x y w)) :
    S.pt (pairFrame top bot y x w) (orders o) P E =
      S.pt (pairFrame top bot x y w) (orders (o ∘ planeSwap top bot)) P E := by
  have inv := planes.swap_involutive
  obtain ⟨-, e⟩ := (point S P _ E hP f unif).sub (planeSwap top bot)
    (orders (o ∘ planeSwap top bot))
    (orders o) inv.injective (fun β j => by simp [orders, inv β])
    (fun q hq => absurd ⟨planeSwap top bot q.1, inv q.1⟩ hq)
  rw [e, pairFrame_swap planes.top_injective planes.bot_injective planes.top_ne_bot]

include point order hP unif planes ho in
private theorem inner_shear_eq_gramDist_sq_sub (frame : FrameAt P w) (x y : A.O) (hd : IsUnit (P.2 (y - x))) :
    ip (S.pt (shearO top bot (fun _ => x) w) (orders o) P E)
      (S.pt (shearO top bot (fun _ => y) w) (orders o) P E) =
      gd S (orders o) 0 ^ 2 - planeCount top o * S.κ := by
  obtain ⟨f, ex⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame x y hd
  obtain ⟨-, ey⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, ey, pt_pairFrame_swap point hP unif planes x y f,
    ((point S P _ E hP f unif).metric _ _).2.2.2, gam_swap order S planes ho]

include point hP unif planes in
private theorem pt_pairFrame_eq (x y s : A.O) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : FrameAt P (pairFrame top bot x y w)) (f' : FrameAt P (pairFrame top bot x s w)) :
    S.pt (pairFrame top bot x y w) (orders o + orders (o ∘ planeSwap top bot)) P E =
      S.pt (pairFrame top bot x s w) (orders o + orders (o ∘ planeSwap top bot)) P E := by
  have ht := planes.top_injective
  have hb := planes.bot_injective
  have disj := planes.top_ne_bot
  have hu := isUnit_botFactor P hb he
  have f2 := frameAt_scaleRows P f hu
  have sym : ∀ β,
      (fun j : Fin n => (orders o + orders (o ∘ planeSwap top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (orders o + orders (o ∘ planeSwap top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, orders, Function.comp_apply, planeSwap_top ht, planeSwap_bot hb disj]
    exact add_comm _ _
  obtain ⟨-, e3⟩ := (point S P _ E hP f2 unif).shear bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disj β' β e.symm⟩
  have key : shearO bot top (fun _ => (y - x) - (s - x))
      (scaleRows (botFactor bot (s - x)) (pairFrame top bot x y w)) =
      scaleRows (botFactor bot (y - x)) (pairFrame top bot x s w) := by
    refine rows_ext (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [shearO_apply_of_forall_ne _ _ _ (fun β' => (disj β β').symm)]
      simp only [scaleRows, botFactor_of_forall_ne _ (fun β' => (disj β β').symm),
        pairFrame_top ht disj]
    · rw [shearO_apply_top hb]
      simp only [scaleRows, botFactor_bot hb, botFactor_of_forall_ne _ (fun β' => (disj β β').symm),
        pairFrame_top ht disj, pairFrame_bot ht hb disj]
      ring
    · rw [shearO_apply_of_forall_ne _ _ _ h']
      simp only [scaleRows, botFactor_of_forall_ne _ h', pairFrame_of_forall_ne _ _ _ h h']
  rw [← pt_scaleRows S hP unif f hu, ← e3 _ fun β => .inr fun l => (congrArg (lev · l) (sym β)).le,
    key, pt_scaleRows S hP unif f' (isUnit_botFactor P hb hd)]

include point order hP unif planes ho in
private theorem curve_bound (frame : FrameAt P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.res P).M.F) (s : A.O) (t : Witt P.1) (hQ : IsUnit (Q : Witt P.1))
    (hts : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : Witt P.1))) :
    ∑ v, gd S (orders o) 0 * (gd S (orders o) 0 -
        dist (u v) (S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E)) -
      planeCount top o * S.κ ≤
      ip (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint t))
        (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.O)) := by rwa [map_natCast]
  have hq := isUnit_botFactor P planes.bot_injective hQ'
  have fM := frameAt_scaleRows P frame hq
  have node : ∀ (c : A.O) (t' : Witt P.1), P.2 (Q : A.O) * t' = P.2 c →
      S.ξ P.1 E (shearRows top bot t'
        (Matrix.of fun α l => P.2 (scaleRows (botFactor bot (Q : A.O)) w α l)))
        (orders o) = S.pt (shearO top bot (fun _ => c) w) (orders o) P E := fun c t' h => by
    rw [shearRows_botFactor P planes.bot_injective planes.top_ne_bot w _ c t' h]
    exact pt_scaleRows S hP unif (frameAt_shearO point hP unif planes frame c) hq _
  have hnode : ∀ v, S.ξ P.1 E (shearRows top bot (N v : Witt P.1)
      (Matrix.of fun α l => P.2 (scaleRows (botFactor bot (Q : A.O)) w α l))) (orders o) =
      S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact hts)
  have h0 : HCone.nrm
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (scaleRows (botFactor bot (Q : A.O)) w α l))
      (orders o)) = gd S (orders o) 0 := by
    rw [← ((point S P w E hP frame unif).metric (orders o) (orders o)).2.1]
    exact congrArg HCone.nrm (pt_scaleRows S hP unif frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot planes
  have law := (S.cont P hP).curve E _ (orders o) top bot k N u t unif fM planes.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [hnode, h0] using law


include point order hP unif planes ho in
private theorem fibre_bound (frame : FrameAt P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.O) (t : Witt P.1) (hQ : IsUnit (Q : Witt P.1))
    (hts : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : Witt P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cle : ∀ v, c v ≤ 1) :
    dist (hS P.1 (fun v => ptK (N v : ZMod P.1))
        (fun v => c v • S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E)
        (residuePoint t))
      ((∑ v, c v) • S.pt (shearO top bot (fun _ => s) w) (orders o) P E) ≤
      √(2 * (planeCount top o * S.κ)) := by
  have hr : ∀ x : A.O, HCone.nrm (S.pt (shearO top bot (fun _ => x) w) (orders o) P E) =
      gd S (orders o) 0 := fun x =>
    ((point S P _ E hP (frameAt_shearO point hP unif planes frame x) unif).metric (orders o)
      (orders o)).2.1
  have hc := curve_bound point order hP unif planes ho frame (k + 2) Q N
    (fun v => c v • S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E) s t hQ hts
    hN hu
  simp only [dist_smul_self (cle _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hsumR : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hcurve : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      HCone.nrm (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) ^ 2 -
      planeCount top o * S.κ ≤
      ip (hS P.1 (fun v => ptK (N v : ZMod P.1))
        (fun v => c v • S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E)
        (residuePoint t)) (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) := by
    have e : ∑ v, gd S (orders o) 0 * (gd S (orders o) 0 - (1 - (c v : ℝ)) * gd S (orders o) 0) =
        (∑ v, (c v : ℝ)) * gd S (orders o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hsumR] at hc
    rw [hr]
    exact hc
  have hne : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmap : ∀ v, P.2 ((N v : A.O) * Q) = (Q : Witt P.1) * (N v : Witt P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.O) * Q - (N 0 : A.O) * Q)) := by
    rw [map_sub, hmap, hmap, ← mul_sub]
    exact hQ.mul (isUnit_intCast_sub hne)
  have hyx : IsUnit (P.2 ((N 0 : A.O) * Q - (N 1 : A.O) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.O) * Q)) := by
    rw [map_sub, hmap, ← hts, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.O) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hstrong := dist_hS_pair_le (A.res P) k N
    (fun v => c v • S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E) t hN
  simp only [c0, c1, one_smul, nrm_smul, hr] at hstrong
  rw [← Finset.sum_mul] at hstrong
  obtain ⟨fxy, exy⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame _ _ hxy
  obtain ⟨-, eyx⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame _ _ hyx
  obtain ⟨fxs, -⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame _ _ hxs
  obtain ⟨-, esx⟩ := pt_shearO_eq_pairFrame point order hP unif planes ho frame _ _ hsx
  have hV : S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
      S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E =
      S.pt (pairFrame top bot ((N 0 : A.O) * Q) s w)
        (orders o + orders (o ∘ planeSwap top bot)) P E := by
    rw [← pt_pairFrame_eq point hP unif planes _ _ s hxy hxs fxy fxs, exy, eyx,
      pt_pairFrame_swap point hP unif planes _ _ fxy]
    exact ((S.cont P hP).jets.add E _ _ _ unif fxy).symm
  have hzs : S.pt (shearO top bot (fun _ => s) w) (orders o) P E =
      S.pt (pairFrame top bot ((N 0 : A.O) * Q) s w) (orders (o ∘ planeSwap top bot)) P E := by
    rw [esx, pt_pairFrame_swap point hP unif planes _ _ fxs]
  have met := (point S P _ E hP fxs unif).metric
  have coe : (fun q => ((orders o + orders (o ∘ planeSwap top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (orders o q : ℝ) + (orders (o ∘ planeSwap top bot) q : ℝ) := by
    funext q
    simp
  have hzV : ip (S.pt (shearO top bot (fun _ => s) w) (orders o) P E)
      (S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
        S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E) =
      2 * HCone.nrm (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) ^ 2 -
        planeCount top o * S.κ := by
    rw [hr, hV, hzs, (met _ _).2.2.2, coe, gam_add_right, gam_swap_left order S planes ho,
      gam_swap_self order S planes ho]
    ring
  have hVV : ip (S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
        S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E)
      (S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
        S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E) +
      4 * HCone.nrm (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) ^ 2 -
      4 * ip (S.pt (shearO top bot (fun _ => s) w) (orders o) P E)
        (S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
          S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E) =
      2 * (planeCount top o * S.κ) := by
    rw [hzV, hr, hV, (met _ _).2.2.2, coe, gam_add_right, gam_add_left, gam_add_left,
      gam_swap_left order S planes ho, gam_swap_self order S planes ho, gam_swap order S planes ho,
      gam_self order S ho]
    ring
  have hdist : dist (hS P.1 (fun v => ptK (N v : ZMod P.1))
        (fun v => c v • S.pt (shearO top bot (fun _ => (N v : A.O) * Q) w) (orders o) P E)
        (residuePoint t))
      (S.pt (shearO top bot (fun _ => (N 0 : A.O) * Q) w) (orders o) P E ⊞₂
        S.pt (shearO top bot (fun _ => (N 1 : A.O) * Q) w) (orders o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        HCone.nrm (S.pt (shearO top bot (fun _ => s) w) (orders o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hstrong
  rw [hsum]
  exact dist_fibre_le_of_cone hcurve hdist hzV hVV

end Pair

theorem planeExactPointsOf_holds : PlaneExactPointsOf := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame unif planes ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ hts hN hu => ?_,
    fun k Q N c s t hQ hts hN hu c0 c1 cle => ?_⟩
  · exact inner_shear_eq_gramDist_sq_sub point order hP unif planes ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact curve_bound point order hP unif planes ho frame k Q N u s t hQ hts hN hu
  · exact fibre_bound point order hP unif planes ho frame k Q N c s t hQ hts hN hu c0 c1 cle

end AbcNumberFields.DegreeFree.Layer.Bounded
