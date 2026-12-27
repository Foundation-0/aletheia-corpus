import GridResilience.Checker
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GridResilience
/-! ## 9. What an accepted certificate proves

`up φ l` is the list `l` read in the field `K`. The claims quantify over all ordered fields, so competitors,
angles and trajectories may be irrational although the certificate is not. -/

def up {K : Type} (φ : Rat → K) (l : List Rat) : Nat → K := fun i => φ (entries l i)

def Claim : Cert → Prop
  /- `f` meets the injections, and every competitor dissipates `E` plus the energy of its deviation. -/
  | .thomson G r p _ f E => Everywhere fun K _ _ _ φ => Carries G.net (up φ p) (up φ f)
      ∧ ∀ g : Nat → K, Carries G.net (up φ p) g →
        energy G.net (up φ r) g = φ E + energy G.net (up φ r) (fun e => g e - up φ f e)
        ∧ φ E ≤ energy G.net (up φ r) g
        ∧ (energy G.net (up φ r) g = φ E ↔ ∀ e, e < G.net.m → g e = up φ f e)
  /- `E'` and `E` are the least dissipations for `r'` and `r`, and `E' ≤ E`. -/
  | .rayleigh G r r' p _ _ E E' => E' ≤ E ∧ Everywhere fun K _ _ _ φ =>
      ((∃ g : Nat → K, Carries G.net (up φ p) g ∧ energy G.net (up φ r) g = φ E)
        ∧ ∀ g : Nat → K, Carries G.net (up φ p) g → φ E ≤ energy G.net (up φ r) g)
      ∧ (∃ g : Nat → K, Carries G.net (up φ p) g ∧ energy G.net (up φ r') g = φ E')
        ∧ ∀ g : Nat → K, Carries G.net (up φ p) g → φ E' ≤ energy G.net (up φ r') g
  /- Every equilibrium takes `T` without the last line and `T' > T` with it. -/
  | .wardrop G a c s t d _ _ _ _ T T' => T < T' ∧ G.base.more = G.net ∧ Everywhere fun K _ _ _ φ =>
      ((∃ g u : Nat → K, Wardrop G.base (up φ a) (up φ c) s t (φ d) g u)
        ∧ ∀ g u : Nat → K, Wardrop G.base (up φ a) (up φ c) s t (φ d) g u → u t - u s = φ T)
      ∧ (∃ g u : Nat → K, Wardrop G.net (up φ a) (up φ c) s t (φ d) g u)
        ∧ ∀ g u : Nat → K, Wardrop G.net (up φ a) (up φ c) s t (φ d) g u → u t - u s = φ T'
  /- Without the last line every solution is safe, with it every solution overloads line `e`. -/
  | .thermal G b C p _ _ e => G.base.more = G.net ∧ e < G.base.m ∧ Everywhere fun K _ _ _ φ =>
      ((∃ v : Nat → K, Solves G.base (up φ b) (up φ p) v)
        ∧ ∀ v : Nat → K, Solves G.base (up φ b) (up φ p) v → Safe G.base (up φ C) (lineFlow G.base (up φ b) v))
      ∧ (∃ v : Nat → K, Solves G.net (up φ b) (up φ p) v)
        ∧ ∀ v : Nat → K, Solves G.net (up φ b) (up φ p) v → ¬ Within (up φ C e) (lineFlow G.net (up φ b) v e)
  /- Safe intact, and safe after the loss of any single line that is not a bridge. -/
  | .secure G b C p _ _ => Everywhere fun K _ _ _ φ =>
      (∃ v : Nat → K, Solves G.net (up φ b) (up φ p) v)
      ∧ (∀ v : Nat → K, Solves G.net (up φ b) (up φ p) v → Safe G.net (up φ C) (lineFlow G.net (up φ b) v))
      ∧ ∀ l, l < G.net.m → ¬ Bridge G.net (up φ b) l → SecureAfter G.net (up φ b) (up φ C) (up φ p) l
  /- With the lines `out` dead no flow meets the injections. -/
  | .island G p out _ => Everywhere fun K _ _ _ φ =>
      ¬ ∃ f : Nat → K, (∀ e, e < G.net.m → e ∈ out → f e = 0) ∧ Carries G.net (up φ p) f
  /- Strictly safe intact, yet the loss of line `l` runs through all rounds, always loses the listed lines, and
     always ends in a blackout. -/
  | .cascade G b C p _ l rounds _ => Everywhere fun K _ _ _ φ =>
      (∀ v : Nat → K, Solves G.net (up φ b) (up φ p) v → ∀ e, e < G.net.m →
        -up φ C e < lineFlow G.net (up φ b) v e ∧ lineFlow G.net (up φ b) v e < up φ C e)
      ∧ (∃ on, Chain G.net (up φ b) (up φ C) (up φ p) rounds.length (alive [l]) on)
      ∧ ∀ on, Chain G.net (up φ b) (up φ C) (up φ p) rounds.length (alive [l]) on →
        (∀ e, e < G.net.m → (on e = true ↔ e ∉ lost [l] rounds)) ∧ Blackout G.net (up φ b) (up φ p) on
  /- No phase-locked state exists at any angles. -/
  | .unsync G k P _ => Everywhere fun K _ _ _ φ => ¬ ∃ x y : Nat → K, Locked G.net (up φ k) (up φ P) x y
  /- The phases are locked, no line is past a quarter turn, and the stiffness is at least `lam`. -/
  | .cohesive G k P x y _ _ lam => 0 < lam ∧ Locked G.net (entries k) (entries P) (entries x) (entries y)
      ∧ (∀ e, e < G.net.m → 0 < cs G.net (entries x) (entries y) e)
      ∧ Everywhere fun K _ _ _ φ => ∀ z : Nat → K, sum G.net.n z = 0 →
        φ lam * sum G.net.n (fun i => z i * z i)
          ≤ stiff G.net (fun e => φ (weights G.net (entries k) (entries x) (entries y) e)) z
  /- The phases are locked and `z` is a balanced direction of negative curvature. -/
  | .saddle G k P x y z => Locked G.net (entries k) (entries P) (entries x) (entries y)
      ∧ sum G.net.n (entries z) = 0
      ∧ stiff G.net (weights G.net (entries k) (entries x) (entries y)) (entries z) < 0
  | .lumped M D P R W => Everywhere fun K _ _ _ φ => Complete K → ∀ w w' : K → K,
      Swing (φ M) (φ D) (φ P) w w' → ∀ t, 0 ≤ t → Within (φ R) (w' t) ∧ Within (φ W) (w t)
  | .governor M k P R W => Everywhere fun K _ _ _ φ => Complete K → ∀ D : K, 0 ≤ D → ∀ w g w' g' : K → K,
      Governor (φ M) D (φ k) (φ P) w g w' g' → ∀ t, 0 ≤ t → Within (φ R) (w' t) ∧ Within (φ W) (w t)
  | .ramp M r P W => Everywhere fun K _ _ _ φ => Complete K → ∀ w w' : K → K,
      Ramp (φ M) (φ r) (φ P) w w' → ∀ t, 0 ≤ t → φ r * t ≤ φ P → -φ W ≤ w t
  | .turbine M D k T P R W => Everywhere fun K _ _ _ φ => Complete K → ∀ w g w' g' : K → K,
      Turbine (φ M) (φ D) (φ k) (φ T) (φ P) w g w' g' → ∀ t, 0 ≤ t → Within (φ R) (w' t) ∧ Within (φ W) (w t)
  | .twoArea M1 M2 D1 D2 T P R W => Everywhere fun K _ _ _ φ => Complete K → ∀ w1 w2 f w1' w2' f' : K → K,
      TwoArea (φ M1) (φ M2) (φ D1) (φ D2) (φ T) (φ P) w1 w2 f w1' w2' f' → ∀ t, 0 ≤ t →
        (Within (φ R) (w1' t) ∧ Within (φ W) (w1 t)) ∧ Within (φ R) (w2' t) ∧ Within (φ W) (w2 t)
  /- Every undamped trajectory breaks a limit at some time. -/
  | .undersized M k P R W => Everywhere fun K _ _ _ φ => Complete K → ∀ w g w' g' : K → K,
      Governor (φ M) 0 (φ k) (φ P) w g w' g' → ∃ t, 0 ≤ t ∧ ¬ (Within (φ R) (w' t) ∧ Within (φ W) (w t))
  | .run M D k h P W n => Everywhere fun K _ _ _ φ => ∀ w g : Nat → K,
      GovSteps (φ M) (φ D) (φ k) (φ h) (φ P) w g → ¬ Within (φ W) (w n)
  /- `x` meets every local rate limit and no other placement that does so is smaller in total. -/
  | .placement M P x R total => (∀ i, i < M.length → 0 ≤ entries x i ∧ entries P i ≤ (entries M i + entries x i) * R)
      ∧ sum M.length (entries x) = total
      ∧ ∀ z : Nat → Rat, (∀ i, i < M.length → 0 ≤ z i) → (∀ i, i < M.length → entries P i ≤ (entries M i + z i) * R) →
        total ≤ sum M.length z

/-! ### Lemmas about rounds -/

theorem alive_append (t out : List Nat) (e : Nat) : alive (t ++ out) e = (alive out e && !t.contains e) := by
  unfold alive; rw [Bool.eq_iff_iff]; simp; grind

theorem chain_of_rounds {N : Net} {b C p : Nat → Rat} : ∀ (rounds : List (List Rat × List Nat)) (out : List Nat),
    allRounds (fun out v _ => decide (Solves N (mask (alive out) b) p (entries v))) out rounds = true →
    allRounds (fun out v t => decide (t ≠ [] ∧ overloaded N b C (alive out) (entries v) = t)) out rounds = true →
    Chain N b C p rounds.length (alive out) (alive (lost out rounds))
  | [], out, _, _ => .done _
  | (v, t) :: rest, out, h, k => by
    simp only [allRounds, Bool.and_eq_true, decide_eq_true_eq] at h k
    have mem : ∀ e, e ∈ t ↔ e < N.m ∧ alive out e = true ∧ ¬ Within (C e) (lineFlow N (mask (alive out) b) (entries v) e) := by
      intro e; rw [← k.1.2]; simp [overloaded]
    refine .round ⟨entries v, h.1, ?_, fun e he => ?_⟩ (chain_of_rounds rest (t ++ out) h.2 k.2)
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil t k.1.1
      have := (mem e).1 he
      exact ⟨e, this.1, this.2.1, this.2.2⟩
    · rw [alive_append]
      have := mem e
      by_cases a : alive out e = true
      · by_cases w : Within (C e) (lineFlow N (mask (alive out) b) (entries v) e)
        · have : e ∉ t := fun q => ((mem e).1 q).2.2 w
          simp [a, w, this]
        · have : e ∈ t := (mem e).2 ⟨he, a, w⟩
          simp [a, w, this]
      · simp [a]

theorem ohm_of_ohmFlow {N : Net} {r v : Nat → Rat} (hr : ∀ e, e < N.m → 0 < r e) : Ohm N r v (ohmFlow N r v) :=
  fun e he => mul_div_self (hr e he)

theorem up_ohm {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] {φ : Rat → K}
    (E : Emb φ) {N : Net} {r v f : Nat → Rat} (h : Ohm N r v f) :
    Ohm N (fun e => φ (r e)) (fun i => φ (v i)) (fun e => φ (f e)) := fun e he => by
  rw [← E.mul, h e he, E.drop]

theorem base_ok {G : Grid} (h : G.net.Ok) : G.base.Ok := fun e he =>
  h e (by have : e < G.lines.length - 1 := he; show e < G.lines.length; omega)

/-- **Soundness.** A certificate without faults proves its claim. -/
theorem sound (c : Cert) (h : faults c = []) : Claim c := by
  cases c with
  | thomson G r p v f E =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨ok, _⟩, hr⟩, ho⟩, hc⟩, he⟩ := h
    intro K _ _ _ _ _ _ φ E'
    have hr' : ∀ e, e < G.net.m → 0 < up φ r e := fun e h => E'.positive.2 (hr e h)
    have ho' := up_ohm E' ho
    have hc' := E'.carries hc
    have ee : energy G.net (up φ r) (up φ f) = φ E := by rw [← he, E'.energy]; rfl
    refine ⟨hc', fun g cg => ?_⟩
    have t := thomson ok hr' ho' hc' cg
    have gap := thomson_gap ok ho' hc' cg
    have ee' : energy G.net (up φ r) (fun e => φ (entries f e)) = φ E := ee
    rw [show energy G.net (fun e => φ (entries r e)) (fun e => φ (entries f e)) = φ E from ee] at gap
    rw [ee'] at t
    exact ⟨gap, t⟩
  | rayleigh G r r' p v v' E E' =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨ok, _⟩, hr⟩, le⟩, hc⟩, he⟩ := h
    have o := ohm_of_ohmFlow (v := entries v) fun e he => (hr e he).1
    have o' := ohm_of_ohmFlow (v := entries v') fun e he => (hr e he).2
    refine ⟨by rw [← he.1, ← he.2]; exact rayleigh ok (fun e h => Std.le_of_lt (hr e h).2) le o' hc.1 hc.2, ?_⟩
    intro K _ _ _ _ _ _ φ E''
    refine ⟨⟨⟨_, E''.carries hc.1, by rw [← he.1, E''.energy]; rfl⟩, fun g cg => ?_⟩,
      ⟨_, E''.carries hc.2, by rw [← he.2, E''.energy]; rfl⟩, fun g cg => ?_⟩
    · rw [← he.1, E''.energy]
      exact (thomson ok (fun e h => E''.positive.2 (hr e h).1) (up_ohm E'' o) (E''.carries hc.1) cg).1
    · rw [← he.2, E''.energy]
      exact (thomson ok (fun e h => E''.positive.2 (hr e h).2) (up_ohm E'' o') (E''.carries hc.2) cg).1
  | wardrop G a c s t d f w f' w' T T' =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, ne, hs, ht⟩, _⟩, ha, hd⟩, hc⟩, hn⟩, ho⟩, hu⟩, hT⟩, lt⟩ := h
    have W : Wardrop G.base (entries a) (entries c) s t d (entries f) (entries w) :=
      ⟨hc.1, hn.1, ho.1, fun e he p => Std.le_antisymm (ho.1 e he) (hu.1 e he p)⟩
    have W' : Wardrop G.net (entries a) (entries c) s t d (entries f') (entries w') :=
      ⟨hc.2, hn.2, ho.2, fun e he p => Std.le_antisymm (ho.2 e he) (hu.2 e he p)⟩
    refine ⟨lt, Grid.base_more ne, ?_⟩
    intro K _ _ _ _ _ _ φ E
    have sub : ∀ e, e < G.base.m → e < G.net.m := fun e he => by
      have : e < G.lines.length - 1 := he
      show e < G.lines.length; omega
    refine ⟨⟨⟨_, _, E.wardrop W⟩, fun g u U => ?_⟩, ⟨_, _, E.wardrop W'⟩, fun g u U => ?_⟩
    · rw [← hT.1, E.sub]
      exact (wardrop_unique (base_ok ok) hs ht (fun e he => E.nonneg.2 (ha e (sub e he))) (E.positive.2 hd) U
        (E.wardrop W)).2
    · rw [← hT.2, E.sub]
      exact (wardrop_unique ok hs ht (fun e he => E.nonneg.2 (ha e he)) (E.positive.2 hd) U (E.wardrop W')).2
  | thermal G b C p v v' e =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨ok, ne, he⟩, _⟩, hb⟩, hs⟩, hi⟩, ho⟩ := h
    refine ⟨Grid.base_more ne, he, ?_⟩
    intro K _ _ _ _ _ _ φ E
    have sub : ∀ e, e < G.base.m → e < G.net.m := fun e he => by
      have : e < G.lines.length - 1 := he
      show e < G.lines.length; omega
    have hb' : ∀ e, e < G.net.m → 0 ≤ up φ b e := fun e he => Std.le_of_lt (E.positive.2 (hb e he))
    refine ⟨⟨⟨_, E.solves hs.1⟩, fun u U e he => ?_⟩, ⟨_, E.solves hs.2⟩, fun u U => ?_⟩
    · rw [dc_unique (base_ok ok) (fun e he => hb' e (sub e he)) U (E.solves hs.1) e he]
      show Within _ (lineFlow G.base (fun e => φ (entries b e)) (fun i => φ (entries v i)) e)
      rw [← E.lineFlow]; exact E.within.2 (hi e he)
    · rw [dc_unique ok hb' U (E.solves hs.2) e (sub e he)]
      show ¬ Within _ (lineFlow G.net (fun e => φ (entries b e)) (fun i => φ (entries v' i)) e)
      rw [← E.lineFlow]; exact fun q => ho (E.within.1 q)
  | secure G b C p v plans =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok, _⟩, hb⟩, hs⟩, hi⟩, ht⟩, hn⟩, hl⟩, hc⟩ := h
    intro K _ _ _ _ _ _ φ E
    have hb' : ∀ e, e < G.net.m → 0 ≤ up φ b e := fun e he => Std.le_of_lt (E.positive.2 (hb e he))
    have safe : Safe G.net (up φ C) (lineFlow G.net (up φ b) (up φ v)) := fun e he => by
      show Within _ (lineFlow G.net (fun e => φ (entries b e)) (fun i => φ (entries v i)) e)
      rw [← E.lineFlow]; exact E.within.2 (hi e he)
    refine ⟨⟨_, E.solves hs⟩, fun u U e he => ?_, fun l ll nb => ?_⟩
    · rw [dc_unique ok hb' U (E.solves hs) e he]; exact safe e he
    · have t := ht l ll; have n := hn l ll; have o := hl l ll; have c := hc l ll
      cases q : planAt plans l with
      | reroute g =>
        rw [q] at t n o
        simp only [planTransfer, planShare, planLoads] at t n o
        refine secure_after ok ll hb' (E.solves hs) safe (E.transfer t) (fun z => n ?_) fun e he ne => ?_
        · have z' : lineFlow G.net (fun e => φ (entries b e)) (fun i => φ (entries g i)) l = 1 := z
          rw [← E.lineFlow, ← E.one] at z'; exact E.inj.1 z'
        · have := E.within.2 (o e he ne)
          rw [E.add, E.mul, E.lodf, E.lineFlow, E.lineFlow] at this
          exact this
      | bridge S =>
        rw [q] at c
        exact absurd ⟨tests S, c.1, fun e he ne cr => absurd (c.2 e he cr) ne⟩ nb
  | island G p out S =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨ok, _⟩, hs⟩, hn⟩ := h
    intro K _ _ _ _ _ _ φ E
    refine island_infeasible ok (S := tests S) (dead := (· ∈ out)) hs fun z => hn ?_
    have : φ (inside G.net (tests S) (entries p)) = φ 0 := by rw [E.inside, E.zero]; exact z
    exact E.inj.1 this
  | cascade G b C p v l rounds S =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok, _⟩, _⟩, hb⟩, hs⟩, hi⟩, ht⟩, hc⟩, hn⟩ := h
    intro K _ _ _ _ _ _ φ E
    have hb' : ∀ e, e < G.net.m → 0 ≤ up φ b e := fun e he => Std.le_of_lt (E.positive.2 (hb e he))
    have ch := E.chain (chain_of_rounds rounds [l] hs.2 ht)
    refine ⟨fun u U e he => ?_, ⟨_, ch⟩, fun on hon => ?_⟩
    · rw [dc_unique ok hb' U (E.solves hs.1) e he]
      show -φ (entries C e) < lineFlow G.net (fun e => φ (entries b e)) (fun i => φ (entries v i)) e
        ∧ lineFlow G.net (fun e => φ (entries b e)) (fun i => φ (entries v i)) e < φ (entries C e)
      rw [← E.lineFlow, ← E.neg]; exact ⟨E.lt.2 (hi e he).1, E.lt.2 (hi e he).2⟩
    · have same := cascade_deterministic ok hb' (fun _ _ => rfl) ch hon
      have dead : Blackout G.net (up φ b) (up φ p) (alive (lost [l] rounds)) := by
        refine blackout_of_cut ok (S := tests S) (fun e he cr => ?_) fun z => hn ?_
        · have := hc e he cr; simp [alive, this]
        · have : φ (inside G.net (tests S) (entries p)) = φ 0 := by rw [E.inside, E.zero]; exact z
          exact E.inj.1 this
      refine ⟨fun e he => ?_, fun ⟨u, U⟩ => dead ⟨u, mask_congr (fun e he => (same e he).symm) U⟩⟩
      rw [← same e he]; simp [alive]
  | unsync G k P S =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨ok, _⟩, hk⟩, hv⟩ := h
    intro K _ _ _ _ _ _ φ E
    refine no_lock_of_cut ok (fun e he => E.nonneg.2 (hk e he)) (S := tests S) fun q => hv (E.within.1 ?_)
    rw [E.across, E.inside]; exact q
  | cohesive G k P x y q routes lam =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok, _⟩, hk⟩, hu⟩, hp⟩, hc⟩, hr⟩, hl⟩, hm⟩ := h
    refine ⟨hl, ⟨hu, hp⟩, hc, ?_⟩
    intro K _ _ _ _ _ _ φ E z hz
    refine locking_margin ok (c := fun e => φ (weights G.net (entries k) (entries x) (entries y) e))
      (fun e he => E.positive.2 (mul_pos (hk e he) (hc e he))) (E.routed hr) (E.nonneg.2 (Std.le_of_lt hl)) ?_ hz
    rw [← E.routeCost, ← E.mul, ← E.one]; exact E.le.2 hm
  | saddle G k P x y z =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨_, hu⟩, hp⟩, hz⟩, hn⟩ := h
    exact ⟨⟨hu, hp⟩, hz, hn⟩
  | lumped M D P R W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨hM, hD, hP⟩, a⟩, b⟩ := h
    intro K _ _ _ _ _ _ φ E C w w' S
    exact (sizing_iff C (E.positive.2 hM) (E.positive.2 hD) (E.nonneg.2 hP) S).2
      ⟨by rw [← E.mul]; exact E.le.2 a, by rw [← E.mul]; exact E.le.2 b⟩
  | governor M k P R W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨hM, hk, hP, hW⟩, a⟩, b⟩ := h
    intro K _ _ _ _ _ _ φ E C D hD w g w' g' G t ht
    exact governor_safe C (E.positive.2 hM) hD (E.positive.2 hk) (E.nonneg.2 hW) G (E.nonneg.2 hP)
      (by rw [← E.mul]; exact E.le.2 a) (by simp only [← E.mul]; exact E.le.2 b) ht
  | ramp M r P W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨hM, hr, hP⟩, a⟩ := h
    intro K _ _ _ _ _ _ φ E C w w' S
    exact (ramp_sizing_iff C (E.positive.2 hM) (E.positive.2 hr) (E.nonneg.2 hP) S).2
      (by rw [← E.two]; simp only [← E.mul]; exact E.le.2 a)
  | turbine M D k T P R W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨hM, hD, hk, hT, hP⟩, a⟩, b⟩, c⟩ := h
    intro K _ _ _ _ _ _ φ E C w g w' g' G t ht
    exact turbine_safe C (E.positive.2 hM) (E.nonneg.2 hD) (E.positive.2 hk) (E.positive.2 hT) (E.nonneg.2 hP) G
      (by rw [← E.mul]; exact E.le.2 a) (by simp only [← E.mul, ← E.add]; exact E.le.2 b)
      (by simp only [← E.mul, ← E.add, ← E.sub]; exact E.le.2 c) ht
  | twoArea M1 M2 D1 D2 T P R W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨h1, h2, d1, d2, hS, hT, hP, hR⟩, a⟩, b⟩, c⟩ := h
    intro K _ _ _ _ _ _ φ E C w1 w2 f w1' w2' f' S t ht
    exact two_area_safe C (E.positive.2 h1) (E.positive.2 h2) (E.nonneg.2 d1) (E.nonneg.2 d2)
      (by rw [← E.add]; exact E.positive.2 hS) (E.positive.2 hT) (E.nonneg.2 hP) (E.nonneg.2 hR) S
      (by rw [← E.mul]; exact E.le.2 a.1) (by simp only [← E.mul]; exact E.le.2 a.2)
      (by simp only [← E.mul, ← E.add]; exact E.le.2 b)
      (by simp only [← E.mul, ← E.add, ← E.sub]; exact E.le.2 c.1)
      (by simp only [← E.mul, ← E.add, ← E.sub]; exact E.le.2 c.2) ht
  | undersized M k P R W =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨hM, hk, hP, hW⟩, a⟩ := h
    intro K _ _ _ _ _ _ φ E C w g w' g' G
    refine Classical.byContradiction fun no => a ?_
    have all : ∀ t, 0 ≤ t → Within (φ R) (w' t) ∧ Within (φ W) (w t) := fun t ht =>
      Classical.byContradiction fun q => no ⟨t, ht, q⟩
    have := (governor_sizing_iff C (E.positive.2 hM) (E.positive.2 hk) (E.nonneg.2 hP) (E.nonneg.2 hW) G).1 all
    simp only [← E.mul] at this
    exact ⟨E.le.1 this.1, E.le.1 this.2⟩
  | run M D k h' P W n =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨hM, hD, hk, hh⟩, a⟩ := h
    intro K _ _ _ _ _ _ φ E w g S q
    have M0 : 0 < φ M := E.positive.2 hM
    have D0 : 0 ≤ φ D := E.nonneg.2 hD
    have k0 : 0 < φ k := E.positive.2 hk
    have h0 : 0 < φ h' := E.positive.2 hh
    have nz : 4 * φ M + 2 * φ h' * φ D + φ h' * φ h' * φ k ≠ 0 := by
      have := mul_nonneg (Std.le_of_lt h0) D0
      have := mul_pos (mul_pos h0 h0) k0
      grind
    have e := govRun_unique nz S n
    rw [E.govRun] at e
    have : w n = φ (govRun M D k h' P n).1 := (congrArg Prod.fst e).symm
    rw [this] at q
    exact a (E.within.1 q)
  | placement M P x R total =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨hR, _⟩, hx⟩, hr⟩, hs⟩, hm⟩ := h
    refine ⟨fun i hi => ⟨hx i hi, hr i hi⟩, hs, fun z hz hzr => ?_⟩
    rw [← hs]
    exact Std.le_trans hm (least_added_inertia hR hz hzr).1

/-! ### Exactness: for the closed sizing rules a rejection is also a proof -/

/-- With valid parameters, a rejected lumped certificate means that every trajectory breaks a limit. -/
theorem lumped_exact {M D P R W : Rat} (hM : 0 < M) (hD : 0 < D) (hP : 0 ≤ P) (h : faults (.lumped M D P R W) ≠ []) :
    Everywhere fun K _ _ _ φ => Complete K → ∀ w w' : K → K, Swing (φ M) (φ D) (φ P) w w' →
      ∃ t, 0 ≤ t ∧ ¬ (Within (φ R) (w' t) ∧ Within (φ W) (w t)) := by
  intro K _ _ _ _ _ _ φ E C w w' S
  refine Classical.byContradiction fun no => h ?_
  have all : ∀ t, 0 ≤ t → Within (φ R) (w' t) ∧ Within (φ W) (w t) := fun t ht =>
    Classical.byContradiction fun q => no ⟨t, ht, q⟩
  have := (sizing_iff C (E.positive.2 hM) (E.positive.2 hD) (E.nonneg.2 hP) S).1 all
  simp only [← E.mul] at this
  simp only [faults, List.append_eq_nil_iff, chk_nil]
  exact ⟨⟨⟨hM, hD, hP⟩, E.le.1 this.1⟩, E.le.1 this.2⟩

/-- With valid parameters, every rejected governor certificate is an accepted `undersized` certificate. -/
theorem governor_exact {M k P R W : Rat} (hM : 0 < M) (hk : 0 < k) (hP : 0 ≤ P) (hW : 0 ≤ W) :
    faults (.governor M k P R W) ≠ [] ↔ faults (.undersized M k P R W) = [] := by
  simp only [faults, ne_eq, List.append_eq_nil_iff, chk_nil, hM, hk, hP, hW, and_self, true_and]
end GridResilience
