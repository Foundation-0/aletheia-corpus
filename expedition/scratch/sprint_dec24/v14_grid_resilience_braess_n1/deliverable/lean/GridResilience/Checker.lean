import GridResilience.Embed
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GridResilience
/-! ## 8. A certificate checker over the rationals, proved sound in every ordered field -/

/-- A network as data: number of nodes and list of directed lines. -/
structure Grid where
  n : Nat
  lines : List (Nat × Nat)
deriving DecidableEq

def Grid.net (G : Grid) : Net :=
  ⟨G.n, G.lines.length, fun e => (G.lines.getD e (0, 0)).1, fun e => (G.lines.getD e (0, 0)).2⟩
/-- The network before its last line was added. -/
def Grid.base (G : Grid) : Net := { G.net with m := G.lines.length - 1 }

theorem Grid.base_more {G : Grid} (h : G.lines ≠ []) : G.base.more = G.net := by
  have : G.lines.length - 1 + 1 = G.lines.length := by
    have := List.length_pos_iff.2 h; omega
  show ({ G.net with m := G.lines.length - 1 + 1 } : Net) = _
  rw [this]; rfl

def tests (S : List Bool) : Nat → Bool := fun i => S.getD i false
/-- Lines still in service when those in `out` are lost. -/
def alive (out : List Nat) : Nat → Bool := fun e => !out.contains e

/-- What a certificate says about losing one line. -/
inductive Plan
  /-- the potential of a unit transfer across the line -/
  | reroute (h : List Rat)
  /-- a node set that the line alone joins to the rest -/
  | bridge (S : List Bool)
deriving DecidableEq

inductive Tag
  | badNetwork | lengthMismatch | badResistance | ohmViolated | kclViolated | wrongEnergy | resistanceRaised
  | badDelay | negativeFlow | shortcutOpen | usedNotTight | wrongTime | noParadox
  | badSusceptance | intactOverload | noOverload | badTransfer | islanding | outageOverload | notABridge
  | cutNotSevered | cutBalanced | wrongTrip
  | badCoupling | cutNotViolated | notUnit | powerMismatch | notCohesive | badRoute | badMargin | marginTooLarge
  | notCentered | notNegative
  | badParameters | rocofTooFast | droopTooWeak | nadirTooLow | noViolation
  | negativeInertia | areaUnderInertia | wrongTotal | notMinimal
deriving DecidableEq, Repr

/-- Certificates. All numbers are rational, lists are indexed by node or by line. -/
inductive Cert
  /-- resistances, injections, potential, flow, least dissipation -/
  | thomson (G : Grid) (r p v f : List Rat) (E : Rat)
  /-- two resistance lists with their potentials and least dissipations -/
  | rayleigh (G : Grid) (r r' p v v' : List Rat) (E E' : Rat)
  /-- delays `a f + c`, origin, destination, demand; equilibrium before and after the last line opens -/
  | wardrop (G : Grid) (a c : List Rat) (s t : Nat) (d : Rat) (f w f' w' : List Rat) (T T' : Rat)
  /-- susceptances, limits, injections, angles before and after the last line is built, overloaded line -/
  | thermal (G : Grid) (b C p v v' : List Rat) (e : Nat)
  /-- intact angles and one plan per line -/
  | secure (G : Grid) (b C p v : List Rat) (plans : List Plan)
  /-- lost lines and the node set they cut off -/
  | island (G : Grid) (p : List Rat) (out : List Nat) (S : List Bool)
  /-- first lost line, then for each round the angles and the lines that trip, then the final island -/
  | cascade (G : Grid) (b C p v : List Rat) (l : Nat) (rounds : List (List Rat × List Nat)) (S : List Bool)
  /-- couplings, injections and an overloaded cut -/
  | unsync (G : Grid) (k P : List Rat) (S : List Bool)
  /-- locked phases, routes to the profile `q`, stiffness margin -/
  | cohesive (G : Grid) (k P x y q : List Rat) (routes : List (List Rat)) (lam : Rat)
  /-- locked phases and a direction of negative curvature -/
  | saddle (G : Grid) (k P x y z : List Rat)
  | lumped (M D P R W : Rat)
  | governor (M k P R W : Rat)
  | ramp (M r P W : Rat)
  | turbine (M D k T P R W : Rat)
  | twoArea (M1 M2 D1 D2 T P R W : Rat)
  /-- an undamped governor that must break a limit -/
  | undersized (M k P R W : Rat)
  /-- midpoint steps of length `h` that leave the band at step `n` -/
  | run (M D k h P W : Rat) (n : Nat)
  /-- inertia, loss and added inertia per area -/
  | placement (M P x : List Rat) (R total : Rat)

def chk (p : Prop) [Decidable p] (t : Tag) : List Tag := if p then [] else [t]
theorem chk_nil {p : Prop} [Decidable p] {t : Tag} : chk p t = [] ↔ p := by
  unfold chk; split <;> simp_all

instance (c x : Rat) : Decidable (Within c x) := by unfold Within; infer_instance
instance (N : Net) : Decidable N.Ok := by unfold Net.Ok; infer_instance
instance (N : Net) (p f : Nat → Rat) : Decidable (Carries N p f) := by unfold Carries; infer_instance
instance (N : Net) (b p v : Nat → Rat) : Decidable (Solves N b p v) := by unfold Solves; infer_instance
instance (N : Net) (b h : Nat → Rat) (s t : Nat) : Decidable (Transfer N b s t h) := by unfold Transfer; infer_instance
instance (N : Net) (r v f : Nat → Rat) : Decidable (Ohm N r v f) := by unfold Ohm; infer_instance
instance (N : Net) (C f : Nat → Rat) : Decidable (Safe N C f) := by unfold Safe; infer_instance
instance (N : Net) (q : Nat → Rat) (g : Nat → Nat → Rat) : Decidable (Routed N q g) := by unfold Routed; infer_instance

/-- Flow that Ohm's law assigns to a potential. -/
def ohmFlow (N : Net) (r v : Nat → Rat) : Nat → Rat := fun e => drop N v e / r e

/-- The set `S` has no line of `N` across it except those satisfying `ex`. -/
def Severs (N : Net) (S : Nat → Bool) (ex : Nat → Prop) : Prop :=
  ∀ e, e < N.m → S (N.src e) ≠ S (N.dst e) → ex e
instance (N : Net) (S : Nat → Bool) (ex : Nat → Prop) [DecidablePred ex] : Decidable (Severs N S ex) := by
  unfold Severs; infer_instance

/-- Lines in service that are over their limit. -/
def overloaded (N : Net) (b C : Nat → Rat) (on : Nat → Bool) (v : Nat → Rat) : List Nat :=
  (List.range N.m).filter fun e => on e && !decide (Within (C e) (lineFlow N (mask on b) v e))

/-- A test applied to every round, with the lines lost so far. -/
def allRounds (q : List Nat → List Rat → List Nat → Bool) : List Nat → List (List Rat × List Nat) → Bool
  | _, [] => true
  | out, (v, t) :: rest => q out v t && allRounds q (t ++ out) rest
def lost : List Nat → List (List Rat × List Nat) → List Nat
  | out, [] => out
  | out, (_, t) :: rest => lost (t ++ out) rest

def planFits (n : Nat) (p : Plan) : Prop := match p with
  | .reroute h => h.length = n
  | .bridge S => S.length = n
instance (n : Nat) (p : Plan) : Decidable (planFits n p) := by unfold planFits; split <;> infer_instance

/-- The four questions asked about the plan `p` for line `l`. -/
def planTransfer (N : Net) (b : Nat → Rat) (l : Nat) (p : Plan) : Prop := match p with
  | .reroute h => Transfer N b (N.src l) (N.dst l) (entries h)
  | .bridge _ => True
def planShare (N : Net) (b : Nat → Rat) (l : Nat) (p : Plan) : Prop := match p with
  | .reroute h => lineFlow N b (entries h) l ≠ 1
  | .bridge _ => True
def planLoads (N : Net) (b C v : Nat → Rat) (l : Nat) (p : Plan) : Prop := match p with
  | .reroute h => ∀ e, e < N.m → e ≠ l → Within (C e) (lineFlow N b v e + lodf N b (entries h) l e * lineFlow N b v l)
  | .bridge _ => True
def planCut (N : Net) (l : Nat) (p : Plan) : Prop := match p with
  | .reroute _ => True
  | .bridge S => tests S (N.src l) ≠ tests S (N.dst l) ∧ Severs N (tests S) (· = l)
instance (N : Net) (b : Nat → Rat) (l : Nat) (p : Plan) : Decidable (planTransfer N b l p) := by
  unfold planTransfer; split <;> infer_instance
instance (N : Net) (b : Nat → Rat) (l : Nat) (p : Plan) : Decidable (planShare N b l p) := by
  unfold planShare; split <;> infer_instance
instance (N : Net) (b C v : Nat → Rat) (l : Nat) (p : Plan) : Decidable (planLoads N b C v l p) := by
  unfold planLoads; split <;> infer_instance
instance (N : Net) (l : Nat) (p : Plan) : Decidable (planCut N l p) := by
  unfold planCut; split <;> infer_instance
def planAt (plans : List Plan) (l : Nat) : Plan := plans.getD l (.bridge [])

/-- Cosine-weighted couplings. -/
def weights (N : Net) (k x y : Nat → Rat) : Nat → Rat := fun e => k e * cs N x y e

/-- All faults of a certificate. An empty list means acceptance. -/
def faults : Cert → List Tag
  | .thomson G r p v f E =>
    chk G.net.Ok .badNetwork
      ++ chk (r.length = G.lines.length ∧ p.length = G.n ∧ v.length = G.n ∧ f.length = G.lines.length) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries r e) .badResistance
      ++ chk (Ohm G.net (entries r) (entries v) (entries f)) .ohmViolated
      ++ chk (Carries G.net (entries p) (entries f)) .kclViolated
      ++ chk (energy G.net (entries r) (entries f) = E) .wrongEnergy
  | .rayleigh G r r' p v v' E E' =>
    chk G.net.Ok .badNetwork
      ++ chk (r.length = G.lines.length ∧ r'.length = G.lines.length ∧ p.length = G.n ∧ v.length = G.n
        ∧ v'.length = G.n) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries r e ∧ 0 < entries r' e) .badResistance
      ++ chk (∀ e, e < G.net.m → entries r' e ≤ entries r e) .resistanceRaised
      ++ chk (Carries G.net (entries p) (ohmFlow G.net (entries r) (entries v))
        ∧ Carries G.net (entries p) (ohmFlow G.net (entries r') (entries v'))) .kclViolated
      ++ chk (energy G.net (entries r) (ohmFlow G.net (entries r) (entries v)) = E
        ∧ energy G.net (entries r') (ohmFlow G.net (entries r') (entries v')) = E') .wrongEnergy
  | .wardrop G a c s t d f w f' w' T T' =>
    chk (G.net.Ok ∧ G.lines ≠ [] ∧ s < G.n ∧ t < G.n) .badNetwork
      ++ chk (a.length = G.lines.length ∧ c.length = G.lines.length ∧ f.length + 1 = G.lines.length ∧ w.length = G.n
        ∧ f'.length = G.lines.length ∧ w'.length = G.n) .lengthMismatch
      ++ chk ((∀ e, e < G.net.m → 0 ≤ entries a e) ∧ 0 < d) .badDelay
      ++ chk (Carries G.base (demand s t d) (entries f) ∧ Carries G.net (demand s t d) (entries f')) .kclViolated
      ++ chk ((∀ e, e < G.base.m → 0 ≤ entries f e) ∧ ∀ e, e < G.net.m → 0 ≤ entries f' e) .negativeFlow
      ++ chk ((∀ e, e < G.base.m → entries w (G.base.dst e) ≤ entries w (G.base.src e)
            + delay (entries a) (entries c) (entries f) e)
          ∧ ∀ e, e < G.net.m → entries w' (G.net.dst e) ≤ entries w' (G.net.src e)
            + delay (entries a) (entries c) (entries f') e) .shortcutOpen
      ++ chk ((∀ e, e < G.base.m → 0 < entries f e → entries w (G.base.src e)
            + delay (entries a) (entries c) (entries f) e ≤ entries w (G.base.dst e))
          ∧ ∀ e, e < G.net.m → 0 < entries f' e → entries w' (G.net.src e)
            + delay (entries a) (entries c) (entries f') e ≤ entries w' (G.net.dst e)) .usedNotTight
      ++ chk (entries w t - entries w s = T ∧ entries w' t - entries w' s = T') .wrongTime
      ++ chk (T < T') .noParadox
  | .thermal G b C p v v' e =>
    chk (G.net.Ok ∧ G.lines ≠ [] ∧ e < G.base.m) .badNetwork
      ++ chk (b.length = G.lines.length ∧ C.length = G.lines.length ∧ p.length = G.n ∧ v.length = G.n
        ∧ v'.length = G.n) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries b e) .badSusceptance
      ++ chk (Solves G.base (entries b) (entries p) (entries v) ∧ Solves G.net (entries b) (entries p) (entries v'))
        .kclViolated
      ++ chk (Safe G.base (entries C) (lineFlow G.base (entries b) (entries v))) .intactOverload
      ++ chk (¬ Within (entries C e) (lineFlow G.net (entries b) (entries v') e)) .noOverload
  | .secure G b C p v plans =>
    chk G.net.Ok .badNetwork
      ++ chk (b.length = G.lines.length ∧ C.length = G.lines.length ∧ p.length = G.n ∧ v.length = G.n
        ∧ plans.length = G.lines.length ∧ ∀ p ∈ plans, planFits G.n p) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries b e) .badSusceptance
      ++ chk (Solves G.net (entries b) (entries p) (entries v)) .kclViolated
      ++ chk (Safe G.net (entries C) (lineFlow G.net (entries b) (entries v))) .intactOverload
      ++ chk (∀ l, l < G.net.m → planTransfer G.net (entries b) l (planAt plans l)) .badTransfer
      ++ chk (∀ l, l < G.net.m → planShare G.net (entries b) l (planAt plans l)) .islanding
      ++ chk (∀ l, l < G.net.m → planLoads G.net (entries b) (entries C) (entries v) l (planAt plans l)) .outageOverload
      ++ chk (∀ l, l < G.net.m → planCut G.net l (planAt plans l)) .notABridge
  | .island G p out S =>
    chk G.net.Ok .badNetwork ++ chk (p.length = G.n ∧ S.length = G.n) .lengthMismatch
      ++ chk (Severs G.net (tests S) (· ∈ out)) .cutNotSevered
      ++ chk (inside G.net (tests S) (entries p) ≠ 0) .cutBalanced
  | .cascade G b C p v l rounds S =>
    chk (G.net.Ok ∧ l < G.net.m) .badNetwork
      ++ chk (b.length = G.lines.length ∧ C.length = G.lines.length ∧ p.length = G.n ∧ v.length = G.n
        ∧ S.length = G.n ∧ ∀ r ∈ rounds, r.1.length = G.n) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries b e) .badSusceptance
      ++ chk (Solves G.net (entries b) (entries p) (entries v)
        ∧ allRounds (fun out v _ => decide (Solves G.net (mask (alive out) (entries b)) (entries p) (entries v)))
          [l] rounds = true) .kclViolated
      ++ chk (∀ e, e < G.net.m → -entries C e < lineFlow G.net (entries b) (entries v) e
        ∧ lineFlow G.net (entries b) (entries v) e < entries C e) .intactOverload
      ++ chk (allRounds (fun out v t => decide (t ≠ [] ∧ overloaded G.net (entries b) (entries C) (alive out) (entries v) = t))
          [l] rounds = true) .wrongTrip
      ++ chk (Severs G.net (tests S) (· ∈ lost [l] rounds)) .cutNotSevered
      ++ chk (inside G.net (tests S) (entries p) ≠ 0) .cutBalanced
  | .unsync G k P S =>
    chk G.net.Ok .badNetwork
      ++ chk (k.length = G.lines.length ∧ P.length = G.n ∧ S.length = G.n) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 ≤ entries k e) .badCoupling
      ++ chk (¬ Within (across G.net (tests S) (entries k)) (inside G.net (tests S) (entries P))) .cutNotViolated
  | .cohesive G k P x y q routes lam =>
    chk G.net.Ok .badNetwork
      ++ chk (k.length = G.lines.length ∧ P.length = G.n ∧ x.length = G.n ∧ y.length = G.n ∧ q.length = G.n
        ∧ routes.length = G.n ∧ ∀ g ∈ routes, g.length = G.lines.length) .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries k e) .badCoupling
      ++ chk (∀ i, i < G.net.n → entries x i * entries x i + entries y i * entries y i = 1) .notUnit
      ++ chk (Carries G.net (entries P) fun e => entries k e * sn G.net (entries x) (entries y) e) .powerMismatch
      ++ chk (∀ e, e < G.net.m → 0 < cs G.net (entries x) (entries y) e) .notCohesive
      ++ chk (Routed G.net (entries q) fun i => entries (routes.getD i [])) .badRoute
      ++ chk (0 < lam) .badMargin
      ++ chk (lam * routeCost G.net (weights G.net (entries k) (entries x) (entries y))
          (fun i => entries (routes.getD i [])) ≤ 1) .marginTooLarge
  | .saddle G k P x y z =>
    chk G.net.Ok .badNetwork
      ++ chk (k.length = G.lines.length ∧ P.length = G.n ∧ x.length = G.n ∧ y.length = G.n ∧ z.length = G.n)
        .lengthMismatch
      ++ chk (∀ e, e < G.net.m → 0 < entries k e) .badCoupling
      ++ chk (∀ i, i < G.net.n → entries x i * entries x i + entries y i * entries y i = 1) .notUnit
      ++ chk (Carries G.net (entries P) fun e => entries k e * sn G.net (entries x) (entries y) e) .powerMismatch
      ++ chk (sum G.net.n (entries z) = 0) .notCentered
      ++ chk (stiff G.net (weights G.net (entries k) (entries x) (entries y)) (entries z) < 0) .notNegative
  | .lumped M D P R W =>
    chk (0 < M ∧ 0 < D ∧ 0 ≤ P) .badParameters ++ chk (P ≤ M * R) .rocofTooFast ++ chk (P ≤ D * W) .droopTooWeak
  | .governor M k P R W =>
    chk (0 < M ∧ 0 < k ∧ 0 ≤ P ∧ 0 ≤ W) .badParameters ++ chk (P ≤ M * R) .rocofTooFast
      ++ chk (P * P ≤ k * M * (W * W)) .nadirTooLow
  | .ramp M r P W =>
    chk (0 < M ∧ 0 < r ∧ 0 ≤ P) .badParameters ++ chk (P * P ≤ 2 * (r * M) * W) .nadirTooLow
  | .turbine M D k T P R W =>
    chk (0 < M ∧ 0 ≤ D ∧ 0 < k ∧ 0 < T ∧ 0 ≤ P) .badParameters ++ chk (P ≤ M * R) .rocofTooFast
      ++ chk (P ≤ (D + k) * W) .droopTooWeak
      ++ chk (P * P * (M + T * k) ≤ M * (((D + k) * W - P) * ((D + k) * W - P))) .nadirTooLow
  | .twoArea M1 M2 D1 D2 T P R W =>
    chk (0 < M1 ∧ 0 < M2 ∧ 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 < D1 + D2 ∧ 0 < T ∧ 0 ≤ P ∧ 0 ≤ R) .badParameters
      ++ chk (P ≤ M1 * R ∧ P * P ≤ M1 * M2 * (R * R)) .rocofTooFast ++ chk (P ≤ (D1 + D2) * W) .droopTooWeak
      ++ chk (P * P * (T * (M1 + M2) + D2 * D2) ≤ T * M1 * (((D1 + D2) * W - P) * ((D1 + D2) * W - P))
        ∧ P * P * (T * (M1 + M2) + D2 * D2) ≤ T * M2 * (((D1 + D2) * W - P) * ((D1 + D2) * W - P))) .nadirTooLow
  | .undersized M k P R W =>
    chk (0 < M ∧ 0 < k ∧ 0 ≤ P ∧ 0 ≤ W) .badParameters
      ++ chk (¬ (P ≤ M * R ∧ P * P ≤ k * M * (W * W))) .noViolation
  | .run M D k h P W n =>
    chk (0 < M ∧ 0 ≤ D ∧ 0 < k ∧ 0 < h) .badParameters ++ chk (¬ Within W (govRun M D k h P n).1) .noViolation
  | .placement M P x R total =>
    chk (0 < R) .badParameters ++ chk (P.length = M.length ∧ x.length = M.length) .lengthMismatch
      ++ chk (∀ i, i < M.length → 0 ≤ entries x i) .negativeInertia
      ++ chk (∀ i, i < M.length → entries P i ≤ (entries M i + entries x i) * R) .areaUnderInertia
      ++ chk (sum M.length (entries x) = total) .wrongTotal
      ++ chk (sum M.length (entries x) ≤ sum M.length fun i => pospart (entries P i / R - entries M i)) .notMinimal
end GridResilience
