import Cascade

/-!
# Scope of the comparison equations

`Scope.oneLaw_iff` concerns whole-node deletion across all systems.
Here we keep `Assembles` and project to positive scales as in `Scope.outputs`.

* `reducedRun` replaces the index node with a single matrix equality.
* `withoutWords` and `minimalOnMU` isolate the role of the inference condition.
* `lastThreeOutputs` and `missingLink` characterize the outputs when the
  score-to-index link is absent. The first matrix can vary with scale.
* `constantReturns` and `extraSymmetry` test the limits of score recovery
  and the determinant-one restriction.

The comparison plane generators are fixed. The public boost equations
still read the first matrix. See `Supplement/BoostReview.lean`.
-/

noncomputable section
namespace Physics.CascadeReview
open Foundation.Root Single Equilibrium.Heat
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
variable {h : ℝ} {x : Trial}

/-- The field witness demanded by planes already contains the index test. -/
theorem indexFromFields
    (hf : Comparison.step S h .fields x)
    (hp : Comparison.step S h .planes x) :
    Comparison.index h (x .index).1 := by
  obtain ⟨⟨p,mem,_⟩,_⟩ := (show PlaneComparison.samples _ _ _ from hp)
  have f : Comparison.fields h (x .index).1 (x .fields) := hf
  obtain ⟨r,exactRead,live,_⟩ := (f p).mp mem
  exact ⟨r,exactRead,live⟩

theorem fourWithoutIndex
    (hf : Comparison.step S h .fields x)
    (hp : Comparison.step S h .planes x) :
    (x .index).1 + 2 = 4 :=
  (Uniform.exactVacuum h ((x .index).1+1)).mp (indexFromFields hf hp)

/-- Even without the index node a nonempty operator sample selects the mirror. -/
theorem mirrorWithoutIndex
    (ho : Comparison.step S h .operators x)
    (hp : Comparison.step S h .planes x) :
    (x .index).2.2 = ground.2 := by
  obtain ⟨_,⟨C,mem⟩,_⟩ := (show PlaneComparison.samples _ _ _ from hp)
  have o : Comparison.operators (x .index).2 (x .operators) := ho
  exact (Corollaries.reflection _).mp ⟨C,(ScalarRecovery.accepts_iff _ _).mp ((o C).mp mem)⟩

theorem scoreTable (hs : Comparison.step S h .scores x) : x .scores = pair := by
  have s : Comparison.scores (x .words) (x .scores) := hs
  funext d
  exact (each_pair d _).mp ((ScoreComparison.first _).mp (s d).2)

/-- Conditional on four neighboring nodes, the *only* missing index
constraint is that the first matrix be the identity. No words hypothesis,
MU hypothesis or assembly hypothesis is needed for this local statement. -/
theorem residualIndex
    (hs : Comparison.step S h .scores x)
    (hf : Comparison.step S h .fields x)
    (ho : Comparison.step S h .operators x)
    (hp : Comparison.step S h .planes x) :
    Comparison.step S h .index x ↔ (x .index).2.1 = 1 := by
  have dim : (x .index).1 = 2 := by
    have := fourWithoutIndex hf hp
    omega
  have snd := mirrorWithoutIndex ho hp
  rw [Comparison.step_iff, Corollaries.index,scoreTable hs]
  change x .index = (2,ground) ↔ _
  constructor
  · intro e
    rw [e]
    rfl
  · intro fst
    exact Prod.ext dim (Prod.ext fst snd)

/-- Replacing index by the one residual equality preserves each run itself. -/
theorem reducedRun (S : Consequence L G) (y : Entries.Pair) :
    Comparison.run S y ↔
      ((∀ h, (y.1 h .index).2.1 = 1 ∧
        ∀ i, i ≠ .index → Comparison.step S h i (y.1 h)) ∧ Assembles y.1 y.2) := by
  constructor
  · rintro ⟨q,a⟩
    exact ⟨fun h => ⟨(residualIndex (q h _) (q h _) (q h _) (q h _)).mp (q h _),
      fun i _ => q h i⟩,a⟩
  · rintro ⟨q,a⟩
    refine ⟨fun h i => ?_,a⟩
    obtain ⟨e,r⟩ := q h
    by_cases k : i = .index
    · subst i
      exact (residualIndex (r _ (by decide)) (r _ (by decide))
        (r _ (by decide)) (r _ (by decide))).mpr e
    · exact r i k

def noWords : Set Node := {i | i ≠ .words}

private def yes : Consequence Unit Unit := ⟨fun _ => True,fun _ _ => True⟩
private theorem yesMU : yes.MU := ⟨((),()),trivial,trivial⟩
private theorem canonical : Comparison.run yes Entries.found :=
  (Comparison.complete yes _).mpr ⟨yesMU,rfl⟩

/-- Restore a canonical first coordinate without touching the assembled law. -/
private def restore (t : Trial) : Trial
  | .words => cube
  | i => t i

private theorem repair (y : Entries.Pair) (q : Scope.retained S noWords y) :
    Comparison.run yes (fun h => restore (y.1 h),y.2) := by
  refine ⟨fun h i => ?_, q.2⟩
  have r := q.1 h
  cases i with
  | words => exact canonical.1 h .words
  | scores =>
    have sc : Comparison.scores (y.1 h .words) (y.1 h .scores) :=
      r .scores (by change Node.scores ≠ .words; decide)
    have base : Comparison.scores cube pair := canonical.1 h .scores
    exact fun d => ⟨(base d).1,(sc d).2⟩
  | index => exact r .index (by change Node.index ≠ .words; decide)
  | fields => exact r .fields (by change Node.fields ≠ .words; decide)
  | operators => exact r .operators (by change Node.operators ≠ .words; decide)
  | planes => exact r .planes (by change Node.planes ≠ .words; decide)

/-- Omitting words always produces one output, even without MU. -/
theorem withoutWords (S : Consequence L G) (z : Candidate) :
    Scope.outputs S noWords z ↔ z = Comparison.positive determinedLaw := by
  constructor
  · rintro ⟨y,q,e⟩
    have fixed := ((Comparison.complete yes _).mp (repair y q)).2
    exact e.trans (congrArg (fun p : Entries.Pair => Comparison.positive p.2) fixed)
  · rintro rfl
    refine ⟨Entries.found,⟨fun h i mem => ?_,canonical.2⟩,rfl⟩
    change i ≠ .words at mem
    cases i with
    | words => exact (mem rfl).elim
    | scores => exact canonical.1 h .scores
    | index => exact canonical.1 h .index
    | fields => exact canonical.1 h .fields
    | operators => exact canonical.1 h .operators
    | planes => exact canonical.1 h .planes

/-- On a fixed system admitting inference, exactly the five later nodes
are necessary for preserving the set of outputs with assembly fixed. -/
theorem minimalOnMU (m : S.MU) (J : Set Node) :
    (∀ z, Scope.outputs S J z ↔ z ∈ physicalModels S) ↔ noWords ⊆ J := by
  have target (z : Candidate) :
      z ∈ physicalModels S ↔ z = Comparison.positive determinedLaw := by
    rw [Comparison.models_iff,Comparison.positive_iff,and_iff_right m]
  constructor
  · intro eq i hi
    by_contra out
    obtain ⟨y,t,a,b,ne⟩ := Scope.twoOutputs S out hi m
    have y' := ((eq _).trans (target _)).mp ⟨y,a,rfl⟩
    have t' := ((eq _).trans (target _)).mp ⟨t,b,rfl⟩
    exact ne 1 (congrArg (fun z : Candidate => z.1 ⟨1,one_pos⟩) (y'.trans t'.symm))
  · intro sub z
    by_cases w : Node.words ∈ J
    · have full : J = Set.univ := Set.eq_univ_of_forall fun i => by
        by_cases e : i = .words
        · exact e.symm ▸ w
        · exact sub e
      rw [full,Scope.outputs_full]
    · have only : J = noWords := Set.Subset.antisymm
        (fun _ h e => w (e ▸ h)) sub
      rw [only,withoutWords,target]

/-- The last three predicates, without constraints on words, scores or index. -/
def tailThree (S : Consequence L G) (h : ℝ) (x : Trial) : Prop :=
  Comparison.step S h .fields x ∧ Comparison.step S h .operators x ∧
    Comparison.step S h .planes x

private def normalizeTrial (t : Trial) : Trial
  | .words => cube
  | .scores => pair
  | .index => (2,ground)
  | i => t i

set_option maxHeartbeats 600000 in
theorem tailThree_iff (S : Consequence L G) (h : ℝ) (x : Trial) :
    tailThree S h x ↔
      (x .index).1 = 2 ∧ (x .index).2.2 = ground.2 ∧
      x .fields = values h .fields ∧ x .operators = values h .operators ∧
      x .planes = values h .planes := by
  have same (dim : (x .index).1 = 2) (mir : (x .index).2.2 = ground.2) :
      tailThree S h x ↔ tailThree yes h (normalizeTrial x) := by
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · change Comparison.fields h (x .index).1 (x .fields) ↔ Comparison.fields h 2 (x .fields)
      rw [dim]
    · change Comparison.operators (x .index).2 (x .operators) ↔
        Comparison.operators ground (x .operators)
      unfold Comparison.operators ScalarRecovery.accepts
      rw [mir]
  constructor
  · rintro ⟨f,o,p⟩
    have dim : (x .index).1 = 2 := by
      have := fourWithoutIndex f p
      omega
    have mir := mirrorWithoutIndex o p
    obtain ⟨a,b,c⟩ := (same dim mir).mp ⟨f,o,p⟩
    let t : ℝ → Trial := fun _ => normalizeTrial x
    have ok : ∀ i, Comparison.step yes h i (t h) := by
      intro i
      cases i with
      | words => exact canonical.1 h .words
      | scores => exact canonical.1 h .scores
      | index => exact canonical.1 h .index
      | fields => exact a
      | operators => exact b
      | planes => exact c
    have e : t h = values h := by
      funext i
      have q := (Corollaries.rest (source yes) h (t h)).mp
        (fun j _ => (Comparison.step_iff _ _ _ _).mp (ok j))
      cases i with
      | fields => exact q.2.2 .fields (by decide)
      | operators => exact q.2.2 .operators (by decide)
      | planes => exact q.2.2 .planes (by decide)
      | _ => rfl
    exact ⟨dim,mir,congrFun e .fields,congrFun e .operators,congrFun e .planes⟩
  · rintro ⟨dim,mir,f,o,p⟩
    have e : normalizeTrial x = values h := by
      funext i
      cases i with
      | fields => exact f
      | operators => exact o
      | planes => exact p
      | _ => rfl
    rw [same dim mir,e]
    exact ⟨canonical.1 h .fields,canonical.1 h .operators,canonical.1 h .planes⟩

/-- The first matrix is the only free component of the assembled output. -/
def variant (A : ℝ → Mat) : AllScales :=
  (fun h => { atScale h with pair := (A h,ground.2) }, fun _ => resolved)

def lastThree : Set Node := {i | 4 ≤ number i}

private def trialWith (A : ℝ → Mat) (h : ℝ) : Trial
  | .index => (2,(A h,ground.2))
  | i => values h i

set_option maxHeartbeats 800000 in
theorem lastThreeOutputs (S : Consequence L G) (z : Candidate) :
    Scope.outputs S lastThree z ↔ ∃ A : ℝ → Mat, z = Comparison.positive (variant A) := by
  constructor
  · rintro ⟨⟨t,l⟩,⟨q,a⟩,rfl⟩
    change ∀ h, ∀ i ∈ lastThree, Comparison.step S h i (t h) at q
    change Assembles t l at a
    let A : ℝ → Mat := fun h => (t h .index).2.1
    suffices e : l = variant A from ⟨A,congrArg Comparison.positive e⟩
    have eq (h : ℝ) : (l.1 h,l.2 h) = ((variant A).1 h,(variant A).2 h) := by
      obtain ⟨d,m,f,o,p⟩ := (tailThree_iff S h (t h)).mp
        ⟨q h .fields (by change 4 ≤ number .fields; decide),
          q h .operators (by change 4 ≤ number .operators; decide),
          q h .planes (by change 4 ≤ number .planes; decide)⟩
      have ix : t h .index = (2,(A h,ground.2)) := Prod.ext d (Prod.ext rfl m)
      have shape := (a h).1
      change l.1 h = Equilibrium.Law.mk ((t h .index).1 + 3) (t h .index).2 (t h .operators)
        (t h .planes).1 (t h .planes).2 (t h .fields) (l.1 h).report at shape
      rw [ix,f,o,p] at shape
      have info := (a h).2
      rw [p] at info
      let adjusted := { atScale h with report := (l.1 h).report }
      have fit := (builds_iff h (adjusted,l.2 h)).mp ⟨rfl,info⟩
      have rep : (l.1 h).report = Equilibrium.answer :=
        congrArg (fun v : Equilibrium.Law × Profile => v.1.report) fit
      rw [rep] at shape
      have pr := congrArg Prod.snd fit
      exact Prod.ext shape pr
    exact Prod.ext (funext fun h => congrArg Prod.fst (eq h)) (funext fun h => congrArg Prod.snd (eq h))
  · rintro ⟨A,rfl⟩
    refine ⟨(trialWith A,variant A),⟨fun h i hi => ?_,fun h => ?_⟩,rfl⟩
    · have t := (tailThree_iff S h (trialWith A h)).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
      change 4 ≤ number i at hi
      cases i with
      | fields => exact t.1
      | operators => exact t.2.1
      | planes => exact t.2.2
      | _ => contradiction
    · exact ⟨rfl,((builds_iff h (atScale h,resolved)).mpr rfl).2⟩

private def adjustedScores (a : Mat) : Pairs
  | 2 => (a,ground.2)
  | d => pair d

private def changeScores (P : Pairs) (x : Trial) : Trial
  | .scores => P
  | i => x i

/-- The same characterization holds on MU systems even when we retain
words and either the scores step or the index step. -/
theorem missingLink (m : S.MU) (J : Set Node) (sub : lastThree ⊆ J)
    (out : Node.index ∉ J ∨ Node.scores ∉ J) (z : Candidate) :
    Scope.outputs S J z ↔ ∃ A : ℝ → Mat, z = Comparison.positive (variant A) := by
  constructor
  · rintro ⟨y,⟨q,a⟩,e⟩
    exact (lastThreeOutputs S z).mp ⟨y,⟨fun h i hi => q h i (sub hi),a⟩,e⟩
  · rintro ⟨A,rfl⟩
    have full : Comparison.run S Entries.found := (Comparison.complete S _).mpr ⟨m,rfl⟩
    have build : Assembles (trialWith A) (variant A) :=
      fun h => ⟨rfl,((builds_iff h (atScale h,resolved)).mpr rfl).2⟩
    have tail (h : ℝ) : tailThree S h (trialWith A h) :=
      (tailThree_iff S h _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
    rcases out with ix | sc
    · refine ⟨(trialWith A,variant A),⟨fun h i hi => ?_,build⟩,rfl⟩
      cases i with
      | words => exact full.1 h .words
      | scores => exact full.1 h .scores
      | index => exact (ix hi).elim
      | fields => exact (tail h).1
      | operators => exact (tail h).2.1
      | planes => exact (tail h).2.2
    · let t (h : ℝ) := changeScores (adjustedScores (A h)) (trialWith A h)
      refine ⟨(t,variant A),⟨fun h i hi => ?_,build⟩,rfl⟩
      cases i with
      | words => exact full.1 h .words
      | scores => exact (sc hi).elim
      | index =>
        rw [Comparison.step_iff,Corollaries.index]
        rfl
      | fields => exact (tail h).1
      | operators => exact (tail h).2.1
      | planes => exact (tail h).2.2

open ScoreComparison in
/-- The score pair survives arbitrary postprocessing in firstWith.
Anticommutation need not survive. Here every edge carries sign +1. -/
theorem constantReturns :
    ∃ B : Lift (0+3), Comparison.Exact (fun _ => True)
      (recordWith (d := 0) (fun _ => ())) B ∧ ¬ anti (d := 0) B := by
  let B : Lift (0+3) := ⟨fun _ _ => 1, fun _ _ => rfl, fun _ _ => one_mul _⟩
  refine ⟨B,?_,?_⟩
  · rw [exactWith_iff]
    exact fun _ _ _ => rfl
  · intro h
    have bad := h (fun _ => false) 0 1 (by decide)
    norm_num [path,B] at bad

open ThermalGauge in
/-- A common unitary symmetry of every five-mode correlation matrix can
fail the determinant-one restriction. The witness is minus the identity. -/
theorem extraSymmetry : ∃ u : U 5, ∀ C : Gauge.Five, u ∈ stabilizer C ∧ u ∉ special C := by
  let u : U 5 := ⟨-1, Matrix.mem_unitaryGroup_iff.mpr (by simp)⟩
  refine ⟨u, fun C => ⟨?_, ?_⟩⟩
  · change (-1 : Gauge.Five) * C = C * (-1)
    simp
  · intro e
    rw [special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val] at e
    have bad : (-1 : Gauge.Five).det = 1 := e.2
    rw [Matrix.det_neg,Matrix.det_one,Fintype.card_fin] at bad
    norm_num at bad

end Physics.CascadeReview

#print axioms Physics.CascadeReview.reducedRun
#print axioms Physics.CascadeReview.withoutWords
#print axioms Physics.CascadeReview.minimalOnMU

#print axioms Physics.CascadeReview.extraSymmetry
#print axioms Physics.CascadeReview.lastThreeOutputs
#print axioms Physics.CascadeReview.missingLink
#print axioms Physics.CascadeReview.constantReturns
