import Cascade

/-!
# Normalization in the public model equations

Keep Palomar's pair-dependent boosts. With the mirror fixed, skewness
forces the first matrix to be c times the identity, and the commutator
scales the planes by c². Conversely, every real c works for these plane
equations with an eligible massive covariance.

`public_iff` keeps the other public equations and replaces the score
condition with MU and a single unit entry. `normalization_iff` varies
the allowed values of this entry while keeping exact coverage.
-/

noncomputable section
namespace Physics.BoostReview
open Single
open Palomar.Planar (skew boost sign)
open FieldTheory.Foundation (euclidean)
open scoped Matrix

private theorem polarizedEntry (p : Mat × Mat) (m : p.2 = ground.2) (i j : Ix) :
    polarized p (axis i) (axis j) = sg i * U (p.1 *ᵥ U (axis j)) i := by
  rw [← q_axis, q_sym, ← signed_chart]
  unfold polarized
  rw [m,Uinv,show ground.1 = (1:Mat) from rfl,Matrix.one_mulVec]

private theorem sg_ne (i : Ix) : sg i ≠ 0 := by
  by_cases h : i = 0 <;> simp [sg,mark,FieldTheory.RealForm.sign,h]

private theorem signShape (p : Mat × Mat) (h : ∀ k, skew (boost p k)) :
    ∃ c : ℝ, ∀ i j, polarized p (axis i) (axis j) = sg i * (c * axis j i) := by
  change ∀ k, skew (boostMatrix p k) at h
  refine ⟨-polarized p (axis 0) (axis 0),?_⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [sg,mark,FieldTheory.RealForm.sign,axis]
    | succ k =>
      have a := h k k.succ k.succ
      simp [sign,boostMatrix,fromSeed,space,axis] at a
      simp [axis,a,Ne.symm (Fin.succ_ne_zero k)]
  | succ k =>
    have n := Ne.symm (Fin.succ_ne_zero k)
    induction j using Fin.cases with
    | zero =>
      have a := h k 0 0
      simp [sign,boostMatrix,fromSeed,space,axis,n] at a
      simp [axis,a]
    | succ l =>
      have a := h k 0 l.succ
      by_cases e : l = k
      · subst l
        simp [sign,boostMatrix,fromSeed,space,axis,n] at a
        simp [sg,mark,FieldTheory.RealForm.sign,axis]
        linarith
      · simp [sign,boostMatrix,fromSeed,space,axis,e,n] at a
        simp [axis,Ne.symm e,a]

private theorem scalarU (c : ℝ) (x : Vec) : U (c • x) = c • U x := by
  funext i
  simp [U,Single.d,Single.e,Single.S,← Finset.mul_sum]
  split_ifs <;> ring

private theorem row (M : Mat) (i j : Ix) : (M *ᵥ U (axis j)) i = U (M i) j := by
  change euclidean (m:=2) (M i) (U (axis j)) = _
  rw [← adj]
  simp [euclidean,axis,mul_ite]

/-- Fix the score mirror and require all four boosts to obey the
challenge's skew condition. This recovers the first matrix up to scale. -/
theorem firstMatrix (p : Mat × Mat) (m : p.2 = ground.2)
    (h : ∀ k, skew (boost p k)) : ∃ c : ℝ, p.1 = c • (1:Mat) := by
  obtain ⟨c,hc⟩ := signShape p h
  have each (j : Ix) : p.1 *ᵥ U (axis j) = (c • (1:Mat)) *ᵥ U (axis j) := by
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,← scalarU]
    apply Uinv.injective
    rw [Uinv]
    funext i
    have e := hc i j
    rw [polarizedEntry p m] at e
    exact mul_left_cancel₀ (sg_ne i) e
  refine ⟨c,?_⟩
  ext i j
  have e : U (p.1 i) = U ((c • (1:Mat)) i) := by
    funext k
    rw [← row,← row,each]
  exact congrFun (Uinv.injective e) j

private theorem boostScale (p : Mat × Mat) (m : p.2 = ground.2) (c : ℝ)
    (e : p.1 = c • (1:Mat)) (k : J) : boost p k = c • boostMatrix ground k := by
  have line (u v : Vec) : polarized p u v = c * polarized ground u v := by
    unfold polarized
    rw [e,m,Matrix.smul_mulVec,show ground.1 = (1:Mat) from rfl]
    simp only [euclidean,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change boostMatrix p k = _
  ext i j
  simp only [boostMatrix,fromSeed,line,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem turn (p : Mat × Mat) (m : p.2 = ground.2) (c : ℝ)
    (e : p.1 = c • (1:Mat)) (i j : J) :
    Palomar.Planar.commutator (boost p i) (boost p j) = (c^2) • standard i j := by
  rw [Palomar.Planar.commutator,boostScale p m c e,boostScale p m c e,← boostBracket,rotations]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two,smul_sub]

theorem planeScale (p : Mat × Mat) (m : p.2 = ground.2) (C : Cov) (R : Planes)
    (r : Palomar.Planar.planes p C R) :
    ∃ c : ℝ, p.1 = c • (1:Mat) ∧ R = (c^2) • standard := by
  obtain ⟨c,e⟩ := firstMatrix p m (fun k => (r.1 k).1)
  exact ⟨c,e,funext fun i => funext fun j => (r.2 i j).1.symm.trans (turn p m c e i j)⟩

private theorem scaledL (c : ℝ) (x y : Vec) : c • Single.L 1 x y = Single.L c x y := by
  ext i j
  simp [Single.L]

theorem realizeScale (p : Mat × Mat) (m : p.2 = ground.2) (C : Cov)
    (hC : C ∈ Observables.massiveCovariances 5) (c : ℝ) (e : p.1 = c • (1:Mat)) :
    Palomar.Planar.planes p C ((c^2) • standard) := by
  have ok (a : ℝ) (u v : Vec) : Palomar.Planar.realizes C (Single.L a u v) :=
    (Palomar.Planar.realizes_stock C (X := Z a u v) rfl).mpr (measuredZ C hC a u v)
  constructor
  · intro k
    rw [boostScale p m c e,boostMatrix,from_ground,scaledL]
    exact ok _ _ _
  · intro i j
    refine ⟨turn p m c e i j,?_⟩
    change Palomar.Planar.realizes C ((c^2) • Single.L 1 (space i) (space j))
    rw [scaledL]
    exact ok _ _ _

/-- With the original boost equation and the standard rotation output,
the ambiguity reduces to precisely the two signs of the identity. -/
theorem standardPlanes (p : Mat × Mat) (m : p.2 = ground.2) (C : Cov)
    (hC : C ∈ Observables.massiveCovariances 5) :
    Palomar.Planar.planes p C standard ↔ p.1 = 1 ∨ p.1 = -1 := by
  constructor
  · intro r
    obtain ⟨c,e,f⟩ := planeScale p m C standard r
    have k := congrArg (fun R : Planes => R 0 1 (Fin.succ 0) (Fin.succ 1)) f
    change standard 0 1 (Fin.succ 0) (Fin.succ 1) =
      c^2 * standard 0 1 (Fin.succ 0) (Fin.succ 1) at k
    rw [standardEntry] at k
    norm_num at k
    have d : c = 1 ∨ c = -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      nlinarith
    rcases d with rfl | rfl <;> simp [e]
  · rintro (e|e)
    · simpa using realizeScale p m C hC 1 (by simpa using e)
    · simpa using realizeScale p m C hC (-1) (by simpa using e)

section PublicChallenge
universe u v
variable {L : Type u} {G : Type v}

/-- The surviving scalar measurement, the native patch test and the last
three requirements of the public relations. No word or score conditions. -/
def relationsWith (N : ℝ → Prop) (H : ℝ) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Palomar.Geometry) : Prop :=
  (∃ d, n = d + 3 ∧ Palomar.Native.accepts H d g.patch) ∧
  N (p.1 0 0) ∧ (Palomar.Planar.mirror p ∧ Palomar.Scalar.accepts C) ∧
  Palomar.Planar.measured H C g.coefficient ∧ Palomar.Planar.planes p C g.planes

abbrev coreRelations := relationsWith (· = 1)

private theorem nativeDim {H : ℝ} {d : ℕ} {v : Palomar.Patch}
    (a : Palomar.Native.accepts H d v) : d = 2 :=
  (RealContinuation.uniqueVacuum H d).mp ((Palomar.Native.unique_stock H d).mp a.1)

theorem relations_iff (S : Palomar.Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Palomar.Geometry) :
    Palomar.relations S H n p C g ↔ S.MU ∧ coreRelations H n p C g := by
  constructor
  · rintro ⟨⟨d,en,v,q,score,eq⟩,rest⟩
    obtain rfl := nativeDim v
    obtain ⟨mu,e⟩ := (scored S.stock 2 q).mp ((Palomar.matchesScores_stock S 2 q).mp score)
    have ep : p = ground := (eq_of_heq eq).symm.trans e
    exact ⟨mu,⟨2,en,v⟩,by rw [ep]; rfl,rest⟩
  · rintro ⟨mu,⟨d,en,v⟩,a,mc,meas,pl⟩
    obtain rfl := nativeDim v
    have m : p.2 = ground.2 :=
      (Corollaries.reflection p).mp ⟨C,mc.1,(Palomar.Scalar.accepts_stock C).mp mc.2⟩
    obtain ⟨c,e⟩ := firstMatrix p m fun k => (pl.1 k).1
    rw [e] at a
    have one : c = 1 := by simpa using a
    have p0 : p = ground := Prod.ext (by rw [e,one,one_smul]; rfl) m
    refine ⟨⟨2,en,v,p,(Palomar.matchesScores_stock S 2 p).mpr ?_,HEq.rfl⟩,mc,meas,pl⟩
    exact (scored S.stock 2 p).mpr ⟨mu,p0⟩

/-- Keep the public equations for dynamics, observations and equilibrium. -/
def geometryWith (N : ℝ → Prop) (H : ℝ) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Palomar.Geometry)
    (r : Palomar.ReportFor Palomar.fieldAlgebra) (a : Palomar.ProfileFor Palomar.fieldAlgebra) : Prop :=
  relationsWith N H n p C g ∧ Palomar.fits (Palomar.normal H) r.1 ∧
    Palomar.ExtendsFor Palomar.fieldAlgebra Palomar.field r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (Palomar.field u * star (Palomar.field u))

abbrev coreGeometry := geometryWith (· = 1)

def modelsWith (N : ℝ → Prop) : Set Palomar.Candidate :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometryWith N h.val n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometryWith N h.val n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

abbrev coreModels := modelsWith (· = 1)

theorem geometry_iff (S : Palomar.Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Palomar.Geometry) (r : Palomar.ReportFor Palomar.fieldAlgebra)
    (a : Palomar.ProfileFor Palomar.fieldAlgebra) :
    Palomar.geometricFor Palomar.fieldAlgebra Palomar.field S H n p C g r a ↔
    S.MU ∧ coreGeometry H n p C g r a := by
  unfold Palomar.geometricFor coreGeometry geometryWith
  rw [relations_iff,and_assoc]

/-- Exact equivalence for the original candidate type, with no relabelling.
The public class is obtained by gating a system-independent class on MU. -/
theorem public_iff (S : Palomar.Consequence L G) (z : Palomar.Candidate) :
    z ∈ Palomar.physicalModels S ↔ S.MU ∧ z ∈ coreModels := by
  constructor
  · rintro ⟨live,cover⟩
    obtain ⟨n,p,C,g,r,a,h⟩ := live ⟨1,one_pos⟩
    have m := ((geometry_iff S 1 n p C g r a).mp h).1
    refine ⟨m,fun b => ?_,fun b i q D f t y => ?_⟩
    · obtain ⟨i,q,D,f,t,y,u⟩ := live b
      exact ⟨i,q,D,f,t,y,((geometry_iff S _ _ _ _ _ _ _).mp u).2⟩
    · exact ((geometry_iff S _ _ _ _ _ _ _).trans (and_iff_right m)).symm.trans
        (cover b i q D f t y)
  · rintro ⟨m,live,cover⟩
    refine ⟨fun b => ?_,fun b i q D f t y => ?_⟩
    · obtain ⟨i,q,D,f,t,y,u⟩ := live b
      exact ⟨i,q,D,f,t,y,(geometry_iff S _ _ _ _ _ _ _).mpr ⟨m,u⟩⟩
    · exact ((geometry_iff S _ _ _ _ _ _ _).trans (and_iff_right m)).trans
        (cover b i q D f t y)

/-- Uniqueness for the reduced class follows as a corollary of the
branch's oneLaw theorem. The equivalence above does not need oneLaw. -/
theorem uniqueCore : ∃! z, z ∈ coreModels := by
  let S : Palomar.Consequence Unit Unit := ⟨fun _ => True,fun _ _ => True⟩
  have m : S.MU := ⟨((),()),trivial,trivial⟩
  obtain ⟨z,h,_⟩ := Cascade.oneLaw.{0,0}
  have f (t : Palomar.Candidate) : t ∈ coreModels ↔ t = z := by
    have eq := h Unit Unit S t
    exact ((public_iff S t).trans (and_iff_right m)).symm.trans
      (eq.trans (and_iff_right ⟨(),(),trivial,trivial⟩))
  exact ⟨z,(f z).mpr rfl,fun t ht => (f t).mp ht⟩

section Normalization
variable {N : ℝ → Prop} {H : ℝ} {n : ℕ} {p : Mat × Mat} {C : Cov}
  {g : Palomar.Geometry} {r : Palomar.ReportFor Palomar.fieldAlgebra}
  {a : Palomar.ProfileFor Palomar.fieldAlgebra} {z : Palomar.Candidate}

def scaledPair (c : ℝ) : Mat × Mat := (c • 1,ground.2)
def scaledPlanes (c : ℝ) : Planes := c^2 • standard
def scaledGeometry (c : ℝ) (g : Palomar.Geometry) : Palomar.Geometry :=
  {g with planes := scaledPlanes c}

private theorem shape (u : geometryWith N H n p C g r a) :
    ∃ c, N c ∧ p = scaledPair c ∧ g.planes = scaledPlanes c := by
  have m : p.2 = ground.2 := (Corollaries.reflection p).mp
    ⟨C,u.1.2.2.1.1,(Palomar.Scalar.accepts_stock C).mp u.1.2.2.1.2⟩
  obtain ⟨c,e,f⟩ := planeScale p m C _ u.1.2.2.2.2
  have k := u.1.2.1
  rw [e] at k
  exact ⟨c,by simpa using k,Prod.ext e m,f⟩

private theorem changeRow (u : geometryWith N H n p C g r a)
    {M : ℝ → Prop} {d : ℝ} (md : M d) :
    geometryWith M H n (scaledPair d) C (scaledGeometry d g) r a := by
  obtain ⟨_,_,e,_⟩ := shape u
  have mir : Palomar.Planar.mirror ground := by
    have h := u.1.2.2.1.1
    rw [e] at h
    exact h
  have ac := u.1.2.2.1.2
  let b : Cal := ⟨1,one_pos⟩
  have hy : ScalarTest ground C := ⟨mir,(Palomar.Scalar.accepts_stock C).mp ac⟩
  have hm := (family_iff b C).mp ((scalar_iff b C).mp hy)
  exact ⟨⟨u.1.1,by simpa [scaledPair] using md,⟨mir,ac⟩,u.1.2.2.2.1,
    realizeScale (scaledPair d) rfl C hm d rfl⟩,u.2⟩

/-- Exact coverage includes the pair in the output. Every admissible
normalization must therefore have the same value on every row. -/
theorem oneScalar (hz : z ∈ modelsWith N) : ∃! c, N c := by
  let b : Cal := ⟨1,one_pos⟩
  obtain ⟨i,q,D,f,t,y,h⟩ := hz.1 b
  obtain ⟨c,nc,_,_⟩ := shape h
  have forced (d : ℝ) (hd : N d) : d = (z.1 b).pair.1 0 0 := by
    have e := ((hz.2 b _ _ _ _ _ _).mp (changeRow h hd)).1.2.1
    rw [← e]
    simp [scaledPair]
  exact ⟨c,nc,fun d hd => (forced d hd).trans (forced c nc).symm⟩

def retag (d : ℝ) (z : Palomar.Candidate) : Palomar.Candidate :=
  (fun h => {z.1 h with pair := scaledPair d, planes := scaledPlanes d},z.2)

private theorem rowShape {c : ℝ} (nonly : ∀ x, N x ↔ x = c)
    (hz : z ∈ modelsWith N) (b : Cal) :
    (z.1 b).pair = scaledPair c ∧ (z.1 b).planes = scaledPlanes c := by
  obtain ⟨i,q,D,f,t,y,h⟩ := hz.1 b
  obtain ⟨x,nx,ep,er⟩ := shape h
  have v := ((hz.2 b _ _ _ _ _ _).mp h).1
  rw [(nonly x).mp nx] at ep er
  exact ⟨v.2.1.symm.trans ep,v.2.2.2.2.1.symm.trans er⟩

private theorem transport {M : ℝ → Prop} {c d : ℝ}
    (hn : ∀ x, N x ↔ x = c) (hm : ∀ x, M x ↔ x = d)
    (hz : z ∈ modelsWith N) : retag d z ∈ modelsWith M := by
  have nc := (hn c).mpr rfl
  have md := (hm d).mpr rfl
  constructor
  · intro b
    obtain ⟨i,q,D,f,t,y,h⟩ := hz.1 b
    exact ⟨_,_,_,_,_,_,changeRow h md⟩
  · intro b i q D f t y
    obtain ⟨ep,er⟩ := rowShape hn hz b
    constructor
    · intro u
      obtain ⟨x,hx,e,fr⟩ := shape u
      rw [(hm x).mp hx] at e fr
      obtain ⟨⟨a1,_,a3,a4,_,a6,a7⟩,a8⟩ :=
        (hz.2 b _ _ _ _ _ _).mp (changeRow u nc)
      exact ⟨⟨a1,e,a3,a4,fr,a6,a7⟩,a8⟩
    · rintro ⟨⟨a1,e,a3,a4,fr,a6,a7⟩,a8⟩
      have old := (hz.2 b i (scaledPair c) D (scaledGeometry c f) t y).mpr
        ⟨⟨a1,ep.symm,a3,a4,er.symm,a6,a7⟩,a8⟩
      have v := changeRow old md
      have fEq : scaledGeometry d (scaledGeometry c f) = f := by
        change f.planes = scaledPlanes d at fr
        simp [scaledGeometry,← fr]
      rw [fEq] at v
      rw [e]
      exact v

private theorem restoreTag {c : ℝ} (hn : ∀ x, N x ↔ x = c) (hz : z ∈ modelsWith N)
    (d : ℝ) : retag c (retag d z) = z := by
  refine Prod.ext (funext fun h => ?_) rfl
  obtain ⟨a,b⟩ := rowShape hn hz h
  simp [retag,← a,← b]

/-- For any fixed admissible set of scalar normalizations, existence of a
unique model with exact coverage is equivalent to admitting one scalar value. -/
theorem normalization_iff (N : ℝ → Prop) :
    (∃! z, z ∈ modelsWith N) ↔ ∃! c, N c := by
  constructor
  · exact fun ⟨_,h,_⟩ => oneScalar h
  · rintro ⟨c,hc,unique⟩
    have n (x : ℝ) : N x ↔ x = c := ⟨unique x,fun e => e.symm ▸ hc⟩
    have one (x : ℝ) : (fun y => y = (1:ℝ)) x ↔ x = 1 := Iff.rfl
    obtain ⟨z,hz,uniq⟩ := uniqueCore
    refine ⟨retag c z,transport one n hz,fun w hw => ?_⟩
    have e := uniq _ (transport n one hw)
    exact (restoreTag n hw 1).symm.trans (congrArg (retag c) e)

/-- Dropping normalization completely leaves no exact coverage. -/
theorem noNormalization (z : Palomar.Candidate) :
    z ∉ modelsWith (fun _ => True) := by
  intro h
  obtain ⟨_,_,u⟩ := oneScalar h
  exact zero_ne_one ((u 0 trivial).trans (u 1 trivial).symm)

end Normalization

end PublicChallenge

end Physics.BoostReview

#print axioms Physics.BoostReview.standardPlanes
#print axioms Physics.BoostReview.planeScale
#print axioms Physics.BoostReview.realizeScale

#print axioms Physics.BoostReview.public_iff
#print axioms Physics.BoostReview.uniqueCore
#print axioms Physics.BoostReview.normalization_iff
#print axioms Physics.BoostReview.noNormalization
