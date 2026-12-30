import Init

/-!
Door 6. Independent algebraic statements. All vector groups use the additive
group interface from Init, including ordinary integer multiples.
-/
namespace Door6
open Lean.Grind (IntModule)

namespace Kramers

/-- Only the properties of the scalar field used in the proof.
The final condition rules out a scalar of norm -1. -/
class Scalars (K : Type) [Zero K] [OfNat K 1] [Add K] [Mul K] where
  bar : K → K
  comm : ∀ a b : K, a * b = b * a
  opposite : ∀ a : K, ∃ b : K, b + a = 0
  invert : ∀ a : K, a ≠ 0 → ∃ b : K, b * a = 1
  anisotropic : ∀ a : K, 1 + bar a * a ≠ 0

export Scalars (bar)

class Action (K V : Type) [Zero K] [OfNat K 1] [Add K] [Mul K]
    [IntModule V] [SMul K V] where
  zeroAct : ∀ x : V, (0 : K) • x = 0
  oneAct : ∀ x : V, (1 : K) • x = x
  sumAct : ∀ (a b : K) (x : V), (a + b) • x = a • x + b • x
  prodAct : ∀ (a b : K) (x : V), (a * b) • x = a • (b • x)
  actSum : ∀ (a : K) (x y : V), a • (x + y) = a • x + a • y

export Action (zeroAct oneAct sumAct prodAct actSum)

variable {K V : Type} [Zero K] [OfNat K 1] [Add K] [Mul K]
  [Scalars K] [IntModule V] [SMul K V] [Action K V]

omit [Scalars K] in
theorem actZero (a : K) : a • (0 : V) = 0 := by
  have := actSum a (0 : V) 0
  have e : (0 : V) + 0 = 0 := by grind
  rw [e] at this
  grind

omit [Scalars K] in
theorem actNeg (a : K) (x : V) : a • (-x) = -(a • x) := by
  have h := actSum a x (-x)
  rw [show x + -x = 0 by grind, actZero] at h
  grind

/-- A subspace with the usual closure conditions. -/
structure Flat (K V : Type) [IntModule V] [SMul K V] where
  mem : V → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x + y)
  neg : ∀ {x}, mem x → mem (-x)
  scale : ∀ (a : K) {x}, mem x → mem (a • x)

namespace Flat

def sub (S T : Flat K V) : Prop := ∀ ⦃x⦄, S.mem x → T.mem x

omit [Zero K] [OfNat K 1] [Add K] [Mul K] [Scalars K] [Action K V] in
theorem eqOf (S T : Flat K V) (h : S.sub T) (k : T.sub S) : S = T := by
  cases S
  cases T
  unfold sub at h k
  congr
  funext x
  exact propext ⟨fun hx => h hx, fun hx => k hx⟩

omit [Scalars K] in
def origin (K V : Type) [Zero K] [OfNat K 1] [Add K] [Mul K]
    [IntModule V] [SMul K V] [Action K V] : Flat K V where
  mem x := x = 0
  zero := rfl
  add := by intros; grind
  neg := by intros; grind
  scale := by intro a x h; rw [h, actZero]

def extend (S : Flat K V) (x : V) : Flat K V where
  mem y := ∃ a : K, ∃ u, S.mem u ∧ y = a • x + u
  zero := ⟨0, 0, S.zero, by rw [zeroAct]; grind⟩
  add := by
    rintro _ _ ⟨a,u,hu,rfl⟩ ⟨b,v,hv,rfl⟩
    exact ⟨a + b, u + v, S.add hu hv, by rw [sumAct]; grind⟩
  neg := by
    rintro _ ⟨a,u,hu,rfl⟩
    obtain ⟨c,hc⟩ : ∃ c : K, c • x = -(a • x) := by
      obtain ⟨b,hb⟩ := Scalars.opposite a
      have e := sumAct b a x
      rw [hb, zeroAct] at e
      exact ⟨b, by grind⟩
    exact ⟨c, -u, S.neg hu, by rw [hc]; grind⟩
  scale := by
    rintro b _ ⟨a,u,hu,rfl⟩
    exact ⟨b*a, b • u, S.scale b hu, by rw [actSum, prodAct]⟩

theorem base (S : Flat K V) (x : V) : S.sub (S.extend x) :=
  fun {u} hu => ⟨0, u, hu, by rw [zeroAct]; grind⟩

theorem tip (S : Flat K V) (x : V) : (S.extend x).mem x :=
  ⟨1, 0, S.zero, by rw [oneAct]; grind⟩

theorem least {S T : Flat K V} {x : V} (s : S.sub T) (xT : T.mem x) :
    (S.extend x).sub T := by
  rintro _ ⟨a,u,hu,rfl⟩
  exact T.add (T.scale a xT) (s hu)

theorem unscale (S : Flat K V) {x : V} {a : K} (ha : a ≠ 0)
    (h : S.mem (a • x)) : S.mem x := by
  obtain ⟨b,hb⟩ := Scalars.invert a ha
  have k := S.scale b h
  rw [← prodAct, hb, oneAct] at k
  exact k

theorem exchange {S : Flat K V} {x y : V} (hx : ¬S.mem x)
    (h : (S.extend y).mem x) : (S.extend x).mem y := by
  obtain ⟨a,u,hu,e⟩ := h
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zeroAct] at e
    exact hx ((show u = x by grind) ▸ hu)
  apply (S.extend x).unscale ha
  rw [show a • y = x + -u by grind]
  exact (S.extend x).add (S.tip x) (S.base x (S.neg hu))

theorem swap (S : Flat K V) (x y : V) :
    (S.extend x).extend y = (S.extend y).extend x := by
  have le (v w : V) : ((S.extend v).extend w).sub ((S.extend w).extend v) :=
    least (least (fun _ h => (S.extend w).base v (S.base w h)) ((S.extend w).tip v))
      ((S.extend w).base v (S.tip w))
  exact eqOf _ _ (le x y) (le y x)

/-- A basis extension of length n, one independent vector at a time. -/
inductive Steps : Flat K V → Flat K V → Nat → Prop
  | done (S) : Steps S S 0
  | add {S T : Flat K V} {x : V} {n : Nat} :
      ¬ S.mem x → Steps (S.extend x) T n → Steps S T (n+1)

def Dim (E : Flat K V) (n : Nat) := Steps (origin K V) E n

theorem Steps.subset {S T : Flat K V} {n : Nat} (s : Steps S T n) : S.sub T := by
  induction s with
  | done => exact fun _ h => h
  | @add S T x n _ _ ih => exact fun _ h => ih (S.base x h)

/-- Exchange an arbitrary new vector into the first basis slot. -/
theorem Steps.cut {S T : Flat K V} {n : Nat} (s : Steps S T n) {x : V}
    (hx : ¬S.mem x) (hT : T.mem x) :
    ∃ m, n = m + 1 ∧ Steps (S.extend x) T m := by
  induction s with
  | done => exact False.elim (hx hT)
  | @add S T y n hy rest ih =>
    by_cases p : (S.extend y).mem x
    · have e := eqOf _ _ (least (S.base y) p) (least (S.base x) (exchange hx p))
      exact ⟨n, rfl, e.symm ▸ rest⟩
    · obtain ⟨m,hm,tail⟩ := ih p hT
      rw [swap] at tail
      exact ⟨m+1, by omega, .add (fun h => p (exchange hy h)) tail⟩

end Flat

open Flat

theorem dimension_unique {S T : Flat K V} {n m : Nat}
    (s : Steps S T n) (t : Steps S T m) : n = m := by
  induction s generalizing m with
  | done S =>
    cases t with
    | done => rfl
    | @add _ _ x _ hx r => exact False.elim (hx (r.subset (S.tip x)))
  | @add S T x n hx r ih =>
    obtain ⟨k,hk,t'⟩ := t.cut hx (r.subset (S.tip x))
    rw [hk, ih t']

structure Quaternionic (K : Type) {V : Type} [Zero K] [OfNat K 1] [Add K]
    [Mul K] [Scalars K] [IntModule V] [SMul K V] (J : V → V) : Prop where
  add : ∀ x y, J (x+y) = J x + J y
  semi : ∀ (a : K) x, J (a • x) = bar a • J x
  sq : ∀ x, J (J x) = -x

def Stable (S : Flat K V) (J : V → V) := ∀ ⦃x⦄, S.mem x → S.mem (J x)

variable {J : V → V}

theorem stable_zero (q : Quaternionic K J) : Stable (origin K V) J := by
  have e := q.add 0 0
  rw [show (0 : V) + 0 = 0 by grind] at e
  intro x hx
  change x = 0 at hx
  change J x = 0
  rw [hx]
  grind

/-- If Jx is a scalar multiple of x modulo S, applying J again would
force (1 + conjugate(a)*a)x into S. -/
theorem pair_mod (q : Quaternionic K J) {S : Flat K V} (hs : Stable S J)
    {x : V} (hx : ¬ S.mem x) : ¬ (S.extend x).mem (J x) := by
  rintro ⟨a,u,hu,e⟩
  have h := congrArg J e
  rw [q.sq, q.add, q.semi, e, actSum, ← prodAct] at h
  apply hx
  apply S.unscale (Scalars.anisotropic a)
  rw [sumAct, oneAct, show x + (bar a * a) • x = -(bar a • u + J u) by grind]
  exact S.neg (S.add (S.scale _ hu) (hs hu))

def pair (S : Flat K V) (J : V → V) (x : V) := (S.extend x).extend (J x)

theorem stable_pair (q : Quaternionic K J) {S : Flat K V} (hs : Stable S J)
    (x : V) : Stable (pair S J x) J := by
  rintro _ ⟨b,_,⟨a,u,hu,rfl⟩,rfl⟩
  rw [q.add, q.semi, q.sq, q.add, q.semi]
  let P := pair S J x
  have xp : P.mem x := (S.extend x).base _ (S.tip x)
  have jp : P.mem (J x) := (S.extend x).tip _
  have up : P.mem (J u) := (S.extend x).base _ (S.base _ (hs hu))
  exact P.add (P.scale _ (P.neg xp)) (P.add (P.scale _ jp) up)

/-- Linear independence in the zero-relation formulation. -/
theorem independent (q : Quaternionic K J) {x : V} (hx : x ≠ 0)
    {a b : K} (h : a • x + b • J x = 0) : a = 0 ∧ b = 0 := by
  let S := origin K V
  have hb : b = 0 := by
    by_cases k : b = 0
    · exact k
    exfalso
    apply pair_mod q (S := S) (stable_zero q) hx
    apply (S.extend x).unscale k
    rw [show b • J x = -(a • x) by grind]
    exact (S.extend x).neg ((S.extend x).scale _ (S.tip _))
  rw [hb,zeroAct] at h
  by_cases k : a = 0
  · exact ⟨k,hb⟩
  · exact False.elim (hx (S.unscale k (show a • x = 0 by grind)))

theorem even_steps (q : Quaternionic K J) {S E : Flat K V} {n : Nat}
    (s : Steps S E n) (hs : Stable S J) (he : Stable E J) :
    ∃ k : Nat, n = k + k := by
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    cases s with
    | done => exact ⟨0,rfl⟩
    | @add S E x m hx r =>
      have xe := r.subset (S.tip x)
      obtain ⟨d,hd,t⟩ := r.cut (pair_mod q hs hx) (he xe)
      obtain ⟨k,hk⟩ := ih d (by omega) t (stable_pair q hs x)
      exact ⟨k+1, by omega⟩

theorem even_dimension (q : Quaternionic K J) {E : Flat K V} {n : Nat}
    (d : Dim E n) (he : Stable E J) : ∃ k : Nat, n = k + k :=
  even_steps q d (stable_zero q) he

/-- A simultaneous eigenproblem. A single operator uses Unit as the index. -/
structure LinearFamily (K V : Type) (Z : Type) [IntModule V] [SMul K V] where
  U : Z → V → V
  add : ∀ z x y, U z (x+y) = U z x + U z y
  linear : ∀ z (a : K) x, U z (a • x) = a • U z x

namespace LinearFamily
variable {Z : Type} (F : LinearFamily K V Z) (eval : Z → K)

def eig : Flat K V where
  mem x := ∀ z, F.U z x = eval z • x
  zero := by
    intro z
    have e := F.add z 0 0
    rw [show (0 : V) + 0 = 0 by grind] at e
    rw [actZero]
    grind
  add := by intro x y hx hy z; rw [F.add,hx,hy,actSum]
  neg := by
    intro x hx z
    have h := F.add z x (-x)
    have h₀ := F.add z 0 0
    rw [show (0 : V) + 0 = 0 by grind] at h₀
    rw [show x + -x = 0 by grind, hx] at h
    rw [actNeg]
    grind
  scale := by
    intro a x hx z
    rw [F.linear, hx, ← prodAct, ← prodAct, Scalars.comm a]

theorem conjugate_eigen (q : Quaternionic K J)
    (c : ∀ z x, J (F.U z x) = F.U z (J x)) {x : V} (hx : (F.eig eval).mem x) :
    (F.eig (fun z => bar (eval z))).mem (J x) := by
  intro z
  rw [← c, hx z, q.semi]

theorem stable_eig (q : Quaternionic K J)
    (c : ∀ z x, J (F.U z x) = F.U z (J x)) (real : ∀ z, bar (eval z) = eval z) :
    Stable (F.eig eval) J := by
  intro x hx z
  rw [← c, hx z, q.semi, real]

theorem kramers_plane (q : Quaternionic K J)
    (c : ∀ z x, J (F.U z x) = F.U z (J x)) (real : ∀ z, bar (eval z) = eval z)
    {x : V} (hx : (F.eig eval).mem x) (nz : x ≠ 0) :
    let P := pair (origin K V) J x
    Dim P 2 ∧ P.sub (F.eig eval) ∧ Stable P J ∧ ∀ z, Stable P (F.U z) := by
  let P := pair (origin K V) J x
  have b : (origin K V).sub (F.eig eval) := by
    intro y h
    change y = 0 at h
    rw [h]
    exact (F.eig eval).zero
  have le : P.sub (F.eig eval) := least (least b hx) (F.stable_eig eval q c real hx)
  refine ⟨.add nz (.add (pair_mod q (stable_zero q) nz) (.done _)), le,
    stable_pair q (stable_zero q) x, ?_⟩
  intro z y hy
  rw [le hy z]
  exact P.scale _ hy

theorem kramers_parity (q : Quaternionic K J)
    (c : ∀ z x, J (F.U z x) = F.U z (J x)) (real : ∀ z, bar (eval z) = eval z)
    {n : Nat} (d : Dim (F.eig eval) n) : ∃ k : Nat, n = k + k :=
  even_dimension q d (F.stable_eig eval q c real)
end LinearFamily

/-- Both witnesses represent the very same cup form. -/
theorem same_cup {A B : Type} {inner cup : A → A → B} {j k : A → A}
    (sep : ∀ u v, (∀ w, inner u w = inner v w) → u = v)
    (hj : ∀ u v, cup u v = inner (j u) v)
    (hk : ∀ u v, cup u v = inner (k u) v) : j = k := by
  funext u
  exact sep _ _ fun w => (hj u w).symm.trans (hk u w)
end Kramers

/-- Concrete Gaussian rationals. -/
structure Gauss where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace Gauss
open Kramers
instance : Zero Gauss := ⟨⟨0,0⟩⟩
instance : OfNat Gauss 1 := ⟨⟨1,0⟩⟩
instance : Add Gauss := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg Gauss := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul Gauss := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
def i : Gauss := ⟨0,1⟩
def conj (a : Gauss) : Gauss := ⟨a.re,-a.im⟩

theorem ext {a b : Gauss} (r : a.re = b.re) (s : a.im = b.im) : a = b := by
  cases a; cases b; congr

theorem sq_nonneg (a : Rat) : 0 ≤ a*a := by
  rcases Rat.le_total (a := 0) (b := a) with h|h
  · exact Rat.mul_nonneg h h
  · have e : 0 ≤ -a := by grind
    have := Rat.mul_nonneg e e
    grind

theorem norm_ne {a : Gauss} (h : a ≠ 0) : a.re*a.re + a.im*a.im ≠ 0 := by
  intro e
  have := sq_nonneg a.re
  have := sq_nonneg a.im
  apply h
  apply ext
  · exact (Rat.mul_eq_zero.mp (show a.re*a.re = 0 by grind)).elim id id
  · exact (Rat.mul_eq_zero.mp (show a.im*a.im = 0 by grind)).elim id id

instance : Scalars Gauss where
  bar := conj
  comm := by
    intro a b
    apply ext
    · change a.re*b.re-a.im*b.im = b.re*a.re-b.im*a.im; grind
    · change a.re*b.im+a.im*b.re = b.re*a.im+b.im*a.re; grind
  opposite := by
    intro a
    refine ⟨-a, ?_⟩
    apply ext
    · change -a.re + a.re = 0; grind
    · change -a.im + a.im = 0; grind
  invert := by
    intro a ha
    let d := a.re*a.re + a.im*a.im
    have hd : d ≠ 0 := norm_ne ha
    refine ⟨⟨a.re / d, -a.im / d⟩, ?_⟩
    apply ext
    · change a.re / d * a.re - -a.im / d * a.im = 1
      have h := Rat.mul_inv_cancel d hd
      rw [Rat.div_def, Rat.div_def]
      unfold d at *
      grind
    · change a.re / d * a.im + -a.im / d * a.re = 0
      rw [Rat.div_def, Rat.div_def]
      grind
  anisotropic := by
    intro a e
    have h := congrArg Gauss.re e
    change 1 + (a.re * a.re - -a.im * a.im) = 0 at h
    have := sq_nonneg a.re
    have := sq_nonneg a.im
    grind

theorem i_sq : i * i = -1 := by
  apply ext
  · change (0:Rat)*0-1*1 = -1; grind
  · change (0:Rat)*1+1*0 = -0; grind
end Gauss

namespace Rational
open Kramers
instance : Action Rat Rat where
  zeroAct := Rat.zero_mul
  oneAct := Rat.one_mul
  sumAct := Rat.add_mul
  prodAct := Rat.mul_assoc
  actSum := Rat.mul_add

variable {V W : Type} [IntModule V] [SMul Rat V] [Action Rat V]
    [IntModule W] [SMul Rat W] [Action Rat W]

theorem map_nat (f : V → W) (hf : ∀ x y, f (x+y) = f x + f y) (n : Nat) (x : V) :
    f ((n : Rat) • x) = (n : Rat) • f x := by
  induction n with
  | zero =>
    have h := hf 0 0
    rw [show (0 : V) + 0 = 0 by grind] at h
    change f ((0 : Rat) • x) = (0 : Rat) • f x
    rw [zeroAct,zeroAct]
    grind
  | succ n ih =>
    rw [Rat.natCast_add, sumAct, sumAct, hf, ih]
    change _ + f ((1 : Rat) • x) = _ + (1 : Rat) • f x
    rw [oneAct,oneAct]

theorem rat_neg (a : Rat) (x : V) : (-a) • x = -(a • x) := by
  have h := sumAct (-a) a x
  rw [Rat.neg_add_cancel,zeroAct] at h
  grind

theorem map_int (f : V → W) (hf : ∀ x y, f (x+y) = f x + f y) (n : Int) (x : V) :
    f ((n : Rat) • x) = (n : Rat) • f x := by
  cases n with
  | ofNat n =>
    change f ((↑(n : Int) : Rat) • x) = (↑(n : Int) : Rat) • f x
    rw [Rat.intCast_natCast]
    exact map_nat f hf n x
  | negSucc n =>
    change f ((↑(-((n+1 : Nat) : Int)) : Rat) • x) = (↑(-((n+1 : Nat) : Int)) : Rat) • f x
    rw [Rat.intCast_neg, Rat.intCast_natCast, rat_neg, rat_neg]
    have h := hf (-((↑(n+1 : Nat) : Rat) • x)) ((↑(n+1 : Nat) : Rat) • x)
    rw [show -((↑(n+1 : Nat) : Rat) • x) + _ = 0 from
      Lean.Grind.AddCommGroup.neg_add_cancel _, map_nat f hf] at h
    have z := map_nat f hf 0 x
    change f ((0 : Rat) • x) = (0 : Rat) • f x at z
    rw [zeroAct,zeroAct] at z
    grind

/-- An additive map between rational spaces respects every rational scalar. -/
theorem map_rat (f : V → W) (hf : ∀ x y, f (x+y) = f x + f y) (a : Rat) (x : V) :
    f (a • x) = a • f x := by
  have nz : (a.den : Rat) ≠ 0 := Ne.symm (Rat.ne_of_lt
    (Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero a.den_nz)))
  have eq : (a.den : Rat) * a = (a.num : Rat) := by
    have k := Rat.num_divInt_den a
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at k
    have e := Rat.div_mul_cancel (a := (a.num : Rat)) nz
    rw [k,Rat.mul_comm] at e
    exact e
  have e := (map_nat f hf a.den (a • x)).symm
  rw [← prodAct, eq, map_int f hf] at e
  have e' := congrArg (fun y : W => (a.den : Rat)⁻¹ • y) e
  change (a.den : Rat)⁻¹ • ((a.den : Rat) • f (a • x)) =
    (a.den : Rat)⁻¹ • ((a.num : Rat) • f x) at e'
  rw [← prodAct, Rat.inv_mul_cancel _ nz, oneAct, ← eq, prodAct, ← prodAct,
    Rat.inv_mul_cancel _ nz, oneAct] at e'
  exact e'

end Rational

/-- A complex structure on a rational space or additive group. -/
structure Turn {V : Type} [IntModule V] (T : V → V) : Prop where
  add : ∀ x y, T (x+y) = T x + T y
  sq : ∀ x, T (T x) = -x

namespace Turn
open Kramers Rational
variable {V : Type} [IntModule V] {T : V → V}

theorem neg (t : Turn T) (x : V) : T (-x) = -T x :=
  (congrArg T (t.sq x)).symm.trans (t.sq (T x))

theorem sub (t : Turn T) (x y : V) : T (x-y) = T x - T y := by
  rw [show x-y = x + -y by grind, t.add, t.neg]
  grind

variable [SMul Rat V] [Action Rat V]

abbrev complex (T : V → V) : SMul Gauss V := ⟨fun z x => z.re • x + z.im • T x⟩

theorem complex_action (t : Turn T) :
    letI := complex T
    Action Gauss V := by
  letI := complex T
  constructor
  · intro x
    change (0:Rat) • x + (0:Rat) • T x = 0
    rw [zeroAct,zeroAct]; grind
  · intro x
    change (1:Rat) • x + (0:Rat) • T x = x
    rw [oneAct,zeroAct]; grind
  · intro a b x
    change (a.re+b.re) • x + (a.im+b.im) • T x =
      (a.re • x + a.im • T x) + (b.re • x + b.im • T x)
    rw [sumAct,sumAct]; grind
  · intro a b x
    change (a.re*b.re-a.im*b.im) • x + (a.re*b.im+a.im*b.re) • T x =
      a.re • (b.re • x + b.im • T x) + a.im • T (b.re • x + b.im • T x)
    rw [t.add,map_rat T t.add,map_rat T t.add b.im,t.sq,actNeg,
      Rat.sub_eq_add_neg,sumAct,sumAct,rat_neg,actSum,actSum,actNeg]
    simp only [prodAct]
    grind
  · intro a x y
    change a.re • (x+y) + a.im • T (x+y) =
      (a.re • x + a.im • T x) + (a.re • y + a.im • T y)
    rw [t.add,actSum,actSum]; grind

theorem quaternionic (_t : Turn T) {J : V → V} (j : Turn J)
    (anti : ∀ x, J (T x) = -T (J x)) :
    letI := complex T
    Quaternionic Gauss J := by
  letI := complex T
  refine ⟨j.add, ?_, j.sq⟩
  intro a x
  change J (a.re • x + a.im • T x) = a.re • J x + (-a.im) • T (J x)
  rw [j.add,map_rat J j.add,map_rat J j.add a.im,anti,actNeg,rat_neg]

/-- A rational-linear family commuting with the complex structure is
Gaussian-linear. -/
def family {Z : Type} (T : V → V) (F : LinearFamily Rat V Z)
    (c : ∀ z x, F.U z (T x) = T (F.U z x)) :
    letI := complex T
    LinearFamily Gauss V Z :=
  letI := complex T
  { U := F.U, add := F.add, linear := by
      intro z a x
      change F.U z (a.re • x + a.im • T x) = a.re • F.U z x + a.im • T (F.U z x)
      rw [F.add,F.linear,F.linear,c] }

theorem rational_kramers {Z : Type} (t : Turn T) {J : V → V} (j : Turn J)
    (anti : ∀ x, J (T x) = -T (J x)) (F : LinearFamily Rat V Z)
    (c : ∀ z x, F.U z (T x) = T (F.U z x))
    (cj : ∀ z x, J (F.U z x) = F.U z (J x)) (r : Z → Rat) (n : Nat) :
    letI := complex T
    letI := t.complex_action
    Flat.Dim ((family T F c).eig fun z => ⟨r z,0⟩) n → ∃ k : Nat, n = k+k := by
  letI := complex T
  letI := t.complex_action
  apply (family T F c).kramers_parity _ (t.quaternionic j anti) cj
  intro z
  exact Gauss.ext rfl Rat.neg_zero

end Turn

namespace Polar
variable {M : Type} [IntModule M] {h : M → Rat} {T : M → M}

def Par (h : M → Rat) : Prop :=
  ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y

def B (h : M → Rat) (x y : M) := (h (x+y) - h (x-y)) / 4

theorem zero (p : Par h) : h 0 = 0 := by
  have e := p 0 0
  rw [show (0 : M) + 0 = 0 by grind, show (0 : M) - 0 = 0 by grind] at e
  grind

theorem even (p : Par h) (x : M) : h (-x) = h x := by
  have e := p 0 x
  rw [show 0+x = x by grind, show 0-x = -x by grind, zero p] at e
  grind

theorem symm (p : Par h) (x y : M) : B h x y = B h y x := by
  unfold B
  rw [show x+y = y+x by grind, show x-y = -(y-x) by grind, even p]

theorem odd (p : Par h) (x y : M) : B h (-x) y = -B h x y := by
  unfold B
  rw [show -x+y = -(x-y) by grind, show -x-y = -(x+y) by grind, even p,even p]
  grind

theorem jensen (p : Par h) (x z y : M) :
    B h (x+z) y + B h (x-z) y = 2 * B h x y := by
  have a := p (x+y) z
  have b := p (x-y) z
  unfold B
  rw [show x+z+y = x+y+z by grind, show x-z+y = x+y-z by grind,
      show x+z-y = x-y+z by grind, show x-z-y = x-y-z by grind]
  grind

theorem add_left (p : Par h) (x z y : M) :
    B h (x+z) y = B h x y + B h z y := by
  have a := jensen p x z y
  have b := jensen p z x y
  rw [show z+x = x+z by grind, show z-x = -(x-z) by grind, odd p] at b
  grind

theorem add_right (p : Par h) (x y z : M) :
    B h x (y+z) = B h x y + B h x z := by
  rw [symm p x,add_left p,symm p y,symm p z]

theorem diag (p : Par h) (x : M) : B h x x = h x := by
  have e := p x x
  unfold B
  rw [show x-x = 0 by grind, zero p] at e ⊢
  grind

theorem scale_left [SMul Rat M] [Kramers.Action Rat M] (p : Par h)
    (a : Rat) (x y : M) : B h (a • x) y = a * B h x y :=
  Rational.map_rat (fun v => B h v y) (fun v w => add_left p v w y) a x

theorem scale_right [SMul Rat M] [Kramers.Action Rat M] (p : Par h)
    (a : Rat) (x y : M) : B h x (a • y) = a * B h x y :=
  Rational.map_rat (B h x) (add_right p x) a y

theorem invariant (t : Turn T) (iso : ∀ x, h (T x) = h x) (x y : M) :
    B h (T x) (T y) = B h x y := by
  unfold B
  rw [← t.add, ← t.sub, iso, iso]

theorem skew (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x) (x y : M) :
    B h (T x) y = -B h x (T y) := by
  have e := invariant t iso x (T y)
  rw [t.sq, symm p (T x), odd p, symm p y] at e
  grind

def H (h : M → Rat) (T : M → M) (x y : M) : Gauss := ⟨B h x y, B h x (T y)⟩

theorem hermitian (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x) (x y : M) :
    H h T y x = Gauss.conj (H h T x y) := by
  apply Gauss.ext (symm p y x)
  exact (symm p y (T x)).trans (skew p t iso x y)

theorem height (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x) (x : M) :
    H h T x x = ⟨h x,0⟩ := by
  apply Gauss.ext (diag p x)
  change B h x (T x) = 0
  have a := skew p t iso x x
  have b := symm p (T x) x
  grind

theorem turn (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x) (x y : M) :
    H h T (T x) y = Gauss.i * H h T x y := by
  apply Gauss.ext
  · change B h (T x) y = 0 * B h x y - 1 * B h x (T y)
    rw [skew p t iso]; grind
  · change B h (T x) (T y) = 0 * B h x (T y) + 1 * B h x y
    rw [invariant t iso]; grind

theorem H_add_left (p : Par h) (T : M → M) (x z y : M) :
    H h T (x+z) y = H h T x y + H h T z y :=
  Gauss.ext (add_left p x z y) (add_left p x z (T y))

theorem H_add_right (p : Par h) (t : Turn T) (x y z : M) :
    H h T x (y+z) = H h T x y + H h T x z := by
  apply Gauss.ext (add_right p x y z)
  change B h x (T (y+z)) = _
  rw [t.add]
  exact add_right p x (T y) (T z)

section
variable [SMul Rat M] [Kramers.Action Rat M]

theorem H_linear (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x)
    (a : Gauss) (x y : M) :
    H h T (a.re • x + a.im • T x) y = a * H h T x y := by
  apply Gauss.ext
  · change B h _ y = a.re * B h x y - a.im * B h x (T y)
    rw [add_left p, scale_left p, scale_left p, skew p t iso]
    grind
  · change B h _ (T y) = a.re * B h x (T y) + a.im * B h x y
    rw [add_left p, scale_left p, scale_left p, invariant t iso]

theorem H_antilinear (p : Par h) (t : Turn T) (iso : ∀ x, h (T x) = h x)
    (a : Gauss) (x y : M) :
    H h T x (a.re • y + a.im • T y) = Gauss.conj a * H h T x y := by
  rw [hermitian p t iso,H_linear p t iso,hermitian p t iso x y]
  generalize H h T x y = w
  apply Gauss.ext
  · change a.re*w.re - a.im*(-w.im) = a.re*w.re - (-a.im)*w.im; grind
  · change -(a.re*(-w.im)+a.im*w.re) = a.re*w.im + (-a.im)*w.re; grind
end
end Polar

/-! Necessity of additivity. Choose opposite quarter turns on different circles. -/
namespace Counterexample
open Polar

instance : Sub Gauss := ⟨fun a b => a + -b⟩
instance : SMul Nat Gauss := ⟨fun n a => ⟨(n:Rat)*a.re, (n:Rat)*a.im⟩⟩
instance : SMul Int Gauss := ⟨fun n a => ⟨(n:Rat)*a.re, (n:Rat)*a.im⟩⟩
instance : IntModule Gauss where
  add_zero a := Gauss.ext (Rat.add_zero _) (Rat.add_zero _)
  add_comm a b := Gauss.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  add_assoc a b c := Gauss.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  neg_add_cancel a := Gauss.ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  zero_zsmul a := Gauss.ext (Rat.zero_mul _) (Rat.zero_mul _)
  one_zsmul a := Gauss.ext (Rat.one_mul _) (Rat.one_mul _)
  add_zsmul n m a := by
    apply Gauss.ext
    · change (↑(n+m) : Rat) * a.re = (n:Rat) * a.re + (m:Rat) * a.re
      rw [Rat.intCast_add, Rat.add_mul]
    · change (↑(n+m) : Rat) * a.im = (n:Rat) * a.im + (m:Rat) * a.im
      rw [Rat.intCast_add, Rat.add_mul]
  zsmul_natCast_eq_nsmul n a := by
    apply Gauss.ext
    · exact congrArg (· * a.re) (Rat.intCast_natCast n)
    · exact congrArg (· * a.im) (Rat.intCast_natCast n)

def norm (x : Gauss) := x.re*x.re+x.im*x.im
def twist (x : Gauss) : Gauss :=
  if norm x = 1 then ⟨-x.im,x.re⟩ else ⟨x.im,-x.re⟩

theorem par : Par norm := by
  intro x y
  change (x.re+y.re)*(x.re+y.re)+(x.im+y.im)*(x.im+y.im) +
    ((x.re + -y.re)*(x.re + -y.re)+(x.im + -y.im)*(x.im + -y.im)) =
    2*(x.re*x.re+x.im*x.im)+2*(y.re*y.re+y.im*y.im)
  grind

theorem iso (x : Gauss) : norm (twist x) = norm x := by
  unfold twist
  split <;> simp only [norm] <;> grind

theorem sq (x : Gauss) : twist (twist x) = -x := by
  rw [twist.eq_def (twist x), iso]
  unfold twist
  split <;> apply Gauss.ext <;> first | rfl | exact Rat.neg_neg _

theorem dot (x y : Gauss) : B norm x y = x.re*y.re+x.im*y.im := by
  change ((x.re+y.re)*(x.re+y.re)+(x.im+y.im)*(x.im+y.im) -
    ((x.re + -y.re)*(x.re + -y.re)+(x.im + -y.im)*(x.im + -y.im))) / 4 = _
  grind

theorem fails : ∃ x y, B norm (twist x) (twist y) ≠ B norm x y := by
  let x : Gauss := ⟨1,0⟩
  let y : Gauss := ⟨2,0⟩
  have e : norm x = 1 := by change (1:Rat)*1+0*0 = 1; grind
  have f : norm y ≠ 1 := by change (2:Rat)*2+0*0 ≠ 1; grind
  refine ⟨x,y,?_⟩
  rw [dot, dot, twist.eq_def x, twist.eq_def y, ite_eq_left e, ite_eq_right f]
  change -(0:Rat)*0+1*(-2) ≠ 1*2+0*0
  grind

theorem not_additive : ¬ (∀ x y, twist (x+y) = twist x + twist y) := by
  intro h
  obtain ⟨x,y,ne⟩ := fails
  exact ne (invariant ⟨h,sq⟩ iso x y)
end Counterexample

namespace Hecke

/-- A rational translation orbit plus a fixed value. The argument of a
section models the additive density coordinate on a test point. -/
abbrev Value := Option Rat
abbrev Section := Rat → Value
def shift (d : Rat) : Value → Value := Option.map (d + ·)
def leg₁ (x : Value) : Section := fun _ => x
def leg₂ (x : Value) : Section := fun r => shift r x
def flow (t : Rat) (s : Section) : Section := fun r => shift t (s r)
def act (d : Rat) (s : Section) : Section := fun r => s (r+d)

theorem shift_zero (x : Value) : shift 0 x = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some (Rat.zero_add a)

theorem shift_add (a b : Rat) (x : Value) : shift a (shift b x) = shift (a+b) x := by
  cases x with
  | none => rfl
  | some r => exact congrArg some (Rat.add_assoc a b r).symm

theorem first_injective {x y : Value} (e : leg₁ x = leg₁ y) : x = y := congrFun e 0

theorem second_injective {x y : Value} (e : leg₂ x = leg₂ y) : x = y := by
  have h : shift 0 x = shift 0 y := congrFun e 0
  rwa [shift_zero,shift_zero] at h

theorem common_constant : leg₁ none = leg₂ none := rfl

theorem meet_at_zero (x : Value) : leg₁ x 0 = leg₂ x 0 := (shift_zero x).symm

theorem meeting (x y r : Rat) :
    leg₁ (some x) r = leg₂ (some y) r ↔ x = r+y := Option.some.injEq _ _ |>.to_iff

theorem separated {x r : Rat} (hr : r ≠ 0) :
    leg₁ (some x) r ≠ leg₂ (some x) r := by
  intro e
  have := (meeting x x r).mp e
  grind

theorem flow_first (t : Rat) (x : Value) : flow t (leg₁ x) = leg₁ (shift t x) := rfl

theorem flow_second (t : Rat) (x : Value) : flow t (leg₂ x) = leg₂ (shift t x) := by
  funext r
  change shift t (shift r x) = shift r (shift t x)
  rw [shift_add,shift_add,Rat.add_comm]

theorem act_first (d : Rat) (x : Value) : act d (leg₁ x) = leg₁ x := rfl

theorem act_second (d : Rat) (x : Value) : act d (leg₂ x) = leg₂ (shift d x) := by
  funext r
  exact (shift_add r d x).symm

theorem flow_act (t d : Rat) (s : Section) : flow t (act d s) = act d (flow t s) := rfl

theorem act_zero (s : Section) : act 0 s = s := by
  funext r
  exact congrArg s (Rat.add_zero r)

theorem act_add (a b : Rat) (s : Section) : act a (act b s) = act (a+b) s := by
  funext r
  exact congrArg s (Rat.add_assoc r a b)

theorem act_commute (a b : Rat) (s : Section) : act a (act b s) = act b (act a s) := by
  rw [act_add,act_add,Rat.add_comm]

theorem act_inverse (a : Rat) (s : Section) : act (-a) (act a s) = s := by
  rw [act_add,Rat.neg_add_cancel,act_zero]

theorem cocycle {G : Type} [Mul G] (v : G → Rat)
    (law : ∀ g h, v (g*h) = v g + v h) (g h : G) (s : Section) :
    act (v (g*h)) s = act (v g) (act (v h) s) := by
  rw [law,act_add]

/-- A translation of the second coordinate alone can land on the first. -/
theorem hit (x y : Rat) :
    leg₁ (some x) 0 = act (x-y) (leg₂ (some y)) 0 := by
  change some x = some ((0+(x-y))+y)
  exact congrArg some (by grind)
end Hecke

namespace Bands
/-- The guard from the band definition, on additive rational coordinates. -/
def CanMove (P : Rat → Prop) (c d : Rat) : Prop :=
  P c ∧ ∀ x, P x → (x < c → x < d) ∧ (c < x → d < x)

def relocate (c d x : Rat) := if x = c then d else x

def image (P : Rat → Prop) (c d : Rat) (x : Rat) :=
  ∃ y, P y ∧ relocate c d y = x

theorem no_landing {P : Rat → Prop} {c d : Rat} (ok : CanMove P c d)
    (hd : P d) : c = d := by
  have ⟨l,r⟩ := ok.2 d hd
  grind

theorem ordered {P : Rat → Prop} {c d x y : Rat} (ok : CanMove P c d)
    (hx : P x) (hy : P y) (lt : x < y) : relocate c d x < relocate c d y := by
  have ⟨_,r⟩ := ok.2 y hy
  have ⟨l,_⟩ := ok.2 x hx
  unfold relocate
  split <;> split <;> grind

theorem no_collision {P : Rat → Prop} {c d x y : Rat} (ok : CanMove P c d)
    (hx : P x) (hy : P y) (ne : x ≠ y) : relocate c d x ≠ relocate c d y := by
  rcases Rat.le_total (a := x) (b := y) with le|le
  · exact Rat.ne_of_lt (ordered ok hx hy (Rat.lt_of_le_of_ne le ne))
  · exact Ne.symm (Rat.ne_of_lt (ordered ok hy hx (Rat.lt_of_le_of_ne le (Ne.symm ne))))

/-- Keep the support updated at every legal step. -/
inductive Moves : (Rat → Prop) → (Rat → Prop) → (Rat → Rat) → Prop
  | stop (P) : Moves P P id
  | step {P Q f c d} : CanMove P c d → Moves (image P c d) Q f →
      Moves P Q (fun x => f (relocate c d x))

theorem ordered_path {P Q : Rat → Prop} {f : Rat → Rat} (m : Moves P Q f)
    {x y : Rat} (hx : P x) (hy : P y) (lt : x < y) : f x < f y := by
  induction m generalizing x y with
  | stop => exact lt
  | step ok _ ih =>
    exact ih ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ (ordered ok hx hy lt)

theorem distinct_labels {n : Nat} {a : Fin n → Rat}
    (strict : ∀ i j, i < j → a i < a j) {i j : Fin n} (ne : i ≠ j) :
    a i ≠ a j := by
  by_cases h : i < j
  · exact Rat.ne_of_lt (strict _ _ h)
  · exact Ne.symm (Rat.ne_of_lt (strict j i (by omega)))

/-- An arbitrary label function on sets of cuts already passed.
At a cut c, the left value excludes c and the right value includes c. -/
def before (P : Rat → Prop) (r : Rat) : Rat → Prop := fun x => P x ∧ x < r
def through (P : Rat → Prop) (r : Rat) : Rat → Prop := fun x => P x ∧ x ≤ r

def update {A : Type} (f : Rat → A) (b a : Rat) (v : A) (r : Rat) : A :=
  if b < r ∧ ¬ a < r then v else f r

def moveLeg {A : Type} (label : (Rat → Prop) → A) (P : Rat → Prop) (c d : Rat) :=
  update (update (fun r => label (before P r)) c d (label (before P c)))
    d c (label (through P c))

/-- The two half-open updates transport exactly the old labels. -/
theorem transport {A : Type} (label : (Rat → Prop) → A)
    {P : Rat → Prop} {c d : Rat} (ok : CanMove P c d) (r : Rat) :
    moveLeg label P c d r = label (fun x => P x ∧ relocate c d x < r) := by
  unfold moveLeg update
  split
  · apply congrArg label
    funext x
    apply propext
    unfold through relocate
    by_cases hp : P x
    · have ⟨l,u⟩ := ok.2 x hp
      split <;> grind
    · grind
  · split
    · apply congrArg label
      funext x
      apply propext
      unfold before relocate
      by_cases hp : P x
      · have ⟨l,u⟩ := ok.2 x hp
        split <;> grind
      · grind
    · apply congrArg label
      funext x
      apply propext
      unfold before relocate
      split <;> grind

end Bands
end Door6

namespace Door6
open Lean.Grind (IntModule)
namespace Kramers

/-- Abstract form of the star/quaternions audit. The two witnesses have
different jobs. A common cup form is the indispensable identification.
The natural number d plays the role of the order in the spectral identity. -/
theorem parity_of_cup {K V Z B : Type} [Zero K] [OfNat K 1] [Add K] [Mul K]
    [Scalars K] [IntModule V] [SMul K V] [Action K V]
    (F : LinearFamily K V Z) (eval : Z → K) (real : ∀ z, bar (eval z) = eval z)
    (inner cup : V → V → B)
    (sep : ∀ u v, (∀ w, inner u w = inner v w) → u = v)
    (star : ∃ j : V → V, (∀ u v, cup u v = inner (j u) v) ∧
      ∀ z x, j (F.U z x) = F.U z (j x))
    (quat : ∃ k : V → V, (∀ u v, cup u v = inner (k u) v) ∧ Quaternionic K k)
    (d : Nat) (spectral : Flat.Dim (F.eig eval) d) : ∃ m, d = m + m := by
  obtain ⟨j,hj,c⟩ := star
  obtain ⟨k,hk,q⟩ := quat
  have e := same_cup sep hj hk
  rw [e] at c
  exact F.kramers_parity eval q c real spectral
end Kramers

namespace Grading
/-- Encoding half-integer shifts by their doubles gives an integer-valued
additive map. Arbitrary repeated halving forces its image to vanish. -/
theorem no_scale_to_weight (f : Rat → Int) (add : ∀ x y, f (x+y) = f x + f y)
    (x : Rat) : f x = 0 := by
  suffices aux : ∀ n : Nat, ∀ y, (f y).natAbs ≤ n → f y = 0 from aux _ x (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro y hy; omega
  | succ n ih =>
    intro y hy
    have e := add (y/2) (y/2)
    rw [show y/2 + y/2 = y by grind] at e
    have := ih (y/2) (by omega)
    omega
end Grading
end Door6

namespace Door6.Hecke

/-- In the source, instantiate with act g, act (inverse g), and a first
leg value. This statement does not depend on our translation model. -/
theorem fixed_meeting {A : Type} (f undo : A → A) (left : ∀ x, undo (f x) = x)
    {p : A} (fix : f p = p) (q : A) : f q = p ↔ q = p := by
  constructor
  · intro h
    have e := congrArg undo (h.trans fix.symm)
    rwa [left,left] at e
  · intro h
    exact h ▸ fix

theorem section_meeting (d : Rat) (x y : Value) :
    act d (leg₂ y) = leg₁ x ↔ leg₂ y = leg₁ x :=
  fixed_meeting _ _ (act_inverse d) (act_first d x) _

theorem sections_distinct (x y : Rat) : leg₂ (some y) ≠ leg₁ (some x) := by
  intro h
  have e := (meeting x y 0).mp (congrFun h.symm 0)
  have e' := (meeting x y 1).mp (congrFun h.symm 1)
  grind
end Door6.Hecke
