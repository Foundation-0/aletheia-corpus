import Rank2IntegralComparison

/-!
All quotients here are built from integer lifts using Init.Quot.
A modulus m may be any prime power. No operation divides by 2 on residues.
The glued lattice is based by basisIn. Its external coordinates can be
taken in either of the two ambient modules in Rank2IntegralComparison.
-/
namespace Door34

def gluedS (z : M) : Prop := (z.a-z.c) % 2 = 0
def gluedG (z : M) : Prop := gluedS z ∧ z.b % 2 = 0 ∧ z.d % 2 = 0
def readS (z : M) : M := ⟨(z.a-z.c)/2, z.b, -z.d, (z.a+z.c)/2⟩
def readG (z : M) : M := ⟨(z.a-z.c)/2, z.b/2, -(z.d/2), (z.a+z.c)/2⟩

theorem narrow_exact (x : M) : gluedS (narrow x) ∧ readS (narrow x) = x := by
  cases x
  simp only [gluedS, narrow, readS, tr, joinV, quotientVec, M.mk.injEq] <;> omega

theorem wide_exact (x : M) : gluedG (wide x) ∧ readG (wide x) = x := by
  cases x
  simp only [gluedG, gluedS, wide, readG, tr, joinV, quotientVec, normSq,
    M.mk.injEq] <;> omega

theorem narrow_onto (z : M) (h : gluedS z) : narrow (readS z) = z := by
  cases z
  simp only [gluedS, narrow, readS, tr, joinV, quotientVec, M.mk.injEq] at h ⊢
  omega

theorem wide_onto (z : M) (h : gluedG z) : wide (readG z) = z := by
  cases z
  simp only [gluedG, gluedS, wide, readG, tr, joinV, quotientVec, normSq,
    M.mk.injEq] at h ⊢
  omega

def Cong (m : Int) (x y : M) : Prop := ∃ z, x = plus y (times m z)
def Lin (f : M → M) : Prop :=
  ∀ (y z : M) (r : Int), f (plus y (times r z)) = plus (f y) (times r (f z))

theorem cong_fields (m : Int) (x y : M) :
    Cong m x y ↔ m ∣ x.a-y.a ∧ m ∣ x.b-y.b ∧ m ∣ x.c-y.c ∧ m ∣ x.d-y.d := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.a, by simp only [plus, times] <;> omega⟩,
           ⟨z.b, by simp only [plus, times] <;> omega⟩,
           ⟨z.c, by simp only [plus, times] <;> omega⟩,
           ⟨z.d, by simp only [plus, times] <;> omega⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨⟨a,b,c,d⟩, ?_⟩
    cases x
    simp only [plus, times, M.mk.injEq] at ha hb hc hd ⊢
    omega

theorem lin_cong {f : M → M} (hf : Lin f) {m : Int} {x y : M} :
    Cong m x y → Cong m (f x) (f y) := by
  rintro ⟨z,rfl⟩
  exact ⟨f z, hf y z m⟩

theorem lin_narrow : Lin narrow := by
  intro y z r
  simp only [narrow, tr, joinV, quotientVec, plus, times, M.mk.injEq] <;> grind

theorem lin_wide : Lin wide := by
  intro y z r
  simp only [wide, tr, joinV, quotientVec, normSq, plus, times, M.mk.injEq] <;> grind

theorem lin_split : Lin splitIn := by
  intro y z r
  simp only [splitIn, theta, tailV, plus, times, eye, M.mk.injEq] <;> grind

theorem lin_basis : Lin basisIn := by
  intro y z r
  simp only [basisIn, tr, plus, times, M.mk.injEq] <;> grind

theorem lin_unbasis : Lin unbasisIn := by
  intro y z r
  simp only [unbasisIn, plus, times, M.mk.injEq] <;> grind

theorem lin_sand (g : M) : Lin (sand g) := by
  intro y z r
  simp only [sand, prod, adj, plus, times, M.mk.injEq] <;> grind

theorem lin_prod_right (x : M) : Lin (fun y => prod y x) := by
  intro y z r
  simp only [prod, plus, times, M.mk.injEq] <;> grind

theorem lin_prod_left (x : M) : Lin (prod x) := by
  intro y z r
  simp only [prod, plus, times, M.mk.injEq] <;> grind

def widen (z : M) : M := ⟨z.a,2*z.b,z.c,2*z.d⟩

theorem lin_widen : Lin widen := by
  intro y z r
  simp only [widen, plus, times, M.mk.injEq] <;> grind

theorem cancel_twice {m : Int} {x y : M} (h : Cong (2*m) (times 2 x) (times 2 y)) :
    Cong m x y := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z, ?_⟩
  cases x
  simp only [times, plus, M.mk.injEq, Int.mul_assoc] at hz ⊢
  omega

theorem wide_precision {m : Int} {x y : M} (h : Cong (2*m) (wide x) (wide y)) :
    Cong m x y := by
  have e := lin_cong lin_split h
  rw [split_wide, split_wide] at e
  exact cancel_twice e

theorem narrow_precision {m : Int} {x y : M} (h : Cong (2*m) (narrow x) (narrow y)) :
    Cong m x y :=
  wide_precision (lin_cong lin_widen h)

theorem remove_two {m u x y : Int} (hm : m = 2*u+1)
    (h : m ∣ 2*x - 2*y) : m ∣ x-y := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(x-y)-u*z, ?_⟩
  have step : x-y = (2*u+1)*(x-y)-u*(2*x-2*y) := by grind
  rw [← hm, hz] at step
  exact step.trans (by grind)

theorem odd_cancel {m u : Int} (hm : m = 2*u+1) {x y : M}
    (h : Cong m (times 2 x) (times 2 y)) : Cong m x y := by
  rw [cong_fields] at h ⊢
  exact ⟨remove_two hm h.1, remove_two hm h.2.1,
    remove_two hm h.2.2.1, remove_two hm h.2.2.2⟩

theorem odd_precision {m u : Int} (hm : m = 2*u+1) {x y : M} :
    (Cong m (narrow x) (narrow y) ↔ Cong m x y) ∧
    (Cong m (wide x) (wide y) ↔ Cong m x y) := by
  have hw : Cong m (wide x) (wide y) → Cong m x y := by
    intro h
    have e := lin_cong lin_split h
    rw [split_wide, split_wide] at e
    exact odd_cancel hm e
  exact ⟨⟨fun h => hw (lin_cong lin_widen h), lin_cong lin_narrow⟩, ⟨hw, lin_cong lin_wide⟩⟩

/-- One lost digit at every positive even modulus, for both ambient maps. -/
theorem sharp_collision (r : Int) (hr : r ≠ 0) :
    let x : M := ⟨r,0,0,-r⟩
    let o : M := ⟨0,0,0,0⟩
    Cong (2*r) (narrow x) (narrow o) ∧ Cong (2*r) (wide x) (wide o) ∧ ¬ Cong (2*r) x o := by
  intro x o
  have hn : Cong (2*r) (narrow x) (narrow o) := by
    refine ⟨⟨0,0,-1,0⟩, ?_⟩
    simp only [x, o, narrow, joinV, tr, quotientVec, plus, times, M.mk.injEq] <;> grind
  refine ⟨hn, lin_cong lin_widen hn, ?_⟩
  intro h
  obtain ⟨k,hk⟩ := ((cong_fields _ _ _).mp h).1
  change r - 0 = 2*r*k at hk
  have hh : r*1 = r*(2*k) := by grind
  have := Int.eq_of_mul_eq_mul_left hr hh
  omega

/- Intrinsic reduction. The relation uses the basis of the image, even at 2. -/
def Intrinsic (f : M → M) (m : Int) (x y : M) : Prop :=
  ∃ z, f x = plus (f y) (times m (f z))

theorem intrinsic_iff {f back : M → M} (hf : Lin f) (hb : ∀ x, back (f x) = x)
    (m : Int) (x y : M) : Intrinsic f m x y ↔ Cong m x y := by
  constructor
  · rintro ⟨z,h⟩
    rw [← hf y z m] at h
    have e := congrArg back h
    rw [hb, hb] at e
    exact ⟨z,e⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,hf y z m⟩

theorem both_intrinsic (m : Int) (x y : M) :
    (Intrinsic narrow m x y ↔ Cong m x y) ∧ (Intrinsic wide m x y ↔ Cong m x y) :=
  ⟨intrinsic_iff (back := readS) lin_narrow (fun z => (narrow_exact z).2) m x y,
   intrinsic_iff (back := readG) lin_wide (fun z => (wide_exact z).2) m x y⟩

abbrev Res (m : Int) := Quot (Cong m)

def induced (m : Int) (f : M → M) (hf : Lin f) : Res m → Res m :=
  Quot.lift (fun x => Quot.mk (Cong m) (f x))
    (fun _ _ h => Quot.sound (lin_cong hf h))

theorem weaken {m r : Int} (h : r ∣ m) {x y : M} : Cong m x y → Cong r x y := by
  obtain ⟨c,rfl⟩ := h
  rintro ⟨z,rfl⟩
  refine ⟨times c z, ?_⟩
  simp only [plus, times, Int.mul_assoc] <;> rfl

def down {m r : Int} (h : r ∣ m) : Res m → Res r :=
  Quot.lift (Quot.mk (Cong r)) (fun _ _ e => Quot.sound (weaken h e))

def push (m : Int) := induced m basisIn lin_basis
def pull (m : Int) := induced m unbasisIn lin_unbasis

theorem pull_push (m : Int) (x : Res m) : pull m (push m x) = x := by
  refine Quot.inductionOn x ?_
  intro z
  exact congrArg (Quot.mk (Cong m)) (basis_iso z).1

theorem push_pull (m : Int) (x : Res m) : push m (pull m x) = x := by
  refine Quot.inductionOn x ?_
  intro z
  exact congrArg (Quot.mk (Cong m)) (basis_iso z).2.1

theorem down_natural {m r : Int} (h : r ∣ m) (f : M → M) (hf : Lin f) (x : Res m) :
    down h (induced m f hf x) = induced r f hf (down h x) := by
  refine Quot.inductionOn x ?_
  intro z
  rfl

theorem down_comp {m r s : Int} (h : r ∣ m) (k : s ∣ r) (l : s ∣ m) (x : Res m) :
    down k (down h x) = down l x := by
  refine Quot.inductionOn x ?_
  intro z
  rfl

def moved {m : Int} (f : Res m → Res m) (x : Res m) := push m (f (pull m x))

theorem map_natural (m : Int) (f : Res m → Res m) (x : Res m) :
    moved f (push m x) = push m (f x) := by
  unfold moved
  rw [pull_push]

theorem frobenius_natural (m : Int) (g : M) (x : Res m) :
    moved (induced m (sand g) (lin_sand g)) (push m x) =
      push m (induced m (sand g) (lin_sand g) x) :=
  map_natural _ _ _

/- Product, trace-right functional and shear in intrinsic coordinates. -/
def movedProd (x y : M) := basisIn (prod (unbasisIn x) (unbasisIn y))
def movedTrace (x : M) := tr (unbasisIn x)
def movedLin (f : M → M) (x : M) := basisIn (f (unbasisIn x))

theorem product_square (x y : M) :
    movedProd (basisIn x) (basisIn y) = basisIn (prod x y) := by
  unfold movedProd
  rw [(basis_iso x).1, (basis_iso y).1]

theorem trace_right_square (x y : M) :
    movedTrace (movedProd (basisIn y) (basisIn x)) = tp y x := by
  rw [product_square]
  unfold movedTrace
  rw [(basis_iso (prod y x)).1] <;> rfl

theorem span_square (a : Int) (x : M) : basisIn (times a x) = times a (basisIn x) := by
  simp only [basisIn, tr, times, M.mk.injEq] <;> grind

theorem shear_square (f : M → M) (x y : M) :
    basisIn (plus y (f x)) = plus (basisIn y) (movedLin f (basisIn x)) := by
  unfold movedLin
  rw [(basis_iso x).1]
  simp only [basisIn, tr, plus, M.mk.injEq] <;> omega

theorem trace_right_mod {m : Int} (x : M) {y z : M} (h : Cong m y z) :
    m ∣ tp y x - tp z x := by
  obtain ⟨w,hw⟩ := lin_cong (lin_prod_right x) h
  change m ∣ tr (prod y x) - tr (prod z x)
  change prod y x = plus (prod z x) (times m w) at hw
  rw [hw]
  refine ⟨tr w, ?_⟩
  simp only [tr, plus, times] <;> grind

theorem trace_test (m : Int) (y z : M) :
    (∀ x, m ∣ tp y x - tp z x) ↔ Cong m y z := by
  constructor
  · intro h
    rw [cong_fields]
    have a := h ⟨1,0,0,0⟩
    have b := h ⟨0,0,1,0⟩
    have c := h ⟨0,1,0,0⟩
    have d := h ⟨0,0,0,1⟩
    simp [tp, tr, prod] at a b c d
    exact ⟨a,b,c,d⟩
  · exact fun h x => trace_right_mod x h

/- Reindexing the Bdd quantifiers. T can be the full space I → Nat,
   A the type of real bounds. The hypothesis is pointwise Mor equivalence.
   No smallness, existence or analytic naturality is postulated globally. -/
def Bounds {T A : Type} (modulus : T → Prop) (le : T → T → Prop)
    (ratio : T → T → A → Prop) (mor : T → T → T → Prop) (a : A) : Prop :=
  ∀ n t u, modulus n → le t n → le u n → ratio t u a → mor n t u

theorem bound_transport {T A : Type} (modulus : T → Prop) (le : T → T → Prop)
    (ratio : T → T → A → Prop) (mor mor' : T → T → T → Prop) (a : A)
    (h : ∀ n t u, mor n t u ↔ mor' n t u) :
    Bounds modulus le ratio mor a ↔ Bounds modulus le ratio mor' a := by
  constructor
  · exact fun H n t u hn ht hu hr => (h n t u).mp (H n t u hn ht hu hr)
  · exact fun H n t u hn ht hu hr => (h n t u).mpr (H n t u hn ht hu hr)


/- Explicit mod-m comparison on the rank-three summands. -/
def VC (m : Int) (x y : V) : Prop :=
  m ∣ x.u-y.u ∧ m ∣ x.v-y.v ∧ m ∣ x.w-y.w

theorem neg_sub_dvd (m a b : Int) : m ∣ (-a) - (-b) ↔ m ∣ a-b := by
  have e : (-a) - (-b) = -(a-b) := by omega
  rw [e, Int.dvd_neg]

theorem theta_mod (m : Int) (x y : V) : Cong m (theta x) (theta y) ↔ VC m x y := by
  rw [cong_fields]
  unfold VC
  simp only [theta, neg_sub_dvd]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.1⟩, fun h => ⟨h.2.1,h.1,h.2.2,h.2.1⟩⟩

theorem trace_zero_mod (m : Int) (x : M) (h : m ∣ tr x) :
    Cong m x (theta (extract x)) := by
  rw [cong_fields]
  obtain ⟨z,hz⟩ := h
  unfold tr at hz
  exact ⟨⟨z, by simp only [theta, extract] <;> omega⟩,
    ⟨0, by simp only [theta, extract] <;> grind⟩,
    ⟨0, by simp only [theta, extract] <;> grind⟩,
    ⟨0, by simp only [theta, extract] <;> grind⟩⟩

theorem dp_mod {m : Int} (g : M) {x y : V} (h : VC m x y) :
    VC m (dp g x) (dp g y) := by
  have e := lin_cong (lin_sand g) ((theta_mod m x y).mpr h)
  rw [theta_ad, theta_ad] at e
  exact (theta_mod _ _ _).mp e

theorem ordinary_mod (m : Int) (x y : V) :
    Cong m (ordinary x) (ordinary y) ↔
      m ∣ 2*x.u-2*y.u ∧ m ∣ x.v-y.v ∧ m ∣ 2*x.w-2*y.w :=
  theta_mod m (normSq x) (normSq y)

theorem ordinary_odd {m u : Int} (hm : m = 2*u+1) {x y : V}
    (h : Cong m (ordinary x) (ordinary y)) : VC m x y := by
  rw [ordinary_mod] at h
  exact ⟨remove_two hm h.1,h.2.1,remove_two hm h.2.2⟩

theorem even_dvd_cancel (m a b : Int) (e : 2*m ∣ 2*a-2*b) : m ∣ a-b := by
  have eq : 2*a-2*b = 2*(a-b) := by grind
  rw [eq] at e
  exact Int.dvd_of_mul_dvd_mul_left (by decide : (2:Int) ≠ 0) e

theorem ordinary_precision {m : Int} {x y : V}
    (h : Cong (2*m) (ordinary x) (ordinary y)) : VC m x y := by
  rw [ordinary_mod] at h
  obtain ⟨k,hk⟩ := h.2.1
  exact ⟨even_dvd_cancel _ _ _ h.1,⟨2*k,hk.trans (by grind)⟩,even_dvd_cancel _ _ _ h.2.2⟩

theorem bit_sharp (r : Int) (hr : r ≠ 0) :
    Cong (2*r) (ordinary ⟨r,0,0⟩) (ordinary ⟨0,0,0⟩) ∧
    ¬ VC (2*r) ⟨r,0,0⟩ ⟨0,0,0⟩ := by
  rw [ordinary_mod]
  constructor
  · exact ⟨⟨1,by grind⟩,⟨0,by grind⟩,⟨0,by grind⟩⟩
  · intro h
    obtain ⟨k,hk⟩ := h.1
    change r-0 = 2*r*k at hk
    have hh : r*1 = r*(2*k) := by grind
    have := Int.eq_of_mul_eq_mul_left hr hh
    omega

theorem restricted_radical (m : Int) (x : V) :
    (∀ z, m ∣ tp (theta x) (theta z)) ↔ m ∣ x.u ∧ m ∣ 2*x.v ∧ m ∣ x.w := by
  constructor
  · intro h
    have a := h ⟨0,0,-1⟩
    have b := h ⟨0,1,0⟩
    have c := h ⟨-1,0,0⟩
    simp [restricted_trace] at a b c
    exact ⟨a,b,c⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ z
    rw [restricted_trace, hb, ha, hc]
    exact ⟨b*z.v-a*z.w-c*z.u,by grind⟩

/- An arbitrary integer representative of an inverse determinant suffices.
   The opposite conjugation uses the adjugate with the same inverse determinant. -/
def action (s : Int) (g x : M) := times s (sand g x)
def vecScale (s : Int) (z : V) : V := ⟨s*z.u,s*z.v,s*z.w⟩

theorem lin_action (s : Int) (g : M) : Lin (action s g) := by
  intro y z r
  unfold action
  rw [lin_sand g y z r]
  simp only [times, plus, M.mk.injEq] <;> grind

theorem action_dp (s : Int) (g : M) (x : V) :
    action s g (theta x) = theta (vecScale s (dp g x)) := by
  unfold action
  rw [theta_ad]
  simp only [theta, vecScale, times, M.mk.injEq] <;> grind

theorem action_sym (s : Int) (g : M) (x : M) :
    quotientVec (action s g x) = vecScale s (sym g (quotientVec x)) := by
  rw [← quotient_ad]
  simp only [action, quotientVec, vecScale, times, V.mk.injEq] <;> grind

theorem sand_scale (s : Int) (g x : M) : sand g (times s x) = times s (sand g x) := by
  simp only [sand, times, adj, prod, M.mk.injEq] <;> grind

theorem action_inverse_lifts (s : Int) (g x : M) :
    action s (adj g) (action s g x) = times ((s*det g)*(s*det g)) x ∧
    action s g (action s (adj g) x) = times ((s*det g)*(s*det g)) x := by
  unfold action
  constructor
  · rw [sand_scale, ← sand_comp, (inverse_numerators g).2]
    simp only [sand, times, adj, prod, eye, M.mk.injEq] <;> grind
  · rw [sand_scale, ← sand_comp, (inverse_numerators g).1]
    simp only [sand, times, adj, prod, eye, M.mk.injEq] <;> grind

theorem square_one_mod (m u : Int) (hu : m ∣ u-1) (x : M) :
    Cong m (times (u*u) x) x := by
  obtain ⟨k,hk⟩ := hu
  have e : u = m*k+1 := by omega
  refine ⟨times (k*(u+1)) x, ?_⟩
  rw [e]
  simp only [times, plus, M.mk.injEq] <;> grind

def actRes (m s : Int) (g : M) := induced m (action s g) (lin_action s g)

theorem group_inverse (m s : Int) (g : M) (hu : m ∣ s*det g-1) (x : Res m) :
    actRes m s (adj g) (actRes m s g x) = x ∧
    actRes m s g (actRes m s (adj g) x) = x := by
  refine Quot.inductionOn x ?_
  intro y
  constructor
  · change Quot.mk (Cong m) (action s (adj g) (action s g y)) = Quot.mk (Cong m) y
    rw [(action_inverse_lifts s g y).1]
    exact Quot.sound (square_one_mod m _ hu y)
  · change Quot.mk (Cong m) (action s g (action s (adj g) y)) = Quot.mk (Cong m) y
    rw [(action_inverse_lifts s g y).2]
    exact Quot.sound (square_one_mod m _ hu y)

theorem ad_preserves_trace (m s : Int) (g x : M) (hu : m ∣ s*det g-1) :
    m ∣ tr (action s g x) - tr x := by
  obtain ⟨k,hk⟩ := hu
  have e : tr (action s g x) = (s*det g)*tr x := by
    rw [Int.mul_assoc, ← tr_sand]
    simp only [action, tr, times] <;> grind
  rw [e]
  refine ⟨k*tr x, ?_⟩
  have h : s*det g = m*k + 1 := by omega
  rw [h] <;> grind

/- Pointwise part of Mor at each individual reduction. The two carriers
   and both maps can vary with the index and the modulus. -/
def shear {X Y : Type} (add : Y → Y → Y) (f : X → Y) (p : X × Y) : X × Y :=
  (p.1,add p.2 (f p.1))

theorem shear_change {X Y X' Y' : Type} (add : Y → Y → Y) (add' : Y' → Y' → Y')
    (e : X → X') (h : Y → Y') (f : X → Y) (f' : X' → Y')
    (ha : ∀ z w, h (add z w) = add' (h z) (h w))
    (hf : ∀ z, h (f z) = f' (e z)) :
    Prod.map e h ∘ shear add f = shear add' f' ∘ Prod.map e h := by
  funext p
  change (e p.1,h (add p.2 (f p.1))) = (e p.1,add' (h p.2) (f' (e p.1)))
  rw [ha,hf]

/-- E moves the product flag, E' moves it after reduction.
    The assumptions are the move square for the shear, naturality of
    reduction, and isometry of the reduced change of labels. -/
theorem reduced_test {F G F' G' D : Type}
    (E : F → G) (E' : F' → G') (r : F → F') (s : G → G')
    (u : F → F) (v : G → G) (d : F' → F' → D) (d' : G' → G' → D)
    (square : ∀ x, v (E x) = E (u x))
    (natural : ∀ x, s (E x) = E' (r x))
    (iso : ∀ x y, d' (E' x) (E' y) = d x y) (x : F) :
    d' (s (v (E x))) (s (E x)) = d (r (u x)) (r x) := by
  rw [square, natural, natural, iso]

/-- One arbitrary index filter and one arbitrary reduction filter.
    No exchange of quantifiers and no change of the tolerance. -/
def SameTest {I C P D : Type} (atI : (I → Prop) → Prop) (atC : (C → Prop) → Prop)
    (positive : P → Prop) (test : P → I → D → Prop) (value : C → I → D) : Prop :=
  ∀ ε, positive ε → atC (fun c => atI (fun i => test ε i (value c i)))

theorem same_change {I C P D : Type} (atI : (I → Prop) → Prop) (atC : (C → Prop) → Prop)
    (positive : P → Prop) (test : P → I → D → Prop) (a b : C → I → D)
    (h : ∀ c i, a c i = b c i) :
    SameTest atI atC positive test a ↔ SameTest atI atC positive test b := by
  have e : a = b := funext (fun c => funext (h c))
  rw [e]

end Door34
