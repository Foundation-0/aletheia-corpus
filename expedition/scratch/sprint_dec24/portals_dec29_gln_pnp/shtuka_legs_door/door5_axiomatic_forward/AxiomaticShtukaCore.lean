import Init

/-! Pure core. The admissible contractions on positive scales are x ↦ x/t
for t in the dense subgroup in a sufficiently small right neighbourhood of 1.
The index m is a sentinel strictly beyond all m actual legs. -/
set_option autoImplicit false
namespace Door5

universe u v w

/-- On a quotient, choose X to be the type of observable classes. -/
structure AxiomaticExtremalLattice (X : Type u) where
  low : X → Prop
  short : X → Prop
  star : X
  lowStar : low star
  shortStar : short star
  unique : ∀ x, low x → short x → x = star

namespace AxiomaticExtremalLattice
variable {X : Type u} {Y : Type v} {Z : Type w}
variable (A : AxiomaticExtremalLattice X) (B : AxiomaticExtremalLattice Y)
  (C : AxiomaticExtremalLattice Z)

def good (x : X) : Prop := A.low x ∧ A.short x

theorem optimal (x : X) : A.good x ↔ x = A.star := by
  constructor
  · exact fun h => A.unique x h.1 h.2
  · rintro rfl
    exact ⟨A.lowStar, A.shortStar⟩

theorem transport (f : X → Y) (pres : ∀ x, A.good x → B.good (f x)) :
    f A.star = B.star :=
  (B.optimal _).mp (pres _ ⟨A.lowStar, A.shortStar⟩)

theorem automorphism (g : X → X) (pres : ∀ x, A.good x → A.good (g x)) :
    g A.star = A.star :=
  A.transport A g pres

theorem selfDual (τ : X → X) (invol : ∀ x, τ (τ x) = x)
    (invariant : ∀ x, A.good (τ x) → A.good x) : τ A.star = A.star := by
  apply A.automorphism
  intro x hx
  apply invariant
  rwa [invol]

theorem tensorCompatibility (tensor : X → Y → Z)
    (low : ∀ x y, A.good x → B.good y → C.low (tensor x y))
    (short : ∀ x y, A.good x → B.good y → C.short (tensor x y)) :
    tensor A.star B.star = C.star := by
  have ha : A.good A.star := ⟨A.lowStar, A.shortStar⟩
  have hb : B.good B.star := ⟨B.lowStar, B.shortStar⟩
  exact C.unique _ (low _ _ ha hb) (short _ _ ha hb)

theorem tensorCriterion (tensor : X → Y → Z) :
    tensor A.star B.star = C.star ↔ C.good (tensor A.star B.star) :=
  (C.optimal _).symm

/-- Even three identical singleton optimizer sets do not constrain an arbitrary operation. -/
def bit : AxiomaticExtremalLattice Bool where
  low x := x = false
  short _ := True
  star := false
  lowStar := rfl
  shortStar := True.intro
  unique _ h _ := h

theorem noUnconditionalTensor :
    ¬ ∀ op : Bool → Bool → Bool, op bit.star bit.star = bit.star := by
  intro h
  have bad : true = false := h (fun _ _ => true)
  cases bad

end AxiomaticExtremalLattice

def iterate {S : Type u} (f : S → S) (x : S) : Nat → S
  | 0 => x
  | k+1 => iterate f (f x) k

/-- Order, density and Archimedean facts about the scale, independent of the state. -/
structure Scale (S : Type u) where
  lt : S → S → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  split : ∀ {x z}, lt x z → ∀ y, lt x y ∨ lt y z
  outside : ∀ x y, ∃ l h, lt l x ∧ lt l y ∧ lt x h ∧ lt y h
  small : (S → S) → Prop
  shrinks : ∀ {f}, small f → ∀ x, lt (f x) x
  strict : ∀ {f}, small f → ∀ {x y}, lt x y → lt (f x) (f y)
  nearLeft : ∀ {v y}, lt v y → ∃ f, small f ∧ lt v (f y)
  nearRight : ∀ {x y}, lt x y → ∃ f z, small f ∧ lt x z ∧ lt z y ∧ f z = x
  arch : ∀ {f}, small f → ∀ x y, ∃ k, ¬ lt y (iterate f x k)

/-- Abstract jet interface. The first moment identity is local, for two states. -/
structure JetData (J : Type v) (L : Type w) where
  zero : J
  trivial : L
  pos : J → J → L
  degree : J → Int
  wt : L → Int
  diag : ∀ p, pos p p = trivial
  moment : ∀ p q, wt (pos p q) = degree q - degree p

variable {S : Type u} {J : Type v} {L : Type w}

/-- The half-open hit test is a_i < x and f x ≤ a_i.
Only indices strictly below m carry modifications. -/
structure AxiomaticShtukaCondition (s : Scale S) (j : JetData J L)
    (m : Nat) (a : Nat → S) (label : Nat → L) (T : S → J) : Prop where
  compact : ∃ l h, ∀ x, s.lt x l ∨ s.lt h x → T x = j.zero
  left_const : ∀ y, ∃ v, s.lt v y ∧ ∀ x, s.lt v x → ¬ s.lt y x → T x = T y
  sorted : ∀ {i k}, i < k → k ≤ m → s.lt (a i) (a k)
  type_ne : ∀ i, i < m → label i ≠ j.trivial
  off : ∀ {f}, s.small f → ∀ x,
    (∀ i, i < m → s.lt (a i) x → s.lt (a i) (f x)) → T (f x) = T x
  hit : ∀ {f}, s.small f → ∀ x i, i < m → s.lt (a i) x →
    ¬ s.lt (a i) (f x) → j.pos (T (f x)) (T x) = label i

namespace AxiomaticShtukaCondition
variable {s : Scale S} {j : JetData J L} {m : Nat} {a : Nat → S}
  {label : Nat → L} {T : S → J} (H : AxiomaticShtukaCondition s j m a label T)

def Band (s : Scale S) (m : Nat) (a : Nat → S) (x y : S) : Prop :=
  ∀ i, i < m → (s.lt (a i) x ↔ s.lt (a i) y)

include H

private theorem descend {x y : S} (hxy : ¬ s.lt x y) (same : Band s m a x y) :
    T x = T y := by
  obtain ⟨v, hv, localEq⟩ := H.left_const y
  obtain ⟨f, hf, close⟩ := s.nearLeft hv
  have hy : T (f y) = T y :=
    localEq _ close (fun h => s.irrefl y (s.trans h (s.shrinks hf y)))
  have safe : ∀ i, i < m → s.lt (a i) y → s.lt (a i) (f y) := by
    intro i hi h
    by_cases e : s.lt (a i) (f y)
    · exact e
    · have bad := H.hit hf y i hi h e
      rw [hy, j.diag] at bad
      exact False.elim (H.type_ne i hi bad.symm)
  have start := (s.split hv x).resolve_right hxy
  obtain ⟨k, hk⟩ := s.arch hf x y
  clear hxy
  induction k generalizing x with
  | zero => exact localEq x start hk
  | succ k ih =>
    by_cases above : s.lt y x
    · have lower := s.strict hf above
      have noHit : ∀ i, i < m → s.lt (a i) x → s.lt (a i) (f x) :=
        fun i hi hx => s.trans (safe i hi ((same i hi).mp hx)) lower
      have next : Band s m a (f x) y := by
        intro i hi
        exact ⟨fun h => (same i hi).mp (s.trans h (s.shrinks hf x)),
               fun h => s.trans (safe i hi h) lower⟩
      exact (H.off hf x noHit).symm.trans (ih next (s.trans close lower) hk)
    · exact localEq x start above

theorem piecewise {x y : S} (same : Band s m a x y) : T x = T y := by
  by_cases h : s.lt x y
  · exact (H.descend (fun r => s.irrefl x (s.trans h r))
      (fun i hi => (same i hi).symm)).symm
  · exact H.descend h same

theorem cut {i k : Nat} (hi : i < m) (hk : k ≤ m) :
    s.lt (a i) (a k) ↔ i < k := by
  constructor
  · intro h
    by_cases lt : k < i
    · exact False.elim (s.irrefl _ (s.trans h (H.sorted lt (by omega))))
    · by_cases eq : i = k
      · subst k
        exact False.elim (s.irrefl _ h)
      · omega
  · exact fun h => H.sorted h hk

theorem pathEdge (i : Nat) (hi : i < m) :
    j.pos (T (a i)) (T (a (i+1))) = label i := by
  -- Use an adjacent interval, including when the next cut is the sentinel.
  have step : s.lt (a i) (a (i+1)) := H.sorted (by omega) (by omega)
  obtain ⟨g, w, hg, hw, hw', eq⟩ := s.nearRight step
  have same : Band s m a w (a (i+1)) := by
    intro k hk
    constructor
    · exact fun h => s.trans h hw'
    · intro h
      have hki := (H.cut hk (show i+1 ≤ m by omega)).mp h
      by_cases e : k = i
      · subst k
        exact hw
      · exact s.trans (H.sorted (show k < i by omega) (by omega)) hw
  have modif := H.hit hg w i hi hw (by rw [eq] ; exact s.irrefl _)
  rwa [eq, H.piecewise same] at modif

theorem tails : T (a 0) = j.zero ∧ T (a m) = j.zero := by
  obtain ⟨l, h, outside⟩ := H.compact
  obtain ⟨x, _, xl, xa, _, _⟩ := s.outside l (a 0)
  obtain ⟨_, y, _, _, hy, ay⟩ := s.outside h (a m)
  constructor
  · refine Eq.trans (H.piecewise (y := x) ?_) (outside x (.inl xl))
    intro i hi
    exact ⟨fun e => False.elim (Nat.not_lt_zero i ((H.cut hi (Nat.zero_le m)).mp e)),
           fun e => s.trans e xa⟩
  · refine Eq.trans (H.piecewise (y := y) ?_) (outside y (.inr hy))
    intro i hi
    exact ⟨fun e => s.trans e ay, fun _ => H.sorted hi (Nat.le_refl m)⟩

theorem prefixDegree (k : Nat) (hk : k ≤ m) :
    ((List.range k).map (fun i => j.wt (label i))).sum =
      j.degree (T (a k)) - j.degree (T (a 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [← H.pathEdge k hk, j.moment]
    omega

theorem conservation :
    ((List.range m).map (fun i => j.wt (label i))).sum = 0 := by
  rw [H.prefixDegree m (Nat.le_refl m), H.tails.1, H.tails.2]
  omega

end AxiomaticShtukaCondition
end Door5
