import DiscreteGeometryConvexity.Sum

/-!
# Affine dependence, Radon, Carathéodory and Helly in every dimension

All coordinates and all weights are rational. The dimension `d` is arbitrary.
-/

namespace DiscreteGeometryConvexity

/-! ## Combinations -/

/-- `c` is a linear dependence of the vectors `p`: the combination is zero and `c` is not. -/
def LinDep {m d : Nat} (p : Fin m → Vec d) (c : Fin m → Rat) : Prop :=
  (∃ j, c j ≠ 0) ∧ ∀ k, sum m (fun j => c j * p j k) = 0

/-- `c` is an affine dependence of the points `p`: a linear dependence with coefficient sum zero. -/
def AffDep {m d : Nat} (p : Fin m → Vec d) (c : Fin m → Rat) : Prop :=
  LinDep p c ∧ sum m c = 0

/-- `x` is the affine combination of the points `p` with the coefficients `l`. -/
def AffComb {m d : Nat} (p : Fin m → Vec d) (l : Fin m → Rat) (x : Vec d) : Prop :=
  sum m l = 1 ∧ ∀ k, sum m (fun j => l j * p j k) = x k

/-- `x` is the convex combination of the points `p` with the weights `l`. -/
def ConvComb {m d : Nat} (p : Fin m → Vec d) (l : Fin m → Rat) (x : Vec d) : Prop :=
  (∀ j, 0 ≤ l j) ∧ AffComb p l x

/-- `x` lies in the convex hull of the points `p j` with `S j`. -/
def InHullOn {m d : Nat} (p : Fin m → Vec d) (S : Fin m → Prop) (x : Vec d) : Prop :=
  ∃ l, ConvComb p l x ∧ ∀ j, ¬ S j → l j = 0

/-- `x` lies in the convex hull of all points `p j`. -/
def InHull {m d : Nat} (p : Fin m → Vec d) (x : Vec d) : Prop := ∃ l, ConvComb p l x

/-- A set that contains the segment between any two of its points. -/
def Convex {d : Nat} (C : Vec d → Prop) : Prop :=
  ∀ x y t, C x → C y → 0 ≤ t → t ≤ 1 → C fun k => t * x k + (1 - t) * y k

/-! ## Linear and affine dependence -/

/-- **More vectors than coordinates are linearly dependent.** The proof is Gaussian elimination: a
vector with nonzero first coordinate clears that coordinate in all others. -/
theorem exists_linDep : ∀ {d m : Nat} (p : Fin m → Vec d), d < m → ∃ c, LinDep p c
  | 0, m, p, h => ⟨fun _ => 1, ⟨⟨0, h⟩, show (1 : Rat) ≠ 0 by decide⟩, fun k => k.elim0⟩
  | d + 1, 0, _, h => absurd h (by omega)
  | d + 1, m + 1, p, h => by
    by_cases h0 : ∀ j, p j 0 = 0
    · obtain ⟨c, hc, hs⟩ := exists_linDep (fun j k => p j (Fin.succ k)) (show d < m + 1 by omega)
      refine ⟨c, hc, fun k => Fin.cases ?_ (fun k => hs k) k⟩
      exact sum_eq_zero fun j => by rw [h0 j, Rat.mul_zero]
    · obtain ⟨a, ha⟩ := Classical.not_forall.1 h0
      obtain ⟨c, ⟨j, hj⟩, hs⟩ := exists_linDep
        (fun (j : Fin m) (k : Fin d) => p (skip a j) k.succ - p (skip a j) 0 * (p a 0)⁻¹ * p a k.succ)
        (show d < m by omega)
      let c0 := -(sum m fun j => c j * p (skip a j) 0) * (p a 0)⁻¹
      let c' : Fin (m + 1) → Rat := fun i => if h : i = a then c0 else c (Classical.choose (exists_skip a i h))
      have hc0 : c' a = c0 := by simp only [c', dite_true]
      have hc1 : ∀ i, c' (skip a i) = c i := fun i => by
        have hne := skip_ne a i
        simp only [c', hne, dite_false]
        exact congrArg c (skip_inj a (Classical.choose_spec (exists_skip a (skip a i) hne)))
      have hinv : (p a 0)⁻¹ * p a 0 = 1 := Rat.inv_mul_cancel _ ha
      refine ⟨c', ⟨skip a j, by rw [hc1]; exact hj⟩, fun k => ?_⟩
      rw [sum_skip a, hc0]
      simp only [hc1]
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [c0]; rw [Rat.mul_assoc, hinv]; grind
      · have := hs k
        simp only [c0]
        rw [← this, Rat.mul_assoc, show ∀ x y : Rat, -x * y + (sum m fun i => c i * p (skip a i) k.succ)
          = (sum m fun i => c i * p (skip a i) k.succ) - x * y from fun x y => by grind, ← sum_mul_right, ← sum_sub]
        exact sum_congr fun i => by grind

/-- The point `x` with an extra first coordinate `1`. -/
def lift {d : Nat} (a : Rat) (x : Vec d) : Vec (d + 1) := Fin.cases a x

theorem lift_zero {d : Nat} (a : Rat) (x : Vec d) : lift a x 0 = a := rfl
theorem lift_succ {d : Nat} (a : Rat) (x : Vec d) (k : Fin d) : lift a x k.succ = x k := rfl

theorem dot_lift {d : Nat} (a b : Rat) (x y : Vec d) : dot (lift a x) (lift b y) = a * b + dot x y := rfl

/-- **Affine dependence lemma.** Any `m > d + 1` points in dimension `d` are affinely dependent. -/
theorem exists_affDep {d m : Nat} (p : Fin m → Vec d) (h : d + 1 < m) : ∃ c, AffDep p c := by
  obtain ⟨c, hc, hs⟩ := exists_linDep (fun j => lift 1 (p j)) h
  refine ⟨c, ⟨hc, fun k => hs k.succ⟩, ?_⟩
  rw [← hs 0]; exact sum_congr fun j => (Rat.mul_one _).symm

/-! ## Radon -/

/-- The positive part. -/
def pos (a : Rat) : Rat := if 0 < a then a else 0

theorem pos_nonneg (a : Rat) : 0 ≤ pos a := by unfold pos; split <;> grind
theorem pos_sub (a : Rat) : pos a - pos (-a) = a := by unfold pos; split <;> split <;> grind
theorem pos_of {a : Rat} (h : 0 < a) : pos a = a := by simp [pos, h]
theorem pos_eq_zero {a : Rat} (h : ¬ 0 < a) : pos a = 0 := by simp [pos, h]

/-- An affine dependence has a positive coefficient. -/
theorem exists_pos_of_sum_zero {m : Nat} {c : Fin m → Rat} (hne : ∃ j, c j ≠ 0) (hs : sum m c = 0) :
    ∃ j, 0 < c j := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨j, hj⟩ := hne
  have hle : ∀ i, 0 ≤ -c i := fun i => by have := fun g => h ⟨i, g⟩; grind
  have := eq_zero_of_sum_eq_zero hle (by rw [sum_neg, hs]; grind) j
  grind

/-- Dividing nonnegative weights by their sum gives a convex combination. -/
theorem convComb_normalize {m d : Nat} {p : Fin m → Vec d} {l : Fin m → Rat} (hl : ∀ j, 0 ≤ l j)
    (hs : 0 < sum m l) :
    ConvComb p (fun j => (sum m l)⁻¹ * l j) (fun k => (sum m l)⁻¹ * sum m fun j => l j * p j k) := by
  refine ⟨fun j => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hs)) (hl j), ?_, fun k => ?_⟩
  · rw [sum_mul_left, Rat.inv_mul_cancel _ (by grind)]
  · exact (sum_congr fun j => Rat.mul_assoc _ _ _).trans (sum_mul_left _ _ _)

/-- An affine dependence splits the points into two parts whose hulls meet. -/
theorem radon_of_affDep {d m : Nat} {p : Fin m → Vec d} {c : Fin m → Rat} (h : AffDep p c) :
    (∃ j, 0 < c j) ∧ (∃ j, ¬ 0 < c j) ∧
      ∃ x, InHullOn p (fun j => 0 < c j) x ∧ InHullOn p (fun j => ¬ 0 < c j) x := by
  obtain ⟨⟨hne, hp⟩, hs⟩ := h
  have h1 := exists_pos_of_sum_zero hne hs
  have h2 : ∃ j, 0 < -c j := exists_pos_of_sum_zero
    (by obtain ⟨j, hj⟩ := hne; exact ⟨j, by grind⟩) (by rw [sum_neg, hs]; grind)
  have e1 : sum m (fun j => pos (c j)) = sum m (fun j => pos (-c j)) := by
    have : sum m (fun j => pos (c j) - pos (-c j)) = 0 := by rw [← hs]; exact sum_congr fun j => pos_sub _
    rw [sum_sub] at this; grind
  have e2 : ∀ k, sum m (fun j => pos (c j) * p j k) = sum m (fun j => pos (-c j) * p j k) := fun k => by
    have : sum m (fun j => pos (c j) * p j k - pos (-c j) * p j k) = 0 := by
      rw [← hp k]; exact sum_congr fun j => by have := pos_sub (c j); grind
    rw [sum_sub] at this; grind
  have hpos : 0 < sum m (fun j => pos (c j)) := by
    obtain ⟨j, hj⟩ := h1
    have := le_sum (f := fun j => pos (c j)) (fun j => pos_nonneg _) j
    simp only [pos_of hj] at this; grind
  refine ⟨h1, ?_, _, ⟨_, convComb_normalize (fun j => pos_nonneg _) hpos, fun j hj => ?_⟩,
    ⟨fun j => (sum m fun j => pos (-c j))⁻¹ * pos (-c j), ?_, fun j hj => ?_⟩⟩
  · obtain ⟨j, hj⟩ := h2; exact ⟨j, by grind⟩
  · simp only [pos_eq_zero hj, Rat.mul_zero]
  · simp only [e1, e2]
    exact convComb_normalize (fun j => pos_nonneg _) (e1 ▸ hpos)
  · have : ¬ 0 < -c j := by have := Classical.not_not.1 hj; grind
    simp only [pos_eq_zero this, Rat.mul_zero]

/-- **Radon's theorem.** Any `m ≥ d + 2` points in dimension `d` split into two nonempty parts whose
convex hulls meet. -/
theorem radon {d m : Nat} (p : Fin m → Vec d) (h : d + 2 ≤ m) :
    ∃ S : Fin m → Prop, (∃ j, S j) ∧ (∃ j, ¬ S j) ∧
      ∃ x, InHullOn p S x ∧ InHullOn p (fun j => ¬ S j) x := by
  obtain ⟨c, hc⟩ := exists_affDep p h
  exact ⟨_, radon_of_affDep hc⟩

/-! ## The standard simplex -/

/-- The vertices of the standard simplex: the origin and the `d` unit vectors. -/
def simplex (d : Nat) : Fin (d + 1) → Vec d := Fin.cases (fun _ => 0) fun i k => delta i k

theorem simplex_comb {d : Nat} (l : Fin (d + 1) → Rat) (k : Fin d) :
    sum (d + 1) (fun j => l j * simplex d j k) = l k.succ := by
  rw [sum]
  show l 0 * 0 + sum d (fun i => l i.succ * delta i k) = _
  rw [sum_delta k fun i => l i.succ]; grind

/-- Affine coordinates with respect to the simplex are unique. -/
theorem simplex_unique {d : Nat} {l r : Fin (d + 1) → Rat} {x : Vec d} (hl : AffComb (simplex d) l x)
    (hr : AffComb (simplex d) r x) (j : Fin (d + 1)) : l j = r j := by
  have hk : ∀ k : Fin d, l k.succ = r k.succ := fun k => by
    rw [← simplex_comb l k, ← simplex_comb r k, hl.2 k, hr.2 k]
  refine Fin.cases ?_ hk j
  have h1 := hl.1; have h2 := hr.1
  rw [sum] at h1 h2
  rw [sum_congr hk] at h1; grind

/-- **The affine dependence lemma is sharp.** The `d + 1` corners of the simplex are affinely independent. -/
theorem affDep_sharp (d : Nat) : ¬ ∃ c, AffDep (simplex d) c := by
  rintro ⟨c, ⟨⟨j, hj⟩, hp⟩, hs⟩
  have hk : ∀ k : Fin d, c k.succ = 0 := fun k => by rw [← simplex_comb c k, hp k]
  refine hj (Fin.cases ?_ hk j)
  rw [sum, sum_eq_zero hk] at hs; grind

/-- Unique affine coordinates exclude Radon partitions. -/
theorem no_radon_of_unique {m d : Nat} {p : Fin m → Vec d}
    (hu : ∀ l r x, AffComb p l x → AffComb p r x → ∀ j, l j = r j)
    {S T : Fin m → Prop} (hST : ∀ j, ¬ (S j ∧ T j)) : ¬ ∃ x, InHullOn p S x ∧ InHullOn p T x := by
  rintro ⟨x, ⟨l, hl, hS⟩, r, hr, hT⟩
  have h0 : ∀ j, l j = 0 := fun j => by
    by_cases h : S j
    · rw [hu l r x hl.2 hr.2 j]; exact hT j fun g => hST j ⟨h, g⟩
    · exact hS j h
  have := hl.2.1
  rw [sum_eq_zero h0] at this
  exact absurd this (by decide)

/-- **Radon's theorem is sharp.** Disjoint sets of vertices of the simplex have disjoint hulls. -/
theorem radon_sharp {d : Nat} {S T : Fin (d + 1) → Prop} (hST : ∀ j, ¬ (S j ∧ T j)) :
    ¬ ∃ x, InHullOn (simplex d) S x ∧ InHullOn (simplex d) T x :=
  no_radon_of_unique (fun _ _ _ => simplex_unique) hST

/-! ## Carathéodory -/

/-- One point can be left out when there are more than `d + 1`. -/
theorem caratheodory_step {d m : Nat} (p : Fin (m + 1) → Vec d) (h : d + 1 ≤ m) {x : Vec d}
    (hx : InHull p x) : ∃ j, InHull (fun i => p (skip j i)) x := by
  obtain ⟨l, hl0, hl1, hlx⟩ := hx
  obtain ⟨c, ⟨hne, hcp⟩, hcs⟩ := exists_affDep p (show d + 1 < m + 1 by omega)
  obtain ⟨j, hj, hmin⟩ := exists_min (fun j => 0 < c j) (fun j => l j * (c j)⁻¹)
    (exists_pos_of_sum_zero hne hcs)
  let t := l j * (c j)⁻¹
  have ht : 0 ≤ t := Rat.mul_nonneg (hl0 j) (Rat.le_of_lt (Rat.inv_pos.2 hj))
  have hj0 : l j - t * c j = 0 := by
    have := Rat.inv_mul_cancel (c j) (by grind)
    simp only [t]; rw [Rat.mul_assoc, this]; grind
  have hsub : ∀ f : Fin (m + 1) → Rat, sum (m + 1) (fun i => c i * f i) = 0 →
      sum m (fun i => (l (skip j i) - t * c (skip j i)) * f (skip j i)) = sum (m + 1) fun i => l i * f i := by
    intro f hf
    have e := sum_skip j fun i => (l i - t * c i) * f i
    rw [hj0] at e
    have e2 : sum (m + 1) (fun i => (l i - t * c i) * f i)
        = sum (m + 1) (fun i => l i * f i) - t * sum (m + 1) (fun i => c i * f i) := by
      rw [← sum_mul_left, ← sum_sub]; exact sum_congr fun i => by grind
    rw [hf] at e2; grind
  refine ⟨j, fun i => l (skip j i) - t * c (skip j i), fun i => ?_, ?_, fun k => ?_⟩
  · have h1 := hl0 (skip j i)
    by_cases hc : 0 < c (skip j i)
    · have h2 := hmin (skip j i) hc
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hc)
      rw [Rat.mul_assoc (l (skip j i)), Rat.inv_mul_cancel _ (by grind)] at h3
      simp only [t]; grind
    · have := Rat.mul_nonneg ht (show 0 ≤ -c (skip j i) by grind)
      grind
  · have := hsub (fun _ => 1) (by simpa only [Rat.mul_one] using hcs)
    simp only [Rat.mul_one] at this
    rw [this, hl1]
  · rw [hsub (fun i => p i k) (hcp k), hlx k]

/-- **Carathéodory's theorem.** A point in the hull of `m` points lies in the hull of at most `d + 1`
of them. -/
theorem caratheodory {d : Nat} : ∀ {m : Nat} (p : Fin m → Vec d) {x : Vec d}, InHull p x →
    ∃ n, n ≤ d + 1 ∧ ∃ f : Fin n → Fin m, (∀ a b, f a = f b → a = b) ∧ InHull (fun i => p (f i)) x
  | 0, _, _, hx => ⟨0, by omega, id, fun _ _ h => h, hx⟩
  | m + 1, p, x, hx => by
    by_cases h : m + 1 ≤ d + 1
    · exact ⟨m + 1, h, id, fun _ _ h => h, hx⟩
    · obtain ⟨j, hj⟩ := caratheodory_step p (by omega) hx
      obtain ⟨n, hn, f, hf, hx'⟩ := caratheodory (fun i => p (skip j i)) hj
      exact ⟨n, hn, fun i => skip j (f i), fun a b e => hf a b (skip_inj j e), hx'⟩

/-- The barycentre of the standard simplex. -/
def barycentre (d : Nat) : Vec d := fun _ => ((d + 1 : Nat) : Rat)⁻¹

theorem sum_const : ∀ (n : Nat) (a : Rat), sum n (fun _ => a) = (n : Rat) * a
  | 0, a => by simp only [sum]; exact (Rat.zero_mul a).symm
  | n + 1, a => by rw [sum, sum_const n a, Rat.natCast_add, Rat.natCast_ofNat]; grind

/-- The barycentre has the equal weights `1 / (d + 1)`. -/
theorem barycentre_comb (d : Nat) :
    ConvComb (simplex d) (fun _ => ((d + 1 : Nat) : Rat)⁻¹) (barycentre d) := by
  have hp : (0 : Rat) < ((d + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos d
  refine ⟨fun _ => Rat.le_of_lt (Rat.inv_pos.2 hp), ?_, fun k => simplex_comb _ k⟩
  rw [sum_const, Rat.mul_inv_cancel _ (by grind)]

/-- A map from fewer to more indices leaves out an index. -/
theorem exists_not_mem_range {n m : Nat} (f : Fin n → Fin m) (h : n < m) : ∃ j, ∀ i, f i ≠ j := by
  obtain ⟨c, ⟨j, hj⟩, hs⟩ := exists_linDep (fun (j : Fin m) (i : Fin n) => delta j (f i)) h
  exact ⟨j, fun i e => hj (by rw [← e, ← sum_delta (f i) c]; exact hs i)⟩

/-- Weights on chosen points give weights on all points. -/
theorem push_convComb {n m d : Nat} {p : Fin m → Vec d} (f : Fin n → Fin m) {r : Fin n → Rat} {x : Vec d}
    (h : ConvComb (fun i => p (f i)) r x) :
    ConvComb p (fun j => sum n fun i => r i * delta j (f i)) x := by
  have key : ∀ g : Fin m → Rat, sum m (fun j => (sum n fun i => r i * delta j (f i)) * g j)
      = sum n fun i => r i * g (f i) := fun g => by
    simp only [← sum_mul_right]
    rw [sum_comm]
    refine sum_congr fun i => ?_
    rw [← sum_delta (f i) g, ← sum_mul_left]; exact sum_congr fun j => by grind
  refine ⟨fun j => sum_nonneg fun i => Rat.mul_nonneg (h.1 i) ?_, ?_, fun k => ?_⟩
  · unfold delta; split <;> decide
  · have := key fun _ => 1
    simp only [Rat.mul_one] at this
    rw [this]; exact h.2.1
  · rw [key]; exact h.2.2 k

/-- **Carathéodory's theorem is sharp.** The barycentre of the simplex is in no hull of `d` or fewer
vertices, repeated or not. -/
theorem caratheodory_sharp {d n : Nat} (hn : n ≤ d) (f : Fin n → Fin (d + 1)) :
    ¬ InHull (fun i => simplex d (f i)) (barycentre d) := by
  rintro ⟨r, hr⟩
  obtain ⟨j, hj⟩ := exists_not_mem_range f (show n < d + 1 by omega)
  have h := simplex_unique (push_convComb f hr).2 (barycentre_comb d).2 j
  rw [sum_eq_zero fun i => by rw [delta_ne fun e => hj i e.symm, Rat.mul_zero]] at h
  have hp : (0 : Rat) < ((d + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos d
  have := Rat.inv_pos.2 hp
  grind

/-! ## Helly -/

/-- A convex set contains every convex combination of its points. -/
theorem Convex.comb {d : Nat} {C : Vec d → Prop} (hC : Convex C) : ∀ {m : Nat} {p : Fin m → Vec d}
    {l : Fin m → Rat} {x : Vec d}, ConvComb p l x → (∀ j, l j ≠ 0 → C (p j)) → C x
  | 0, _, _, _, h, _ => absurd h.2.1 (by simp only [sum]; decide)
  | m + 1, p, l, x, ⟨h0, h1, hx⟩, hp => by
    rw [sum] at h1
    have ht0 := h0 0
    have hr0 := sum_nonneg (f := fun i : Fin m => l i.succ) fun i => h0 i.succ
    by_cases hs : 0 < sum m fun i => l i.succ
    · have hy := hC.comb (convComb_normalize (p := fun i : Fin m => p i.succ) (fun i => h0 i.succ) hs)
        fun j hj => hp j.succ fun e => hj (by simp only [e, Rat.mul_zero])
      have hcancel := Rat.mul_inv_cancel (sum m fun i => l i.succ) (by grind)
      have hsum : sum m (fun i => l i.succ) = 1 - l 0 := by grind
      by_cases hl : l 0 = 0
      · have : x = fun k => (sum m fun i => l i.succ)⁻¹ * sum m fun j => l j.succ * p j.succ k := by
          funext k
          rw [← hx k, sum, hl, hsum, hl]
          rw [show (1 - 0 : Rat)⁻¹ = 1 by decide +kernel]; grind
        rw [this]; exact hy
      · have := hC (p 0) _ (l 0) (hp 0 hl) hy ht0 (by grind)
        refine cast (congrArg C ?_) this
        funext k
        show l 0 * p 0 k + (1 - l 0) * (_ * _) = _
        rw [← hx k, sum, ← hsum, ← Rat.mul_assoc, hcancel, Rat.one_mul]
    · have hz : sum m (fun i => l i.succ) = 0 := by grind
      have hl : l 0 = 1 := by grind
      have : x = p 0 := by
        funext k
        rw [← hx k, sum, hl, sum_eq_zero fun i => by
          rw [eq_zero_of_sum_eq_zero (f := fun i : Fin m => l i.succ) (fun i => h0 i.succ) hz i, Rat.zero_mul]]
        grind
      rw [this]; exact hp 0 (by rw [hl]; decide)

/-- The step of Helly's theorem: a point for every family with one set left out gives a common point. -/
theorem helly_step {d n : Nat} (hn : d + 2 ≤ n) {C : Fin n → Vec d → Prop} (hC : ∀ i, Convex (C i))
    (x : Fin n → Vec d) (hx : ∀ j i, i ≠ j → C i (x j)) : ∃ z, ∀ i, C i z := by
  obtain ⟨S, _, _, z, ⟨l, hl, hlS⟩, r, hr, hrS⟩ := radon x hn
  refine ⟨z, fun i => ?_⟩
  by_cases h : S i
  · exact (hC i).comb hr fun j hj => hx j i fun e => hj (hrS j fun g => g (e ▸ h))
  · exact (hC i).comb hl fun j hj => hx j i fun e => hj (hlS j fun g => h (e ▸ g))

/-- **Helly's theorem.** If every `d + 1` members of a finite family of at least `d + 1` convex sets
have a common point, then all members have a common point. -/
theorem helly {d : Nat} : ∀ {n : Nat} (_ : d + 1 ≤ n) {C : Fin n → Vec d → Prop} (_ : ∀ i, Convex (C i))
    (_ : ∀ f : Fin (d + 1) → Fin n, (∀ a b, f a = f b → a = b) → ∃ x, ∀ i, C (f i) x), ∃ x, ∀ i, C i x
  | 0, hn, _, _, _ => absurd hn (by omega)
  | n + 1, hn, C, hC, h => by
    by_cases e : n = d
    · subst e; exact h id fun _ _ h => h
    · have hj : ∀ j, ∃ x, ∀ i, C (skip j i) x := fun j =>
        helly (show d + 1 ≤ n by omega) (fun i => hC (skip j i)) fun f hf =>
          h (fun i => skip j (f i)) fun a b e => hf a b (skip_inj j e)
      refine helly_step (show d + 2 ≤ n + 1 by omega) hC (fun j => Classical.choose (hj j)) fun j i hij => ?_
      obtain ⟨k, rfl⟩ := exists_skip j i hij
      exact Classical.choose_spec (hj j) k

/-- The facet of the simplex opposite to vertex `i`: points whose `i`-th weight is zero. -/
def facet (d : Nat) (i : Fin (d + 1)) (x : Vec d) : Prop := ∃ l, ConvComb (simplex d) l x ∧ l i = 0

theorem facet_convex (d : Nat) (i : Fin (d + 1)) : Convex (facet d i) := by
  rintro x y t ⟨l, ⟨hl0, hl1, hlx⟩, hli⟩ ⟨r, ⟨hr0, hr1, hry⟩, hri⟩ ht0 ht1
  have key : ∀ g : Fin (d + 1) → Rat, sum (d + 1) (fun j => (t * l j + (1 - t) * r j) * g j)
      = t * sum (d + 1) (fun j => l j * g j) + (1 - t) * sum (d + 1) (fun j => r j * g j) := fun g => by
    rw [← sum_mul_left, ← sum_mul_left, ← sum_add]; exact sum_congr fun j => by grind
  refine ⟨fun j => t * l j + (1 - t) * r j, ⟨fun j => ?_, ?_, fun k => ?_⟩, ?_⟩
  · have := Rat.mul_nonneg ht0 (hl0 j)
    have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (hr0 j)
    grind
  · have := key fun _ => 1
    simp only [Rat.mul_one] at this
    rw [this, hl1, hr1]; grind
  · rw [key, hlx k, hry k]
  · show t * l i + (1 - t) * r i = 0
    rw [hli, hri]; grind

/-- **Helly's theorem is sharp.** The `d + 1` facets of the simplex are convex. All of them except
one always have a common point, and all of them together have none. -/
theorem helly_sharp (d : Nat) : (∀ i, Convex (facet d i)) ∧
    (∀ j, ∃ x, ∀ i, i ≠ j → facet d i x) ∧ ¬ ∃ x, ∀ i, facet d i x := by
  refine ⟨facet_convex d, fun j => ⟨simplex d j, fun i hi => ⟨fun i => delta i j, ⟨fun i => ?_, ?_, fun k => ?_⟩,
    delta_ne hi⟩⟩, ?_⟩
  · show 0 ≤ delta i j
    unfold delta; split <;> decide
  · rw [sum_single j _ fun i hi => delta_ne hi, delta_self]
  · rw [← sum_delta j fun i => simplex d i k]; exact sum_congr fun i => Rat.mul_comm _ _
  · rintro ⟨x, hx⟩
    obtain ⟨l, hl, _⟩ := hx 0
    have h0 : ∀ i, l i = 0 := fun i => by
      obtain ⟨r, hr, hi⟩ := hx i
      rw [simplex_unique hl.2 hr.2 i, hi]
    have := hl.2.1
    rw [sum_eq_zero h0] at this
    exact absurd this (by decide)

/-- Every subfamily of at most `d` facets has a common point. -/
theorem helly_sharp_subfamily {d n : Nat} (hn : n ≤ d) (f : Fin n → Fin (d + 1)) :
    ∃ x, ∀ i, facet d (f i) x := by
  obtain ⟨j, hj⟩ := exists_not_mem_range f (show n < d + 1 by omega)
  obtain ⟨x, hx⟩ := (helly_sharp d).2.1 j
  exact ⟨x, fun i => hx (f i) (hj i)⟩

end DiscreteGeometryConvexity
