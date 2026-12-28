import ExtremalRamsey.Counting

/-!
# The Erdős-Ko-Rado theorem

Katona's proof. Every cyclic ordering of the ground set contains at most `k` members of an
intersecting family as arcs of length `k`. Every `k`-set is an arc in the same number of orderings.
That number is never computed: it cancels.
-/

namespace ExtremalRamsey

universe u

/-! ## Permutations of a finite set -/

/-- A permutation of `Fin n`, with its inverse. It is read as a cyclic ordering: `fn i` stands at
position `i`. -/
structure Perm (n : Nat) where
  /-- The element at a position. -/
  fn : Fin n → Fin n
  /-- The position of an element. -/
  inv : Fin n → Fin n
  /-- `inv` undoes `fn`. -/
  left : ∀ i, inv (fn i) = i
  /-- `fn` undoes `inv`. -/
  right : ∀ x, fn (inv x) = x

namespace Perm
variable {n : Nat}

theorem ext {σ τ : Perm n} (h : ∀ i, σ.fn i = τ.fn i) : σ = τ := by
  obtain ⟨f, g, h1, h2⟩ := σ
  obtain ⟨f', g', h3, h4⟩ := τ
  obtain rfl : f = f' := funext h
  obtain rfl : g = g' := funext fun x => by rw [← h4 x, h1, h3]
  rfl

theorem inj (σ : Perm n) {i j : Fin n} (h : σ.fn i = σ.fn j) : i = j := by rw [← σ.left i, h, σ.left]

/-- The identity. -/
def one : Perm n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- First `σ`, then `τ`. -/
def comp (τ σ : Perm n) : Perm n where
  fn i := τ.fn (σ.fn i)
  inv x := σ.inv (τ.inv x)
  left i := by rw [τ.left, σ.left]
  right x := by rw [σ.right, τ.right]

/-- There are finitely many permutations: a permutation is determined by its graph. -/
noncomputable instance : Fintype (Perm n) :=
  Fintype.ofInjection (β := Fin n × Fin n → Prop) (fun σ p => σ.fn p.1 = p.2) fun σ _ h =>
    ext fun i => ((congrFun h (i, σ.fn i)).mp rfl).symm

/-- The image of a set of positions. -/
def image (σ : Perm n) (P : Fin n → Prop) : Fin n → Prop := fun x => P (σ.inv x)

theorem image_fn (σ : Perm n) (P : Fin n → Prop) (i : Fin n) : σ.image P (σ.fn i) ↔ P i := by
  rw [image, σ.left]

theorem card_image (σ : Perm n) (P : Fin n → Prop) : card (σ.image P) = card P :=
  Nat.le_antisymm
    (card_le_of_inj σ.inv (fun _ h => h) fun x y _ _ e => by rw [← σ.right x, e, σ.right])
    (card_le_of_inj σ.fn (fun i h => (σ.image_fn P i).2 h) fun _ _ _ _ e => σ.inj e)

/-- Sets of equal size are related by a permutation. -/
theorem exists_image_eq {A B : Fin n → Prop} (h : card A = card B) : ∃ σ : Perm n, σ.image A = B := by
  classical
  -- list the members of a set first, then the others
  have key : ∀ A : Fin n → Prop, ∃ σ : Perm n, ∀ i, A (σ.fn i) ↔ i.1 < card A := by
    intro A
    obtain ⟨l, h1, h2, h3⟩ := exists_list A
    obtain ⟨m, h4, h5, h6⟩ := exists_list fun x => ¬ A x
    have hn : (l ++ m).Nodup := List.nodup_append.2 ⟨h1, h4, by
      rintro x hx y hy rfl; exact (h6 x).1 hy ((h3 x).1 hx)⟩
    have hlen : (l ++ m).length = n := by
      rw [List.length_append, h2, h5, card_compl, size_fin]
    have hall : ∀ x, ∃ i : Fin n, (l ++ m)[i.1]'(by rw [hlen]; exact i.2) = x := fun x => by
      have : x ∈ l ++ m := List.mem_append.2 ((Classical.em (A x)).imp (h3 x).2 (h6 x).2)
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem this
      exact ⟨⟨i, by rw [← hlen]; exact hi⟩, e⟩
    refine ⟨⟨fun i => (l ++ m)[i.1]'(by rw [hlen]; exact i.2), fun x => (hall x).choose, fun i => ?_,
      fun x => (hall x).choose_spec⟩, fun i => ?_⟩
    · exact Fin.ext (hn.getElem_inj.1 (hall _).choose_spec)
    · show A ((l ++ m)[i.1]'_) ↔ _
      by_cases hi : i.1 < l.length
      · rw [List.getElem_append_left hi]
        exact ⟨fun _ => h2 ▸ hi, fun _ => (h3 _).1 (List.getElem_mem hi)⟩
      · rw [List.getElem_append_right (by omega)]
        have h7 : i.1 - l.length < m.length := by
          rw [List.length_append] at hlen; have := i.2; omega
        exact ⟨fun hA => absurd hA ((h6 _).1 (List.getElem_mem h7)), fun h => absurd h (by omega)⟩
  obtain ⟨σ, hσ⟩ := key A
  obtain ⟨τ, hτ⟩ := key B
  refine ⟨⟨fun x => τ.fn (σ.inv x), fun y => σ.fn (τ.inv y), fun x => by rw [τ.left, σ.right],
    fun y => by rw [σ.left, τ.right]⟩, funext fun y => propext ?_⟩
  show A (σ.fn (τ.inv y)) ↔ B y
  rw [hσ, h, ← hτ, τ.right]

/-- The number of permutations that move `P` onto `A` depends only on the size of the sets. -/
theorem card_image_eq {P A P' A' : Fin n → Prop} (h1 : card P = card P') (h2 : card A = card A') :
    card (fun σ : Perm n => σ.image P = A) = card fun σ : Perm n => σ.image P' = A' := by
  have key : ∀ {P A P' A' : Fin n → Prop}, card P = card P' → card A = card A' →
      card (fun σ : Perm n => σ.image P = A) ≤ card fun σ : Perm n => σ.image P' = A' := by
    intro P A P' A' h1 h2
    obtain ⟨α, hα⟩ := exists_image_eq h1.symm
    obtain ⟨β, hβ⟩ := exists_image_eq h2
    refine card_le_of_inj (fun σ => β.comp (σ.comp α)) (fun σ hσ => ?_) fun σ τ _ _ e => ext fun i => ?_
    · rw [← hβ, ← hσ, ← hα]
      rfl
    · have h := congrArg (fun ρ : Perm n => ρ.fn (α.inv i)) e
      have h : β.fn (σ.fn (α.fn (α.inv i))) = β.fn (τ.fn (α.fn (α.inv i))) := h
      rw [α.right] at h
      exact β.inj h
  exact Nat.le_antisymm (key h1 h2) (key h1.symm h2.symm)

end Perm

/-! ## Arcs -/

/-- The number of steps from position `i` forward to position `x` on a cycle of length `n`. -/
def steps {n : Nat} (i x : Fin n) : Nat := if i.1 ≤ x.1 then x.1 - i.1 else x.1 + n - i.1

/-- The arc of length `k` that starts at position `i`. -/
def arc {n : Nat} (k : Nat) (i : Fin n) : Fin n → Prop := fun x => steps i x < k

/-- The arc consists of the positions `i, i + 1, …, i + k - 1` modulo `n`. -/
theorem arc_iff {n k : Nat} (hk : k ≤ n) (i x : Fin n) : arc k i x ↔ ∃ j, j < k ∧ (i.1 + j) % n = x.1 := by
  have hi := i.2
  have hx := x.2
  constructor
  · intro h
    refine ⟨steps i x, h, ?_⟩
    unfold steps
    split
    · rw [show i.1 + (x.1 - i.1) = x.1 by omega, Nat.mod_eq_of_lt hx]
    · rw [show i.1 + (x.1 + n - i.1) = x.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · rintro ⟨j, hj, e⟩
    show steps i x < k
    unfold steps
    by_cases h : i.1 + j < n
    · rw [Nat.mod_eq_of_lt h] at e
      split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      split <;> omega

theorem card_arc {n k : Nat} (hk : k ≤ n) (i : Fin n) : card (arc k i) = k := by
  have hi := i.2
  refine Nat.le_antisymm (card_le_of_colour (steps i) (fun _ h => h) fun x y _ _ e => ?_) ?_
  · have := x.2; have := y.2
    unfold steps at e
    refine Fin.ext ?_
    split at e <;> split at e <;> omega
  · have h : card (fun _ : Fin k => True) ≤ card (arc k i) := by
      refine card_le_of_rel (fun j x => steps i x = j.1) (fun j _ => ?_) fun j j' x _ _ e e' =>
        Fin.ext (e.symm.trans e')
      have hj := j.2
      by_cases h : i.1 + j.1 < n
      · have e : steps i ⟨i.1 + j.1, h⟩ = j.1 := by
          unfold steps; split
          · show i.1 + j.1 - i.1 = _; omega
          · rename_i h'; exact absurd (show i.1 ≤ i.1 + j.1 by omega) h'
        exact ⟨_, show steps i _ < k by rw [e]; exact hj, e⟩
      · have e : steps i ⟨i.1 + j.1 - n, by omega⟩ = j.1 := by
          unfold steps; split
          · rename_i h'; have h' : i.1 ≤ i.1 + j.1 - n := h'; omega
          · show i.1 + j.1 - n + n - i.1 = _; omega
        exact ⟨_, show steps i _ < k by rw [e]; exact hj, e⟩
    rwa [card_univ, size_fin] at h

/-- If two arcs of length `k` meet, one of them starts less than `k` steps after the other. -/
theorem steps_of_meet {n k : Nat} {i j x : Fin n} (h1 : arc k i x) (h2 : arc k j x) :
    steps i j < k ∨ steps j i < k := by
  have := i.2; have := j.2; have := x.2
  have h1 : steps i x < k := h1
  have h2 : steps j x < k := h2
  unfold steps at *
  split at h1 <;> split at h2 <;> split <;> split <;> omega

/-- Steps between two positions, measured from a third one. -/
theorem steps_from {n : Nat} (a i j : Fin n) (h : steps a i ≤ steps a j) :
    steps i j = steps a j - steps a i ∧ (steps a i < steps a j → steps j i = n - (steps a j - steps a i)) := by
  have := a.2; have := i.2; have := j.2
  unfold steps at *
  split at h <;> split at h <;> split <;> split <;> omega

theorem steps_lt {n : Nat} (i x : Fin n) : steps i x < n := by
  have := i.2; have := x.2
  unfold steps
  split <;> omega

theorem steps_eq {n : Nat} {a i j : Fin n} (h : steps a i = steps a j) : i = j := by
  have := i.2; have := j.2
  unfold steps at h
  refine Fin.ext ?_
  split at h <;> split at h <;> omega

theorem steps_self {n : Nat} (a : Fin n) : steps a a = 0 := by simp [steps]

/-- **Katona's lemma for positions**: for `n ≥ 2 k`, a set of starting positions whose arcs of length
`k` pairwise intersect has at most `k` members. -/
theorem arcs_le {n k : Nat} (hn : 2 * k ≤ n) (I : Fin n → Prop)
    (hI : ∀ i j, I i → I j → ∃ x, arc k i x ∧ arc k j x) : card I ≤ k := by
  by_cases h : ∃ a, I a
  · obtain ⟨a, ha⟩ := h
    have hmeet : ∀ i j, I i → I j → steps i j < k ∨ steps j i < k := fun i j hi hj =>
      let ⟨_, h1, h2⟩ := hI i j hi hj; steps_of_meet h1 h2
    -- a start lies less than `k` steps after `a`, or less than `k` steps before it
    have hnear : ∀ i, I i → steps a i < k ∨ n - k < steps a i := by
      intro i hi
      have h1 := hmeet a i ha hi
      have h2 := steps_from a a i (by rw [steps_self]; exact Nat.zero_le _)
      rw [steps_self] at h2
      omega
    refine card_le_of_colour (fun i => if steps a i < k then steps a i else steps a i - (n - k))
      (fun i hi => ?_) fun i j hi hj e => steps_eq (a := a) ?_
    · have := hnear i hi
      have := steps_lt a i
      split <;> omega
    · -- starts with the same value differ by exactly `n - k` steps, and then the arcs are disjoint
      have h1 := hnear i hi
      have h2 := hnear j hj
      have h3 := hmeet i j hi hj
      have h4 := steps_from a i j
      have h5 := steps_from a j i
      have := steps_lt a i
      have := steps_lt a j
      split at e <;> split at e <;> omega
  · rw [card_empty fun i hi => h ⟨i, hi⟩]
    exact Nat.zero_le _

/-! ## Families -/

/-- A family of `k`-element subsets in which any two members have a common element. A member also has
to meet itself, so for `k = 0` the only such family is empty. -/
structure Intersecting {n : Nat} (k : Nat) (F : (Fin n → Prop) → Prop) : Prop where
  /-- All members have `k` elements. -/
  size_eq : ∀ A, F A → card A = k
  /-- Any two members have a common element. -/
  meets : ∀ A B, F A → F B → ∃ x, A x ∧ B x

/-- **Katona's circle lemma.** In every cyclic ordering of `n ≥ 2 k` elements, at most `k` arcs of
length `k` belong to an intersecting family. -/
theorem katona {n k : Nat} (hn : 2 * k ≤ n) {F : (Fin n → Prop) → Prop} (hF : Intersecting k F)
    (σ : Perm n) : card (fun i => F (σ.image (arc k i))) ≤ k :=
  arcs_le hn _ fun _ _ hi hj => let ⟨x, hx⟩ := hF.meets _ _ hi hj; ⟨σ.inv x, hx⟩

/-- **The Erdős-Ko-Rado theorem, cross-multiplied**: `|F| n ≤ k C(n, k)` for `n ≥ 2 k`. -/
theorem erdos_ko_rado_mul {n k : Nat} (hn : 2 * k ≤ n) {F : (Fin n → Prop) → Prop}
    (hF : Intersecting k F) : card F * n ≤ k * choose n k := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [Nat.mul_zero]; exact Nat.zero_le _
  have hk : k ≤ n := by omega
  let P : Fin n → Prop := arc k ⟨0, h0⟩
  have hP : card P = k := card_arc hk _
  -- the number of orderings that place a fixed `k`-set on a fixed arc
  let c := card fun σ : Perm n => σ.image P = P
  have hc : ∀ (i : Fin n) (A : Fin n → Prop), card A = k → card (fun σ : Perm n => σ.image (arc k i) = A) = c :=
    fun i A hA => Perm.card_image_eq ((card_arc hk i).trans hP.symm) (hA.trans hP.symm)
  have h1 : (sum fun i : Fin n => card fun σ : Perm n => F (σ.image (arc k i))) = n * (card F * c) := by
    rw [sum_congr fun i => card_preimage F (fun σ : Perm n => σ.image (arc k i)) c
      fun A hA => hc i A (hF.size_eq A hA), sum_const, size_fin]
  have h2 : size (Perm n) = choose n k * c := by
    have h := card_preimage (fun A : Fin n → Prop => card A = k) (fun σ : Perm n => σ.image P) c
      fun A hA => hc _ A hA
    rw [card_layer, size_fin] at h
    rw [← h, ← card_univ]
    exact card_congr fun σ => ⟨fun _ => (σ.card_image P).trans hP, fun _ => trivial⟩
  have h3 : (sum fun σ : Perm n => card fun i => F (σ.image (arc k i))) ≤ size (Perm n) * k := by
    rw [← sum_const]
    exact sum_mono fun σ => katona hn hF σ
  rw [double_count fun (σ : Perm n) i => F (σ.image (arc k i)), h1, h2] at h3
  have hpos : 0 < c := by
    have h : 0 < size (Perm n) := by
      rw [← card_univ]; exact card_pos.2 ⟨Perm.one, trivial⟩
    rw [h2] at h
    exact Nat.pos_of_mul_pos_left h
  refine Nat.le_of_mul_le_mul_right (c := c) ?_ hpos
  calc card F * n * c = n * (card F * c) := by ac_rfl
    _ ≤ choose n k * c * k := h3
    _ = k * choose n k * c := by ac_rfl

/-- **The Erdős-Ko-Rado theorem**: for `k ≥ 1` and `n ≥ 2 k`, an intersecting family of `k`-element
subsets of an `n`-element set has at most `C(n - 1, k - 1)` members. -/
theorem erdos_ko_rado {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k ≤ n) {F : (Fin n → Prop) → Prop}
    (hF : Intersecting k F) : card F ≤ choose (n - 1) (k - 1) := by
  have h := erdos_ko_rado_mul hn hF
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← succ_mul_choose m j, Nat.mul_comm (m + 1)] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos m)

/-! ## Sharpness -/

/-- The `k`-element subsets that contain `x`. -/
def star {n : Nat} (k : Nat) (x : Fin n) : (Fin n → Prop) → Prop := fun A => card A = k ∧ A x

theorem star_intersecting {n k : Nat} (x : Fin n) : Intersecting k (star k x) :=
  ⟨fun _ h => h.1, fun _ _ h h' => ⟨x, h.2, h'.2⟩⟩

/-- Every element lies in the same number of `k`-element subsets. -/
theorem card_star_eq {n k : Nat} (x y : Fin n) : card (star k x) = card (star k y) := by
  have key : ∀ x y : Fin n, card (star k x) ≤ card (star k y) := by
    intro x y
    obtain ⟨σ, hσ⟩ := Perm.exists_image_eq (A := fun z => z = x) (B := fun z => z = y)
      ((card_eq_one x).trans (card_eq_one y).symm)
    have hy : σ.inv y = x := (congrFun hσ y).mpr rfl
    refine card_le_of_inj σ.image (fun A hA => ⟨(σ.card_image A).trans hA.1, ?_⟩) fun A B _ _ e =>
      funext fun z => ?_
    · show A (σ.inv y)
      rw [hy]; exact hA.2
    · have := congrFun e (σ.fn z)
      simpa only [Perm.image, σ.left] using this
  exact Nat.le_antisymm (key x y) (key y x)

/-- **The star has exactly `C(n - 1, k - 1)` members**, for all `k ≥ 1`. -/
theorem card_star {n k : Nat} (hk : 1 ≤ k) (x : Fin n) : card (star k x) = choose (n - 1) (k - 1) := by
  have h1 : (sum fun y : Fin n => card fun A => star k y A) = n * card (star k x) := by
    rw [sum_congr fun y => card_star_eq y x, sum_const, size_fin]
  have h2 : (sum fun y : Fin n => card fun A => star k y A) = k * choose n k := by
    classical
    rw [double_count fun (y : Fin n) A => star k y A]
    have h3 := card_layer (Fin n) k
    rw [size_fin] at h3
    rw [← h3, ← sum_ite_const]
    refine sum_congr fun A => ?_
    by_cases h : card A = k
    · simp only [star, h, true_and, ↓reduceIte]
    · simp only [star, h, false_and, ↓reduceIte]
      exact card_empty fun _ h => h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from Nat.lt_of_le_of_lt (Nat.zero_le _) x.2)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [h1, ← succ_mul_choose m j] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h2

/-- **The largest intersecting family of `k`-subsets has `C(n - 1, k - 1)` members** when `k ≥ 1` and
`n ≥ 2 k`. -/
theorem erdos_ko_rado_extremal {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsGreatest (fun m => ∃ F : (Fin n → Prop) → Prop, Intersecting k F ∧ card F = m)
      (choose (n - 1) (k - 1)) :=
  ⟨⟨_, star_intersecting ⟨0, by omega⟩, card_star hk _⟩, fun _ ⟨_, hF, e⟩ => e ▸ erdos_ko_rado hk hn hF⟩

/-! ## Outside the range -/

/-- For `n < 2 k` any two `k`-element subsets meet. -/
theorem full_intersecting {n k : Nat} (hn : n < 2 * k) :
    Intersecting k fun A : Fin n → Prop => card A = k := by
  refine ⟨fun _ h => h, fun A B hA hB => Classical.byContradiction fun h => ?_⟩
  have h1 := card_or_disjoint (s := A) (t := B) fun x hx hx' => h ⟨x, hx, hx'⟩
  have h2 := card_le_size fun x => A x ∨ B x
  rw [size_fin] at h2
  omega

/-- **The obstruction**: for `k < n < 2 k` the family of all `k`-subsets is intersecting and has more
than `C(n - 1, k - 1)` members. The excess is `C(n - 1, k)`. -/
theorem full_family_exceeds {n k : Nat} (h1 : k < n) (h2 : n < 2 * k) :
    Intersecting k (fun A : Fin n → Prop => card A = k) ∧
      card (fun A : Fin n → Prop => card A = k) = choose (n - 1) (k - 1) + choose (n - 1) k ∧
      choose (n - 1) (k - 1) < card fun A : Fin n → Prop => card A = k := by
  have h : card (fun A : Fin n → Prop => card A = k) = choose (n - 1) (k - 1) + choose (n - 1) k := by
    rw [card_layer, size_fin]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rfl
  refine ⟨full_intersecting h2, h, ?_⟩
  have := choose_pos (show k ≤ n - 1 by omega)
  omega

/-- For `n < 2 k` the largest intersecting family has `C(n, k)` members. -/
theorem full_family_extremal {n k : Nat} (hn : n < 2 * k) :
    IsGreatest (fun m => ∃ F : (Fin n → Prop) → Prop, Intersecting k F ∧ card F = m) (choose n k) := by
  have h : card (fun A : Fin n → Prop => card A = k) = choose n k := by rw [card_layer, size_fin]
  refine ⟨⟨_, full_intersecting hn, h⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact h ▸ card_mono hF.size_eq

/-- **The exact range of the bound.** For `k ≥ 1`, every intersecting family of `k`-subsets has at most
`C(n - 1, k - 1)` members exactly when `n ≥ 2 k` or `n ≤ k`. -/
theorem erdos_ko_rado_iff {n k : Nat} (hk : 1 ≤ k) :
    (∀ F : (Fin n → Prop) → Prop, Intersecting k F → card F ≤ choose (n - 1) (k - 1)) ↔
      2 * k ≤ n ∨ n ≤ k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    obtain ⟨h1, _, h2⟩ := full_family_exceeds (n := n) (k := k) (by omega) (by omega)
    exact absurd (h _ h1) (Nat.not_le.2 h2)
  · rintro (h | h) F hF
    · exact erdos_ko_rado hk h hF
    · have h1 := card_mono hF.size_eq
      rw [card_layer, size_fin] at h1
      refine Nat.le_trans h1 ?_
      rcases Nat.lt_or_ge n k with h | h'
      · rw [choose_eq_zero h]; exact Nat.zero_le _
      · obtain rfl : n = k := Nat.le_antisymm h h'
        rw [choose_self, choose_self]
        exact Nat.le_refl _

/-- For `k = 0` an intersecting family is empty: the empty set does not meet itself. -/
theorem intersecting_zero {n : Nat} {F : (Fin n → Prop) → Prop} (hF : Intersecting 0 F) : card F = 0 :=
  card_empty fun A hA => by
    obtain ⟨x, hx, _⟩ := hF.meets A A hA hA
    have := card_pos.2 ⟨x, hx⟩
    rw [hF.size_eq A hA] at this
    omega

end ExtremalRamsey
