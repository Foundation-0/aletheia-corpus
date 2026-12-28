import CodingHomology.Linear
/-
Dimension of subspaces and of quotients, rank, kernel and orthogonal complement.
A subspace is a predicate on vectors. Its dimension is the number of columns of an injective matrix with that image.
-/
namespace CodingHomology

section Dimension
variable {K : Type} [Field K] {m n p : Nat}

/-- `y` is an image of `A`, a combination of the columns. -/
def Im (A : Mat K m n) (y : Vec K m) : Prop := ∃ x, mv A x = y

/-- `x` is sent to 0 by `A`. -/
def Ker (A : Mat K m n) (x : Vec K n) : Prop := mv A x = 0

/-- Closed under sums and multiples. -/
structure Subspace (S : Vec K n → Prop) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x + y)
  scale : ∀ (c : K) {x}, S x → S (c ∙ x)

theorem Subspace.sub {S : Vec K n → Prop} (h : Subspace S) {x y : Vec K n} (hx : S x) (hy : S y) : S (x - y) := by
  have := h.add hx (h.scale (-1) hy)
  rwa [neg_one_scale, show x + -y = x - y from funext fun i => by simp only [add_at, neg_at, sub_at]; grind] at this

theorem im_subspace (A : Mat K m n) : Subspace (Im A) where
  zero := ⟨0, mv_zero A⟩
  add := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, mv_add A x y⟩
  scale := by rintro c _ ⟨x, rfl⟩; exact ⟨c ∙ x, mv_scale A c x⟩

theorem ker_subspace (A : Mat K m n) : Subspace (Ker A) where
  zero := mv_zero A
  add := by intro x y hx hy; unfold Ker at *; rw [mv_add, hx, hy, vec_add_zero]
  scale := by intro c x hx; unfold Ker at *; rw [mv_scale, hx, scale_zero]

theorem zero_subspace : Subspace fun x : Vec K n => x = 0 where
  zero := rfl
  add := by rintro x y rfl rfl; exact vec_add_zero 0
  scale := by rintro c x rfl; exact scale_zero c

/-- `S` has dimension `k`: some injective matrix with `k` columns has the image `S`. -/
def HasDim (S : Vec K n → Prop) (k : Nat) : Prop := ∃ B : Mat K n k, Injective B ∧ ∀ v, S v ↔ Im B v

/-- The quotient `T / S` has dimension `k`: there are `k` vectors in `T`, independent modulo `S`, that together with
`S` give all of `T`. -/
def QuotDim (T S : Vec K n → Prop) (k : Nat) : Prop :=
  ∃ L : Mat K n k, (∀ c, T (mv L c)) ∧ (∀ c, S (mv L c) → c = 0) ∧ ∀ t, T t → ∃ c, S (t - mv L c)

/-- The rank is the dimension of the image. -/
def Rank (A : Mat K m n) (r : Nat) : Prop := HasDim (Im A) r

/-- A matrix whose columns lie in the image of `B` is a multiple of `B`. -/
theorem lift (B : Mat K n p) (M : Mat K n m) (h : ∀ j, Im B fun i => M i j) : ∃ X : Mat K p m, mm B X = M :=
  ⟨fun k j => Classical.choose (h j) k, funext fun i => funext fun j => congrFun (Classical.choose_spec (h j)) i⟩

theorem lift_im (B : Mat K n p) (M : Mat K n m) (h : ∀ x, Im B (mv M x)) : ∃ X : Mat K p m, mm B X = M :=
  lift B M fun j => mv_unit M j ▸ h (unit j)

/-- A subspace inside the image of a matrix with `k` columns has dimension at most `k`. -/
theorem HasDim.le_columns {S : Vec K n → Prop} {s k : Nat} (hS : HasDim S s) (B : Mat K n k) (h : ∀ v, S v → Im B v) :
    s ≤ k := by
  obtain ⟨C, hC, hS⟩ := hS
  obtain ⟨X, hX⟩ := lift_im B C fun x => h _ ((hS _).2 ⟨x, rfl⟩)
  exact Injective.le (A := X) fun x hx => hC x (by rw [← hX, mm_mv, hx, mv_zero])

/-- A smaller subspace has a smaller dimension. -/
theorem HasDim.mono {S T : Vec K n → Prop} {s t : Nat} (hS : HasDim S s) (hT : HasDim T t) (h : ∀ v, S v → T v) :
    s ≤ t := by
  obtain ⟨B, _, hT⟩ := hT
  exact hS.le_columns B fun v hv => (hT v).1 (h v hv)

/-- The dimension is unique. -/
theorem HasDim.unique {S : Vec K n → Prop} {s t : Nat} (h1 : HasDim S s) (h2 : HasDim S t) : s = t :=
  Nat.le_antisymm (h1.mono h2 fun _ h => h) (h2.mono h1 fun _ h => h)

/-- A subspace of the same dimension is everything. -/
theorem HasDim.full {S T : Vec K n → Prop} {k : Nat} (hS : HasDim S k) (hT : HasDim T k) (h : ∀ v, S v → T v) (v : Vec K n) :
    S v ↔ T v := by
  refine ⟨h v, fun hv => ?_⟩
  obtain ⟨C, hC, hS⟩ := hS
  obtain ⟨B, _, hT⟩ := hT
  obtain ⟨X, hX⟩ := lift_im B C fun x => (hT _).1 (h _ ((hS _).2 ⟨x, rfl⟩))
  have hi : Injective X := fun x hx => hC x (by rw [← hX, mm_mv, hx, mv_zero])
  obtain ⟨y, rfl⟩ := (hT v).1 hv
  obtain ⟨z, rfl⟩ := onto_of_injective hi y
  exact (hS _).2 ⟨z, by rw [← hX, mm_mv]⟩

theorem HasDim.le {S : Vec K n → Prop} {k : Nat} (h : HasDim S k) : k ≤ n := by
  obtain ⟨B, hB, _⟩ := h; exact hB.le

theorem HasDim.congr {S T : Vec K n → Prop} {k : Nat} (h : ∀ v, S v ↔ T v) : HasDim S k ↔ HasDim T k := by
  have : S = T := funext fun v => propext (h v)
  rw [this]

/-- An injective matrix has full column rank. -/
theorem Injective.rank {A : Mat K m n} (h : Injective A) : Rank A n := ⟨A, h, fun _ => Iff.rfl⟩

theorem one_injective : Injective (one K n) := fun x hx => by rwa [one_mv] at hx

theorem hasDim_all : HasDim (fun _ : Vec K n => True) n :=
  ⟨one K n, one_injective, fun v => ⟨fun _ => ⟨v, one_mv v⟩, fun _ => trivial⟩⟩

/-- One more column in front. -/
def prepend (v : Vec K n) (B : Mat K n p) : Mat K n (p + 1) := fun i => Fin.cases (v i) (B i)

theorem prepend_mv (v : Vec K n) (B : Mat K n p) (x : Vec K (p + 1)) :
    mv (prepend v B) x = x 0 ∙ v + mv B fun j => x j.succ := by
  funext i
  show v i * x 0 + _ = x 0 * v i + _
  rw [Lean.Grind.CommSemiring.mul_comm]; rfl

theorem succ_zero {x : Vec K (p + 1)} (h0 : x 0 = 0) (h : (fun j => x (Fin.succ j)) = (0 : Vec K p)) : x = 0 :=
  funext fun j => Fin.cases h0 (fun j => congrFun h j) j

/-- Every quotient of subspaces has a dimension. -/
theorem exists_quot {S T : Vec K n → Prop} (hS : Subspace S) (hT : Subspace T) : ∃ k, k ≤ n ∧ QuotDim T S k := by
  have step : ∀ d j, n - j = d → j ≤ n → (∃ L : Mat K n j, (∀ c, T (mv L c)) ∧ ∀ c, S (mv L c) → c = 0) →
      ∃ k, k ≤ n ∧ QuotDim T S k := by
    intro d
    induction d with
    | zero =>
      intro j hd hj ⟨L, h1, h2⟩
      have e : j = n := by omega
      subst e
      refine ⟨j, Nat.le_refl _, L, h1, h2, fun t _ => ?_⟩
      obtain ⟨c, hc⟩ := onto_of_injective (M := L) (fun x hx => h2 x (by rw [hx]; exact hS.zero)) t
      exact ⟨c, by rw [hc, vec_sub_self]; exact hS.zero⟩
    | succ d ih =>
      intro j hd hj ⟨L, h1, h2⟩
      by_cases h : ∀ t, T t → ∃ c, S (t - mv L c)
      · exact ⟨j, hj, L, h1, h2, h⟩
      · obtain ⟨t, ht⟩ := Classical.not_forall.1 h
        obtain ⟨ht, hn⟩ := Classical.not_imp.1 ht
        refine ih (j + 1) (by omega) (by omega) ⟨prepend t L, fun c => ?_, fun c hc => ?_⟩
        · rw [prepend_mv]; exact hT.add (hT.scale _ ht) (h1 _)
        · rw [prepend_mv] at hc
          by_cases h0 : c 0 = 0
          · rw [h0, zero_scale, vec_zero_add] at hc
            exact succ_zero h0 (h2 _ hc)
          · refine absurd ⟨(-1 / c 0) ∙ fun j => c j.succ, ?_⟩ hn
            have := hS.scale (1 / c 0) hc
            have e : t - mv L ((-1 / c 0) ∙ fun j => c j.succ) = (1 / c 0) ∙ (c 0 ∙ t + mv L fun j => c j.succ) := by
              rw [mv_scale]; funext i; simp only [sub_at, scale_at, add_at]; grind
            rwa [e]
  exact step n 0 (by omega) (by omega) ⟨fun _ j => j.elim0, fun c => by
    have : mv (fun _ j => j.elim0) c = (0 : Vec K n) := rfl
    rw [this]; exact hT.zero, fun c _ => funext fun j => j.elim0⟩

/-- Every subspace has a dimension. -/
theorem exists_dim {S : Vec K n → Prop} (hS : Subspace S) : ∃ k, k ≤ n ∧ HasDim S k := by
  obtain ⟨k, hk, L, h1, h2, h3⟩ := exists_quot zero_subspace hS
  refine ⟨k, hk, L, h2, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := h3 v hv
    exact ⟨c, (vec_sub_eq_zero.1 hc).symm⟩
  · rintro ⟨x, rfl⟩; exact h1 x

theorem exists_rank (A : Mat K m n) : ∃ r, r ≤ m ∧ Rank A r := exists_dim (im_subspace A)

/-- The dimensions of `S` and of `T / S` add up to that of `T`. -/
theorem quotDim_iff {S T : Vec K n → Prop} {s t k : Nat} (hS : HasDim S s) (hT : HasDim T t)
    (sS : Subspace S) (sT : Subspace T) (h : ∀ v, S v → T v) : QuotDim T S k ↔ s + k = t := by
  have key : ∀ k, QuotDim T S k → s + k = t := by
    rintro k ⟨L, h1, h2, h3⟩
    obtain ⟨B, hB, hS⟩ := hS
    refine HasDim.unique (S := T) ⟨beside B L, fun z hz => ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩ hT
    · rw [← join_left_right z, beside_mv] at hz
      have h4 : S (mv L (right z)) := by
        have : mv L (right z) = 0 - mv B (left z) := by
          funext i; have := congrFun hz i; simp only [add_at, zero_at, sub_at] at *; grind
        rw [this]; exact sS.sub sS.zero ((hS _).2 ⟨_, rfl⟩)
      have h5 := h2 _ h4
      rw [h5, mv_zero, vec_add_zero] at hz
      rw [← join_left_right z, h5, hB _ hz]
      funext i; unfold join; split <;> rfl
    · obtain ⟨c, hc⟩ := h3 v hv
      obtain ⟨x, hx⟩ := (hS _).1 hc
      exact ⟨join x c, by rw [beside_mv, hx, vec_sub_add]⟩
    · rintro ⟨z, rfl⟩
      rw [← join_left_right z, beside_mv]
      exact sT.add (h _ ((hS _).2 ⟨_, rfl⟩)) (h1 _)
  refine ⟨key k, fun e => ?_⟩
  obtain ⟨k', _, hk'⟩ := exists_quot sS sT
  have : k' = k := by have := key k' hk'; omega
  exact this ▸ hk'

/-- A product has at most the rank of its number of inner columns. -/
theorem rank_le_of_factor {A : Mat K m n} {B : Mat K m p} {X : Mat K p n} {r : Nat} (hA : Rank A r) (h : A = mm B X) :
    r ≤ p := HasDim.le_columns hA B fun v ⟨x, hx⟩ => ⟨mv X x, by rw [← mm_mv, ← h, hx]⟩

/-- **Row rank equals column rank.** -/
theorem rank_tr {A : Mat K m n} {r : Nat} (h : Rank A r) : Rank (tr A) r := by
  have key : ∀ {m n r s : Nat} {A : Mat K m n}, Rank A r → Rank (tr A) s → s ≤ r := by
    intro m n r s A h1 h2
    obtain ⟨B, _, hB⟩ := h1
    obtain ⟨X, hX⟩ := lift_im B A fun x => (hB _).1 ⟨x, rfl⟩
    exact rank_le_of_factor h2 (B := tr X) (X := tr B) (by rw [← tr_mm, hX])
  obtain ⟨s, _, hs⟩ := exists_rank (tr A)
  have h1 := key h hs
  have h2 := key hs (show Rank (tr (tr A)) r from h)
  have : s = r := by omega
  exact this ▸ hs

/-- **Rank and nullity** add up to the number of columns. -/
theorem rank_nullity {A : Mat K m n} {r k : Nat} (hr : Rank A r) (hk : HasDim (Ker A) k) : r + k = n := by
  obtain ⟨B, hB, hk⟩ := hk
  obtain ⟨C, hC, hr⟩ := hr
  have h1 : ∀ j, ∃ x, mv A x = fun i => C i j := fun j => (hr _).2 ⟨unit j, mv_unit C j⟩
  obtain ⟨D, hD⟩ := lift A C h1
  have hAB : ∀ x, mv A (mv B x) = 0 := fun x => (hk _).2 ⟨x, rfl⟩
  have hAD : ∀ y, mv A (mv D y) = mv C y := fun y => by rw [← mm_mv, hD]
  refine HasDim.unique (S := fun _ : Vec K n => True) ⟨beside D B, fun z hz => ?_, fun v => ⟨fun _ => ?_, fun _ => trivial⟩⟩ hasDim_all
  · rw [← join_left_right z, beside_mv] at hz
    have h2 : mv C (left z) = 0 := by
      have := congrArg (mv A) hz
      rwa [mv_add, hAB, hAD, vec_add_zero, mv_zero] at this
    have h3 := hC _ h2
    rw [h3, mv_zero, vec_zero_add] at hz
    rw [← join_left_right z, h3, hB _ hz]
    funext i; unfold join; split <;> rfl
  · obtain ⟨y, hy⟩ := (hr _).1 ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := (hk (v - mv D y)).1 (by unfold Ker; rw [mv_sub, hAD, hy, vec_sub_self])
    exact ⟨join y x, by rw [beside_mv, hx, vec_add_comm, vec_sub_add]⟩

theorem Rank.le_columns {A : Mat K m n} {r : Nat} (h : Rank A r) : r ≤ n :=
  HasDim.le_columns h A fun _ hv => hv

theorem Rank.le_rows {A : Mat K m n} {r : Nat} (h : Rank A r) : r ≤ m := HasDim.le h

/-- The kernel of a matrix of rank `r` with `n` columns has dimension `n - r`. -/
theorem ker_dim {A : Mat K m n} {r : Nat} (h : Rank A r) : HasDim (Ker A) (n - r) := by
  obtain ⟨k, _, hk⟩ := exists_dim (ker_subspace A)
  have := rank_nullity h hk
  have e : n - r = k := by omega
  exact e ▸ hk

/-! ### Orthogonal complements -/

/-- The vectors orthogonal to all of `S`. -/
def Perp (S : Vec K n → Prop) (v : Vec K n) : Prop := ∀ s, S s → dot s v = 0

/-- The complement of an image is the kernel of the transpose. -/
theorem perp_im (A : Mat K m n) (v : Vec K m) : Perp (Im A) v ↔ Ker (tr A) v := by
  constructor
  · intro h
    refine vec_ext fun x => ?_
    rw [dot_zero, dot_mv]
    exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    have h : mv (tr A) v = 0 := h
    rw [dot_comm, dot_mv, h, zero_dot]

/-- The complement of a kernel is the image of the transpose. -/
theorem perp_ker (A : Mat K m n) (v : Vec K n) : Perp (Ker A) v ↔ Im (tr A) v :=
  (solvable_iff (tr A) v).symm

theorem HasDim.im {S : Vec K n → Prop} {k : Nat} (h : HasDim S k) : ∃ B : Mat K n k, Injective B ∧ S = Im B := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB, funext fun v => propext (h v)⟩

/-- The complement of a subspace of dimension `k` has dimension `n - k`. -/
theorem perp_dim {S : Vec K n → Prop} {k : Nat} (h : HasDim S k) : HasDim (Perp S) (n - k) := by
  obtain ⟨B, hB, rfl⟩ := h.im
  exact (HasDim.congr (perp_im B)).2 (ker_dim (rank_tr hB.rank))

/-- Taking the complement twice gives the subspace back. -/
theorem perp_perp {S : Vec K n → Prop} (h : Subspace S) (v : Vec K n) : Perp (Perp S) v ↔ S v := by
  obtain ⟨k, _, hk⟩ := exists_dim h
  obtain ⟨B, _, rfl⟩ := hk.im
  have e : Perp (Im B) = Ker (tr B) := funext fun v => propext (perp_im B v)
  rw [e, perp_ker, tr_tr]

theorem perp_subspace (S : Vec K n → Prop) : Subspace (Perp S) where
  zero := fun s _ => dot_zero s
  add := fun hx hy s hs => by rw [dot_add, hx s hs, hy s hs]; grind
  scale := fun c _ hx s hs => by rw [dot_scale, hx s hs]; grind

end Dimension

end CodingHomology
