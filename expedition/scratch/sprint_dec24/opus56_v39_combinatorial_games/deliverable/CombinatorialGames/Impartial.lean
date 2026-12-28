/-!
# Finite impartial games, `mex`, XOR and the Sprague-Grundy theorem

Everything is stated for every finite impartial game. Only the Lean core library is used.
-/

namespace CombinatorialGames

/-! ## XOR on natural numbers -/

theorem nimAdd_comm (a b : Nat) : a ^^^ b = b ^^^ a := Nat.xor_comm a b
theorem nimAdd_assoc (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := Nat.xor_assoc a b c
theorem nimAdd_self (a : Nat) : a ^^^ a = 0 := Nat.xor_self a
theorem nimAdd_zero (a : Nat) : a ^^^ 0 = a := Nat.xor_zero a
theorem zero_nimAdd (a : Nat) : 0 ^^^ a = a := Nat.zero_xor a

theorem nimAdd_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem nimAdd_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem nimAdd_left_inj {a b c : Nat} : a ^^^ b = a ^^^ c ↔ b = c :=
  ⟨fun h => by rw [← nimAdd_cancel_left a b, h, nimAdd_cancel_left], fun h => by rw [h]⟩

theorem nimAdd_right_inj {a b c : Nat} : b ^^^ a = c ^^^ a ↔ b = c := by
  rw [Nat.xor_comm b a, Nat.xor_comm c a, nimAdd_left_inj]

theorem nimAdd_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  rw [← nimAdd_left_inj (a := b), Nat.xor_zero, Nat.xor_comm a b, nimAdd_cancel_left]

theorem nimAdd_eq_iff {a b c : Nat} : a ^^^ b = c ↔ a = c ^^^ b :=
  ⟨fun h => by rw [← h, nimAdd_cancel_right], fun h => by rw [h, nimAdd_cancel_right]⟩

/-- The exchange lemma behind Bouton's theorem: below an XOR, one side can be lowered. -/
theorem lt_nimAdd_cases {a b c : Nat} (h : c < a ^^^ b) : c ^^^ b < a ∨ a ^^^ c < b := by
  induction a using Nat.strongRecOn generalizing b c with
  | _ a ih =>
    have hab := @Nat.xor_div_two a b
    have habm := @Nat.xor_mod_two_eq_one a b
    have hcb := @Nat.xor_div_two c b
    have hcbm := @Nat.xor_mod_two_eq_one c b
    have hac := @Nat.xor_div_two a c
    have hacm := @Nat.xor_mod_two_eq_one a c
    rcases Nat.lt_or_ge (c / 2) (a / 2 ^^^ b / 2) with hlt | hge
    · have key : c / 2 ^^^ b / 2 < a / 2 ∨ a / 2 ^^^ c / 2 < b / 2 := by
        rcases Nat.eq_zero_or_pos a with h0 | hpos
        · subst h0
          right
          simpa using hlt
        · exact ih (a / 2) (by omega) hlt
      rcases key with k | k
      · left; omega
      · right; omega
    · have heq : c / 2 = a / 2 ^^^ b / 2 := by omega
      have e1 : c / 2 ^^^ b / 2 = a / 2 := by rw [heq, nimAdd_cancel_right]
      have e2 : a / 2 ^^^ c / 2 = b / 2 := by rw [heq, nimAdd_cancel_left]
      have hodd : (a ^^^ b) % 2 = 1 := by omega
      have hceven : c % 2 = 0 := by omega
      rw [habm] at hodd
      by_cases ha : a % 2 = 1
      · left
        have hb : ¬ b % 2 = 1 := fun hb => hodd ⟨fun _ => hb, fun _ => ha⟩
        have : ¬ (c ^^^ b) % 2 = 1 := by
          rw [hcbm]; intro hh; exact hh ⟨fun h => by omega, fun h => absurd h hb⟩
        omega
      · right
        have hb : b % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
          · exact absurd ⟨fun h => absurd h ha, fun h => by omega⟩ hodd
          · exact h1
        have : ¬ (a ^^^ c) % 2 = 1 := by
          rw [hacm]; intro hh; exact hh ⟨fun h => absurd h ha, fun h => by omega⟩
        omega

/-- If `d` is the top bit of `s`, and `a` has that bit, then `a ^^^ s < a`. -/
theorem xor_lt_of_bit {a s d : Nat} (hs : s / 2 ^ d = 1) (ha : a / 2 ^ d % 2 = 1) :
    a ^^^ s < a := by
  have h := @Nat.xor_div_two_pow a s d
  rw [hs] at h
  have h1 := @Nat.xor_div_two (a / 2 ^ d) 1
  have h2 := @Nat.xor_mod_two_eq_one (a / 2 ^ d) 1
  have h3 : ¬ (a / 2 ^ d ^^^ 1) % 2 = 1 := by
    rw [h2]; intro hh; exact hh ⟨fun _ => rfl, fun _ => ha⟩
  have h4 : (1 : Nat) / 2 = 0 := rfl
  rw [h4, Nat.xor_zero] at h1
  have h5 : (a ^^^ s) / 2 ^ d < a / 2 ^ d := by rw [h]; omega
  exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt h5 (Nat.div_le_div_right hle)

/-! ## The minimal excluded value -/

/-- Search upwards from `n`, at most `fuel` steps, for a value outside `l`. -/
def mexFrom (l : List Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n ∈ l then mexFrom l fuel (n + 1) else n

/-- An upper bound for the entries of a list. -/
def listMax (l : List Nat) : Nat := l.foldr max 0

/-- The least natural number that is not in the list. -/
def mex (l : List Nat) : Nat := mexFrom l (listMax l + 1) 0

theorem le_listMax {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ listMax l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem mexFrom_spec (l : List Nat) (fuel n : Nat) (hf : listMax l < n + fuel) :
    mexFrom l fuel n ∉ l ∧ ∀ k, n ≤ k → k < mexFrom l fuel n → k ∈ l := by
  induction fuel generalizing n with
  | zero =>
    simp only [mexFrom]
    exact ⟨fun h => by have := le_listMax h; omega, fun k h1 h2 => by omega⟩
  | succ fuel ih =>
    simp only [mexFrom]
    split
    · rename_i hn
      have h := ih (n + 1) (by omega)
      refine ⟨h.1, fun k h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact hn
      · exact h.2 k h3 h2
    · rename_i hn
      exact ⟨hn, fun k h1 h2 => by omega⟩

theorem mex_not_mem (l : List Nat) : mex l ∉ l :=
  (mexFrom_spec l _ 0 (by omega)).1

theorem lt_mex_mem {l : List Nat} {k : Nat} (h : k < mex l) : k ∈ l :=
  (mexFrom_spec l _ 0 (by omega)).2 k (Nat.zero_le _) h

theorem mex_unique {l : List Nat} {m : Nat} (h1 : m ∉ l) (h2 : ∀ k, k < m → k ∈ l) :
    mex l = m := by
  rcases Nat.lt_trichotomy (mex l) m with h | h | h
  · exact absurd (h2 _ h) (mex_not_mem l)
  · exact h
  · exact absurd (lt_mex_mem h) h1

theorem mex_le_of_not_mem {l : List Nat} {m : Nat} (h : m ∉ l) : mex l ≤ m :=
  Nat.le_of_not_lt fun hlt => h (lt_mex_mem hlt)

theorem mex_eq_iff {l : List Nat} {m : Nat} :
    mex l = m ↔ m ∉ l ∧ ∀ k, k < m → k ∈ l :=
  ⟨fun h => h ▸ ⟨mex_not_mem l, fun _ hk => lt_mex_mem hk⟩, fun h => mex_unique h.1 h.2⟩

theorem mex_congr {l l' : List Nat} (h : ∀ k, k ∈ l ↔ k ∈ l') : mex l = mex l' :=
  mex_unique (fun hm => mex_not_mem l' ((h _).mp hm)) fun _ hk => (h _).mpr (lt_mex_mem hk)

theorem mex_nil : mex [] = 0 := rfl

theorem mex_eq_zero_iff {l : List Nat} : mex l = 0 ↔ 0 ∉ l := by
  rw [mex_eq_iff]; exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩

theorem mex_range (n : Nat) : mex (List.range n) = n :=
  mex_unique (by simp) fun k hk => by simpa using hk

/-- The mex of a list is at most its length. -/
theorem mex_le_length (l : List Nat) : mex l ≤ l.length := by
  have h := List.Nodup.length_le_of_subset (l₁ := List.range (mex l)) (l₂ := l)
    List.nodup_range fun k hk => lt_mex_mem (by simpa using hk)
  simpa using h

/-! ## Games -/

/-- A finite impartial game is the finite list of positions a player can move to. -/
inductive IGame where
  | mk : List IGame → IGame

namespace IGame

/-- The positions reachable in one move. -/
def opts : IGame → List IGame
  | mk l => l

@[simp] theorem opts_mk (l : List IGame) : (mk l).opts = l := rfl
theorem mk_opts (G : IGame) : mk G.opts = G := by cases G; rfl

theorem sizeOf_lt {g G : IGame} (h : g ∈ G.opts) : sizeOf g < sizeOf G := by
  cases G with
  | mk l =>
    have := List.sizeOf_lt_of_mem h
    simp only [opts, mk.sizeOf_spec] at *
    omega

/-- Induction over positions: assume the claim for every option. -/
theorem ind {P : IGame → Prop} (h : ∀ G, (∀ g ∈ G.opts, P g) → P G) (G : IGame) : P G :=
  h G fun g _ => ind h g
termination_by sizeOf G
decreasing_by exact sizeOf_lt ‹_›

theorem map_attach_val {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by
  simp

/-- The game with no moves. -/
def zero : IGame := mk []

instance : OfNat IGame 0 := ⟨zero⟩

@[simp] theorem opts_zero : (0 : IGame).opts = [] := rfl

/-- Disjunctive sum: a move is a move in exactly one component. -/
def add (G H : IGame) : IGame :=
  mk (G.opts.attach.map (fun g => add g.1 H) ++ H.opts.attach.map (fun h => add G h.1))
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := sizeOf_lt g.2; omega
  · have := sizeOf_lt h.2; omega

instance : Add IGame := ⟨add⟩

theorem opts_add (G H : IGame) :
    (G + H).opts = G.opts.map (· + H) ++ H.opts.map (G + ·) := by
  show (add G H).opts = _
  rw [add, opts_mk, map_attach_val (f := (add · H)), map_attach_val (f := (add G ·))]; rfl

theorem mem_opts_add {G H x : IGame} :
    x ∈ (G + H).opts ↔ (∃ g ∈ G.opts, x = g + H) ∨ (∃ h ∈ H.opts, x = G + h) := by
  rw [opts_add, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact .inl ⟨g, hg, rfl⟩
    · exact .inr ⟨h, hh, rfl⟩
  · rintro (⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact .inl ⟨g, hg, rfl⟩
    · exact .inr ⟨h, hh, rfl⟩

/-- A position is a second-player win when no move leads to a second-player win. -/
def PPos (G : IGame) : Prop := ∀ g ∈ G.opts, ¬ PPos g
termination_by sizeOf G
decreasing_by exact sizeOf_lt ‹_›

/-- A position is a first-player win when some move leads to a second-player win. -/
def NPos (G : IGame) : Prop := ∃ g ∈ G.opts, PPos g

theorem pPos_iff {G : IGame} : PPos G ↔ ∀ g ∈ G.opts, ¬ PPos g := by
  rw [PPos]

theorem nPos_iff_not_pPos {G : IGame} : NPos G ↔ ¬ PPos G := by
  rw [pPos_iff, NPos]
  constructor
  · rintro ⟨g, hg, hp⟩ h; exact h g hg hp
  · intro h
    exact Classical.byContradiction fun hn => h fun g hg hp => hn ⟨g, hg, hp⟩

/-- Every finite impartial game is won by exactly one of the two players. -/
theorem outcome_dichotomy (G : IGame) : (PPos G ∧ ¬ NPos G) ∨ (NPos G ∧ ¬ PPos G) := by
  rw [nPos_iff_not_pPos]
  rcases Classical.em (PPos G) with h | h
  · exact .inl ⟨h, fun hn => hn h⟩
  · exact .inr ⟨h, h⟩

/-- A second-player win means that every move can be answered. -/
theorem pPos_iff_reply {G : IGame} : PPos G ↔ ∀ g ∈ G.opts, ∃ g' ∈ g.opts, PPos g' := by
  rw [pPos_iff]
  exact ⟨fun h g hg => nPos_iff_not_pPos.mpr (h g hg),
    fun h g hg => nPos_iff_not_pPos.mp (h g hg)⟩

theorem pPos_zero : PPos 0 := by rw [pPos_iff]; intro g hg; cases hg

/-- Equivalence of impartial games: the sum is a second-player win. -/
def Equiv (G H : IGame) : Prop := PPos (G + H)

instance : HasEquiv IGame := ⟨Equiv⟩

theorem equiv_def {G H : IGame} : G ≈ H ↔ PPos (G + H) := Iff.rfl

/-! ## Grundy values -/

/-- The Grundy value: the mex of the Grundy values of the options. -/
def grundy (G : IGame) : Nat := mex (G.opts.attach.map (fun g => grundy g.1))
termination_by sizeOf G
decreasing_by exact sizeOf_lt g.2

theorem grundy_eq (G : IGame) : grundy G = mex (G.opts.map grundy) := by
  rw [grundy, map_attach_val (f := grundy)]

theorem grundy_ne_of_mem {g G : IGame} (h : g ∈ G.opts) : grundy g ≠ grundy G := by
  intro he
  have := mex_not_mem (G.opts.map grundy)
  rw [← grundy_eq, ← he] at this
  exact this (List.mem_map_of_mem h)

theorem exists_grundy_of_lt {G : IGame} {k : Nat} (h : k < grundy G) :
    ∃ g ∈ G.opts, grundy g = k := by
  rw [grundy_eq] at h
  exact List.mem_map.mp (lt_mex_mem h)

theorem grundy_unique {G : IGame} {m : Nat} (h1 : ∀ g ∈ G.opts, grundy g ≠ m)
    (h2 : ∀ k, k < m → ∃ g ∈ G.opts, grundy g = k) : grundy G = m := by
  rw [grundy_eq]
  refine mex_unique ?_ fun k hk => List.mem_map.mpr (h2 k hk)
  intro h
  obtain ⟨g, hg, he⟩ := List.mem_map.mp h
  exact h1 g hg he

theorem grundy_le_length (G : IGame) : grundy G ≤ G.opts.length := by
  rw [grundy_eq]; simpa using mex_le_length (G.opts.map grundy)

/-- **Sprague-Grundy, part 1.** Second-player wins are the games of Grundy value zero. -/
theorem pPos_iff_grundy (G : IGame) : PPos G ↔ grundy G = 0 := by
  induction G using ind with
  | h G ih =>
    rw [pPos_iff]
    constructor
    · intro h
      exact grundy_unique (fun g hg h0 => h g hg ((ih g hg).mpr h0))
        fun k hk => absurd hk (Nat.not_lt_zero k)
    · intro h g hg hp
      exact grundy_ne_of_mem hg (by rw [h, (ih g hg).mp hp])

theorem nPos_iff_grundy (G : IGame) : NPos G ↔ grundy G ≠ 0 := by
  rw [nPos_iff_not_pPos, pPos_iff_grundy]

/-- The Nim heap with `n` stones. -/
def nim (n : Nat) : IGame := mk ((List.range n).attach.map fun k => nim k.1)
termination_by n
decreasing_by exact List.mem_range.mp k.2

theorem mem_opts_nim {n : Nat} {g : IGame} : g ∈ (nim n).opts ↔ ∃ k, k < n ∧ g = nim k := by
  rw [nim, opts_mk, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩; exact ⟨k.1, List.mem_range.mp k.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, List.mem_range.mpr hk⟩, List.mem_attach _ _, rfl⟩

/-- **Sprague-Grundy, part 2.** The heap of size `n` has Grundy value `n`. -/
theorem grundy_nim (n : Nat) : grundy (nim n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    refine grundy_unique ?_ fun k hk => ⟨nim k, mem_opts_nim.mpr ⟨k, hk, rfl⟩, ih k hk⟩
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_opts_nim.mp hg
    rw [ih k hk]; omega

/-- **Sprague-Grundy, part 3.** Grundy values add by XOR, for all finite games. -/
theorem grundy_add (G H : IGame) : grundy (G + H) = grundy G ^^^ grundy H := by
  induction G using ind generalizing H with
  | h G ihG =>
    induction H using ind with
    | h H ihH =>
      refine grundy_unique ?_ ?_
      · intro x hx
        rcases mem_opts_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
        · rw [ihG g hg H, Ne, nimAdd_right_inj]; exact grundy_ne_of_mem hg
        · rw [ihH h hh, Ne, nimAdd_left_inj]; exact grundy_ne_of_mem hh
      · intro k hk
        rcases lt_nimAdd_cases hk with h | h
        · obtain ⟨g, hg, he⟩ := exists_grundy_of_lt h
          exact ⟨g + H, mem_opts_add.mpr (.inl ⟨g, hg, rfl⟩),
            by rw [ihG g hg H, he, nimAdd_cancel_right]⟩
        · obtain ⟨h', hh, he⟩ := exists_grundy_of_lt h
          exact ⟨G + h', mem_opts_add.mpr (.inr ⟨h', hh, rfl⟩),
            by rw [ihH h' hh, he, nimAdd_cancel_left]⟩

theorem equiv_iff_grundy {G H : IGame} : G ≈ H ↔ grundy G = grundy H := by
  rw [equiv_def, pPos_iff_grundy, grundy_add, nimAdd_eq_zero_iff]

/-- **The Sprague-Grundy theorem.** Every finite impartial game is equivalent to one heap. -/
theorem sprague_grundy (G : IGame) : G ≈ nim (grundy G) := by
  rw [equiv_iff_grundy, grundy_nim]

/-- The heap in the Sprague-Grundy theorem is unique. -/
theorem sprague_grundy_unique {G : IGame} {n : Nat} : G ≈ nim n ↔ n = grundy G := by
  rw [equiv_iff_grundy, grundy_nim]; exact eq_comm

theorem equiv_refl (G : IGame) : G ≈ G := equiv_iff_grundy.mpr rfl
theorem equiv_symm {G H : IGame} (h : G ≈ H) : H ≈ G :=
  equiv_iff_grundy.mpr (equiv_iff_grundy.mp h).symm
theorem equiv_trans {G H K : IGame} (h1 : G ≈ H) (h2 : H ≈ K) : G ≈ K :=
  equiv_iff_grundy.mpr ((equiv_iff_grundy.mp h1).trans (equiv_iff_grundy.mp h2))

theorem add_congr {G G' H H' : IGame} (h1 : G ≈ G') (h2 : H ≈ H') : G + H ≈ G' + H' := by
  rw [equiv_iff_grundy, grundy_add, grundy_add, equiv_iff_grundy.mp h1, equiv_iff_grundy.mp h2]

theorem add_comm_equiv (G H : IGame) : G + H ≈ H + G := by
  rw [equiv_iff_grundy, grundy_add, grundy_add, Nat.xor_comm]
theorem add_assoc_equiv (G H K : IGame) : (G + H) + K ≈ G + (H + K) := by
  simp only [equiv_iff_grundy, grundy_add, Nat.xor_assoc]
theorem add_self_equiv (G : IGame) : G + G ≈ 0 := by
  rw [equiv_iff_grundy, grundy_add, Nat.xor_self, (pPos_iff_grundy 0).mp pPos_zero]

/-- Equivalent games are exactly those with the same winner in every sum. -/
theorem equiv_iff_same_outcome {G H : IGame} :
    G ≈ H ↔ ∀ K, PPos (G + K) ↔ PPos (H + K) := by
  constructor
  · intro h K
    rw [pPos_iff_grundy, pPos_iff_grundy, grundy_add, grundy_add, equiv_iff_grundy.mp h]
  · intro h
    have := (h H).mpr (equiv_refl H)
    exact this

/-! ## Bouton's theorem for many heaps -/

/-- The XOR of a list of heap sizes. -/
def xorSum (l : List Nat) : Nat := l.foldr (· ^^^ ·) 0

/-- The sum of a list of Nim heaps. -/
def nimHeaps : List Nat → IGame
  | [] => 0
  | n :: l => nim n + nimHeaps l

@[simp] theorem xorSum_nil : xorSum [] = 0 := rfl
@[simp] theorem xorSum_cons (n : Nat) (l : List Nat) : xorSum (n :: l) = n ^^^ xorSum l := rfl

theorem grundy_nimHeaps (l : List Nat) : grundy (nimHeaps l) = xorSum l := by
  induction l with
  | nil => exact (pPos_iff_grundy 0).mp pPos_zero
  | cons n l ih => rw [nimHeaps, grundy_add, grundy_nim, ih, xorSum_cons]

/-- **Bouton's theorem.** The mover loses exactly when the XOR of the heaps is zero. -/
theorem bouton (l : List Nat) : PPos (nimHeaps l) ↔ xorSum l = 0 := by
  rw [pPos_iff_grundy, grundy_nimHeaps]

theorem bouton_nPos (l : List Nat) : NPos (nimHeaps l) ↔ xorSum l ≠ 0 := by
  rw [nPos_iff_grundy, grundy_nimHeaps]

/-- The options of a heap position are the lists with one entry lowered. -/
theorem mem_opts_nimHeaps {l : List Nat} {g : IGame} :
    g ∈ (nimHeaps l).opts ↔ ∃ i m, ∃ h : i < l.length, m < l[i] ∧ g = nimHeaps (l.set i m) := by
  induction l generalizing g with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨i, m, h, _⟩; exact absurd h (Nat.not_lt_zero i)
  | cons n l ih =>
    rw [nimHeaps, mem_opts_add]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨k, hk, rfl⟩ := mem_opts_nim.mp hx
        exact ⟨0, k, by simp, by simpa using hk, by simp [nimHeaps]⟩
      · obtain ⟨i, m, h, hm, rfl⟩ := ih.mp hx
        exact ⟨i + 1, m, by simpa using h, by simpa using hm, by simp [nimHeaps]⟩
    · rintro ⟨i, m, h, hm, rfl⟩
      cases i with
      | zero => exact .inl ⟨nim m, mem_opts_nim.mpr ⟨m, by simpa using hm, rfl⟩, by simp [nimHeaps]⟩
      | succ i =>
        refine .inr ⟨nimHeaps (l.set i m), ih.mpr ⟨i, m, ?_, ?_, rfl⟩, by simp [nimHeaps]⟩
        · simpa using h
        · simpa using hm

theorem xorSum_set {l : List Nat} {i m : Nat} (h : i < l.length) :
    xorSum (l.set i m) = xorSum l ^^^ l[i] ^^^ m := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons n l ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, xorSum_cons, List.getElem_cons_zero]
      rw [Nat.xor_comm n, nimAdd_cancel_right, Nat.xor_comm]
    | succ i =>
      simp only [List.set_cons_succ, xorSum_cons, List.getElem_cons_succ]
      rw [ih (by simpa using h)]; simp only [Nat.xor_assoc]

/-- The heap to reduce and its new size, scanning from the left. -/
def winningMoveAux (s : Nat) : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | n :: l, i => if n ^^^ s < n then some (i, n ^^^ s) else winningMoveAux s l (i + 1)

/-- A winning move from a list of heaps, when there is one. -/
def winningMove (l : List Nat) : Option (Nat × Nat) := winningMoveAux (xorSum l) l 0

theorem winningMoveAux_spec {s : Nat} {l : List Nat} {j i m : Nat}
    (h : winningMoveAux s l j = some (i, m)) :
    ∃ k, ∃ hk : k < l.length, i = j + k ∧ m = l[k] ^^^ s ∧ m < l[k] := by
  induction l generalizing j with
  | nil => cases h
  | cons n l ih =>
    simp only [winningMoveAux] at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by simp, by simp, by simpa using hn⟩
    · obtain ⟨k, hk, h1, h2, h3⟩ := ih h
      exact ⟨k + 1, by simpa using hk, by omega, by simpa using h2, by simpa using h3⟩

theorem winningMoveAux_none {s : Nat} {l : List Nat} {j : Nat}
    (h : winningMoveAux s l j = none) : ∀ n ∈ l, ¬ n ^^^ s < n := by
  induction l generalizing j with
  | nil => intro n hn; cases hn
  | cons a l ih =>
    simp only [winningMoveAux] at h
    split at h
    · cases h
    · rename_i ha
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ha
      · exact ih h n hn

/-- Below the XOR of a list, one entry can be lowered to reach the smaller value. -/
theorem lt_xorSum_cases {l : List Nat} {c : Nat} (h : c < xorSum l) :
    ∃ n ∈ l, n ^^^ (xorSum l ^^^ c) < n := by
  induction l generalizing c with
  | nil => exact absurd h (Nat.not_lt_zero c)
  | cons n l ih =>
    rw [xorSum_cons] at h
    rcases lt_nimAdd_cases h with h1 | h1
    · refine ⟨n, List.mem_cons_self, ?_⟩
      rw [xorSum_cons, Nat.xor_assoc, nimAdd_cancel_left, Nat.xor_comm]; exact h1
    · obtain ⟨m, hm, hlt⟩ := ih h1
      refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
      have e : xorSum (n :: l) ^^^ c = xorSum l ^^^ (n ^^^ c) := by
        rw [xorSum_cons, Nat.xor_comm n, Nat.xor_assoc]
      rw [e]; exact hlt

/-- **Constructive winning move.** When the XOR is not zero, `winningMove` returns a legal move
to a position whose XOR is zero, hence to a second-player win. -/
theorem winningMove_spec {l : List Nat} (hs : xorSum l ≠ 0) :
    ∃ i m, winningMove l = some (i, m) ∧ ∃ h : i < l.length, m < l[i] ∧
      xorSum (l.set i m) = 0 ∧ nimHeaps (l.set i m) ∈ (nimHeaps l).opts ∧
      PPos (nimHeaps (l.set i m)) := by
  cases hw : winningMove l with
  | none =>
    obtain ⟨n, hn, hlt⟩ := lt_xorSum_cases (Nat.pos_of_ne_zero hs)
    rw [Nat.xor_zero] at hlt
    exact absurd hlt (winningMoveAux_none hw n hn)
  | some p =>
    obtain ⟨i, m⟩ := p
    obtain ⟨k, hk, h1, h2, h3⟩ := winningMoveAux_spec hw
    obtain rfl : i = k := by omega
    have h0 : xorSum (l.set i m) = 0 := by
      rw [xorSum_set hk, h2, Nat.xor_assoc, nimAdd_cancel_left, Nat.xor_self]
    exact ⟨i, m, rfl, hk, h3, h0, mem_opts_nimHeaps.mpr ⟨i, m, hk, h3, rfl⟩,
      (bouton _).mpr h0⟩

theorem winningMove_eq_none_iff {l : List Nat} : winningMove l = none ↔ xorSum l = 0 := by
  constructor
  · intro h
    refine Classical.byContradiction fun hs => ?_
    obtain ⟨i, m, he, _⟩ := winningMove_spec hs
    rw [h] at he; cases he
  · intro h
    cases hw : winningMove l with
    | none => rfl
    | some p =>
      obtain ⟨k, hk, _, h2, h3⟩ := winningMoveAux_spec (i := p.1) (m := p.2) hw
      rw [h, Nat.xor_zero] at h2; omega

end IGame

end CombinatorialGames
