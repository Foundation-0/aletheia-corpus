import CombinatorialGames.Impartial

/-!
# Partizan games, dyadic rationals, stars, ups and switches

The order, the group laws, the embedding of all dyadic rationals, and the games that are not
numbers. The order is Conway's recursion on finite games; nothing is assumed about real numbers.
-/

namespace CombinatorialGames

/-- A finite partizan game: the options of Left, then the options of Right. -/
inductive PGame where
  | mk : List PGame → List PGame → PGame

namespace PGame

/-- Left options. -/
def L : PGame → List PGame
  | mk l _ => l
/-- Right options. -/
def R : PGame → List PGame
  | mk _ r => r

@[simp] theorem L_mk (l r : List PGame) : (mk l r).L = l := rfl
@[simp] theorem R_mk (l r : List PGame) : (mk l r).R = r := rfl

theorem ext {G H : PGame} (h1 : G.L = H.L) (h2 : G.R = H.R) : G = H := by
  cases G; cases H; simp only [L, R] at h1 h2; rw [h1, h2]

theorem sizeOf_L {g G : PGame} (h : g ∈ G.L) : sizeOf g < sizeOf G := by
  cases G with
  | mk l r =>
    have := List.sizeOf_lt_of_mem h
    simp only [L, mk.sizeOf_spec] at *
    omega

theorem sizeOf_R {g G : PGame} (h : g ∈ G.R) : sizeOf g < sizeOf G := by
  cases G with
  | mk l r =>
    have := List.sizeOf_lt_of_mem h
    simp only [R, mk.sizeOf_spec] at *
    omega

/-- Induction: assume the claim for all Left and Right options. -/
theorem ind {P : PGame → Prop}
    (h : ∀ G, (∀ g ∈ G.L, P g) → (∀ g ∈ G.R, P g) → P G) (G : PGame) : P G :=
  h G (fun g _ => ind h g) (fun g _ => ind h g)
termination_by sizeOf G
decreasing_by
  · exact sizeOf_L ‹_›
  · exact sizeOf_R ‹_›

/-- The game with no moves. -/
def zero : PGame := mk [] []
instance : OfNat PGame 0 := ⟨zero⟩
@[simp] theorem L_zero : (0 : PGame).L = [] := rfl
@[simp] theorem R_zero : (0 : PGame).R = [] := rfl

/-! ## The order -/

/-- Conway's order: `G ≤ H` when no Left option of `G` is `≥ H` and no Right option of `H` is
`≤ G`. -/
def le (G H : PGame) : Prop :=
  (∀ gL ∈ G.L, ¬ le H gL) ∧ (∀ hR ∈ H.R, ¬ le hR G)
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := sizeOf_L ‹_›; omega
  · have := sizeOf_R ‹_›; omega

instance : LE PGame := ⟨le⟩
instance : LT PGame := ⟨fun G H => G ≤ H ∧ ¬ H ≤ G⟩
/-- Equality of values: each side is at most the other. -/
def Equiv (G H : PGame) : Prop := G ≤ H ∧ H ≤ G
instance : HasEquiv PGame := ⟨Equiv⟩
/-- Neither side is at most the other. -/
def Fuzzy (G H : PGame) : Prop := ¬ G ≤ H ∧ ¬ H ≤ G
@[inherit_doc] infix:50 " ∥ " => Fuzzy

theorem le_iff {G H : PGame} :
    G ≤ H ↔ (∀ gL ∈ G.L, ¬ H ≤ gL) ∧ (∀ hR ∈ H.R, ¬ hR ≤ G) := by
  show le G H ↔ _
  rw [le]; rfl

theorem lt_iff {G H : PGame} : G < H ↔ G ≤ H ∧ ¬ H ≤ G := Iff.rfl
theorem equiv_iff {G H : PGame} : G ≈ H ↔ G ≤ H ∧ H ≤ G := Iff.rfl
theorem fuzzy_iff {G H : PGame} : G ∥ H ↔ ¬ G ≤ H ∧ ¬ H ≤ G := Iff.rfl

theorem not_le_of_left {G H hL : PGame} (h : hL ∈ H.L) (h1 : G ≤ hL) : ¬ H ≤ G :=
  fun h2 => (le_iff.mp h2).1 hL h h1

theorem not_le_of_right {G H gR : PGame} (h : gR ∈ G.R) (h1 : gR ≤ H) : ¬ H ≤ G :=
  fun h2 => (le_iff.mp h2).2 gR h h1

/-- Unfolding of a failed comparison. -/
theorem not_le_iff {G H : PGame} :
    ¬ H ≤ G ↔ (∃ hL ∈ H.L, G ≤ hL) ∨ (∃ gR ∈ G.R, gR ≤ H) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h (le_iff.mpr ⟨fun hL hh h1 => ?_, fun gR hg h1 => ?_⟩)
    · exact hn (.inl ⟨hL, hh, h1⟩)
    · exact hn (.inr ⟨gR, hg, h1⟩)
  · rintro (⟨hL, hh, h1⟩ | ⟨gR, hg, h1⟩)
    · exact not_le_of_left hh h1
    · exact not_le_of_right hg h1

/-- **Reflexivity.** -/
theorem le_refl (G : PGame) : G ≤ G := by
  induction G using ind with
  | h G ihL ihR =>
    exact le_iff.mpr ⟨fun g hg => not_le_of_left hg (ihL g hg),
      fun g hg => not_le_of_right hg (ihR g hg)⟩

/-- **Transitivity.** -/
theorem le_trans {G H K : PGame} (h1 : G ≤ H) (h2 : H ≤ K) : G ≤ K := by
  refine le_iff.mpr ⟨fun gL hg h3 => ?_, fun kR hk h3 => ?_⟩
  · exact (le_iff.mp h1).1 gL hg (le_trans h2 h3)
  · exact (le_iff.mp h2).2 kR hk (le_trans h3 h1)
termination_by sizeOf G + sizeOf H + sizeOf K
decreasing_by
  · have := sizeOf_L hg; omega
  · have := sizeOf_R hk; omega

theorem left_lf {G g : PGame} (h : g ∈ G.L) : ¬ G ≤ g := not_le_of_left h (le_refl g)
theorem lf_right {G g : PGame} (h : g ∈ G.R) : ¬ g ≤ G := not_le_of_right h (le_refl g)

theorem lt_irrefl (G : PGame) : ¬ G < G := fun h => h.2 h.1
theorem lt_of_lt_of_le {G H K : PGame} (h1 : G < H) (h2 : H ≤ K) : G < K :=
  ⟨le_trans h1.1 h2, fun h => h1.2 (le_trans h2 h)⟩
theorem lt_of_le_of_lt {G H K : PGame} (h1 : G ≤ H) (h2 : H < K) : G < K :=
  ⟨le_trans h1 h2.1, fun h => h2.2 (le_trans h h1)⟩
theorem lt_trans {G H K : PGame} (h1 : G < H) (h2 : H < K) : G < K := lt_of_lt_of_le h1 h2.1

theorem equiv_refl (G : PGame) : G ≈ G := ⟨le_refl G, le_refl G⟩
theorem equiv_symm {G H : PGame} (h : G ≈ H) : H ≈ G := ⟨h.2, h.1⟩
theorem equiv_trans {G H K : PGame} (h1 : G ≈ H) (h2 : H ≈ K) : G ≈ K :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩
theorem equiv_of_eq {G H : PGame} (h : G = H) : G ≈ H := h ▸ equiv_refl G

/-- Exactly one of the four relations holds between two games. -/
theorem four_cases (G H : PGame) : G < H ∨ H < G ∨ G ≈ H ∨ G ∥ H := by
  rcases Classical.em (G ≤ H) with h1 | h1 <;> rcases Classical.em (H ≤ G) with h2 | h2
  · exact .inr (.inr (.inl ⟨h1, h2⟩))
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inl ⟨h2, h1⟩)
  · exact .inr (.inr (.inr ⟨h1, h2⟩))

/-- Options may be compared one by one. -/
theorem le_of_options {G H : PGame} (h1 : ∀ gL ∈ G.L, ∃ hL ∈ H.L, gL ≤ hL)
    (h2 : ∀ hR ∈ H.R, ∃ gR ∈ G.R, gR ≤ hR) : G ≤ H := by
  refine le_iff.mpr ⟨fun gL hg => ?_, fun hR hh => ?_⟩
  · obtain ⟨hL, h, hle⟩ := h1 gL hg; exact not_le_of_left h hle
  · obtain ⟨gR, h, hle⟩ := h2 hR hh; exact not_le_of_right h hle

/-! ## Sum and negation -/

theorem map_attach_val {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by
  simp

/-- Disjunctive sum: a move is a move in exactly one component. -/
def add (G H : PGame) : PGame :=
  mk (G.L.attach.map (fun g => add g.1 H) ++ H.L.attach.map (fun h => add G h.1))
    (G.R.attach.map (fun g => add g.1 H) ++ H.R.attach.map (fun h => add G h.1))
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := sizeOf_L g.2; omega
  · have := sizeOf_L h.2; omega
  · have := sizeOf_R g.2; omega
  · have := sizeOf_R h.2; omega

instance : Add PGame := ⟨add⟩

theorem add_eq (G H : PGame) : G + H =
    mk (G.L.map (· + H) ++ H.L.map (G + ·)) (G.R.map (· + H) ++ H.R.map (G + ·)) := by
  show add G H = _
  rw [add, map_attach_val (f := (add · H)), map_attach_val (f := (add G ·)),
    map_attach_val (f := (add · H)), map_attach_val (f := (add G ·))]
  rfl

theorem L_add (G H : PGame) : (G + H).L = G.L.map (· + H) ++ H.L.map (G + ·) := by
  rw [add_eq]; rfl
theorem R_add (G H : PGame) : (G + H).R = G.R.map (· + H) ++ H.R.map (G + ·) := by
  rw [add_eq]; rfl

theorem mem_L_add {G H x : PGame} :
    x ∈ (G + H).L ↔ (∃ g ∈ G.L, x = g + H) ∨ (∃ h ∈ H.L, x = G + h) := by
  rw [L_add, List.mem_append, List.mem_map, List.mem_map]
  simp only [eq_comm]

theorem mem_R_add {G H x : PGame} :
    x ∈ (G + H).R ↔ (∃ g ∈ G.R, x = g + H) ∨ (∃ h ∈ H.R, x = G + h) := by
  rw [R_add, List.mem_append, List.mem_map, List.mem_map]
  simp only [eq_comm]

/-- Negation exchanges the two players. -/
def neg (G : PGame) : PGame :=
  mk (G.R.attach.map fun g => neg g.1) (G.L.attach.map fun g => neg g.1)
termination_by sizeOf G
decreasing_by
  · exact sizeOf_R g.2
  · exact sizeOf_L g.2

instance : Neg PGame := ⟨neg⟩

theorem neg_eq (G : PGame) : -G = mk (G.R.map (- ·)) (G.L.map (- ·)) := by
  show neg G = _
  rw [neg, map_attach_val (f := neg), map_attach_val (f := neg)]; rfl

theorem L_neg (G : PGame) : (-G).L = G.R.map (- ·) := by rw [neg_eq]; rfl
theorem R_neg (G : PGame) : (-G).R = G.L.map (- ·) := by rw [neg_eq]; rfl

theorem mem_L_neg {G x : PGame} : x ∈ (-G).L ↔ ∃ g ∈ G.R, x = -g := by
  rw [L_neg, List.mem_map]; simp only [eq_comm]
theorem mem_R_neg {G x : PGame} : x ∈ (-G).R ↔ ∃ g ∈ G.L, x = -g := by
  rw [R_neg, List.mem_map]; simp only [eq_comm]

theorem neg_zero : -(0 : PGame) = 0 := by rw [neg_eq]; rfl

theorem map_id_of {l : List PGame} {f : PGame → PGame} (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  rw [List.map_congr_left (g := id) h, List.map_id]

theorem neg_neg (G : PGame) : - -G = G := by
  induction G using ind with
  | h G ihL ihR =>
    refine ext ?_ ?_
    · rw [L_neg, R_neg, List.map_map]; exact map_id_of ihL
    · rw [R_neg, L_neg, List.map_map]; exact map_id_of ihR

/-- `G + 0` and `G` are the same game, not only equal in value. -/
theorem add_zero (G : PGame) : G + 0 = G := by
  induction G using ind with
  | h G ihL ihR =>
    refine ext ?_ ?_
    · rw [L_add, L_zero, List.map_nil, List.append_nil]; exact map_id_of ihL
    · rw [R_add, R_zero, List.map_nil, List.append_nil]; exact map_id_of ihR

theorem zero_add (G : PGame) : 0 + G = G := by
  induction G using ind with
  | h G ihL ihR =>
    refine ext ?_ ?_
    · rw [L_add, L_zero, List.map_nil, List.nil_append]; exact map_id_of ihL
    · rw [R_add, R_zero, List.map_nil, List.nil_append]; exact map_id_of ihR

theorem add_zero_equiv (G : PGame) : G + 0 ≈ G := equiv_of_eq (add_zero G)

/-- **Associativity**, as an identity of games. -/
theorem add_assoc (G H K : PGame) : (G + H) + K = G + (H + K) := by
  refine ext ?_ ?_
  · simp only [L_add, List.map_append, List.map_map, List.append_assoc]
    congr 1
    · exact List.map_congr_left fun g hg => add_assoc g H K
    congr 1
    · exact List.map_congr_left fun h hh => add_assoc G h K
    · exact List.map_congr_left fun k hk => add_assoc G H k
  · simp only [R_add, List.map_append, List.map_map, List.append_assoc]
    congr 1
    · exact List.map_congr_left fun g hg => add_assoc g H K
    congr 1
    · exact List.map_congr_left fun h hh => add_assoc G h K
    · exact List.map_congr_left fun k hk => add_assoc G H k
termination_by sizeOf G + sizeOf H + sizeOf K
decreasing_by
  · have := sizeOf_L hg; omega
  · have := sizeOf_L hh; omega
  · have := sizeOf_L hk; omega
  · have := sizeOf_R hg; omega
  · have := sizeOf_R hh; omega
  · have := sizeOf_R hk; omega

theorem add_assoc_equiv (G H K : PGame) : (G + H) + K ≈ G + (H + K) :=
  equiv_of_eq (add_assoc G H K)

theorem neg_add (G H : PGame) : -(G + H) = -G + -H := by
  refine ext ?_ ?_
  · simp only [L_add, L_neg, R_add, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun g hg => neg_add g H
    · exact List.map_congr_left fun h hh => neg_add G h
  · simp only [R_add, R_neg, L_add, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun g hg => neg_add g H
    · exact List.map_congr_left fun h hh => neg_add G h
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := sizeOf_R hg; omega
  · have := sizeOf_R hh; omega
  · have := sizeOf_L hg; omega
  · have := sizeOf_L hh; omega

theorem add_comm_le (G H : PGame) : G + H ≤ H + G := by
  refine le_of_options (fun x hx => ?_) (fun x hx => ?_)
  · rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
    · exact ⟨H + g, mem_L_add.mpr (.inr ⟨g, hg, rfl⟩), add_comm_le g H⟩
    · exact ⟨h + G, mem_L_add.mpr (.inl ⟨h, hh, rfl⟩), add_comm_le G h⟩
  · rcases mem_R_add.mp hx with ⟨h, hh, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨G + h, mem_R_add.mpr (.inr ⟨h, hh, rfl⟩), add_comm_le G h⟩
    · exact ⟨g + H, mem_R_add.mpr (.inl ⟨g, hg, rfl⟩), add_comm_le g H⟩
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := sizeOf_L hg; omega
  · have := sizeOf_L hh; omega
  · have := sizeOf_R hh; omega
  · have := sizeOf_R hg; omega

/-- **Commutativity** up to value. -/
theorem add_comm (G H : PGame) : G + H ≈ H + G := ⟨add_comm_le G H, add_comm_le H G⟩

/-- **Monotonicity of the sum.** -/
theorem add_le_add_right {G H : PGame} (h : G ≤ H) (K : PGame) : G + K ≤ H + K := by
  refine le_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨k, hk, rfl⟩
    · rcases not_le_iff.mp ((le_iff.mp h).1 g hg) with ⟨hL, hh, hle⟩ | ⟨gR, hgR, hle⟩
      · exact not_le_of_left (mem_L_add.mpr (.inl ⟨hL, hh, rfl⟩)) (add_le_add_right hle K)
      · exact not_le_of_right (mem_R_add.mpr (.inl ⟨gR, hgR, rfl⟩)) (add_le_add_right hle K)
    · exact not_le_of_left (mem_L_add.mpr (.inr ⟨k, hk, rfl⟩)) (add_le_add_right h k)
  · rcases mem_R_add.mp hx with ⟨r, hr, rfl⟩ | ⟨k, hk, rfl⟩
    · rcases not_le_iff.mp ((le_iff.mp h).2 r hr) with ⟨rL, hrL, hle⟩ | ⟨gR, hgR, hle⟩
      · exact not_le_of_left (mem_L_add.mpr (.inl ⟨rL, hrL, rfl⟩)) (add_le_add_right hle K)
      · exact not_le_of_right (mem_R_add.mpr (.inl ⟨gR, hgR, rfl⟩)) (add_le_add_right hle K)
    · exact not_le_of_right (mem_R_add.mpr (.inr ⟨k, hk, rfl⟩)) (add_le_add_right h k)
termination_by sizeOf G + sizeOf H + sizeOf K
decreasing_by
  · have := sizeOf_L hg; have := sizeOf_L hh; omega
  · have := sizeOf_L hg; have := sizeOf_R hgR; omega
  · have := sizeOf_L hk; omega
  · have := sizeOf_R hr; have := sizeOf_L hrL; omega
  · have := sizeOf_R hr; have := sizeOf_R hgR; omega
  · have := sizeOf_R hk; omega

theorem add_le_add_left {G H : PGame} (h : G ≤ H) (K : PGame) : K + G ≤ K + H :=
  le_trans (add_comm_le K G) (le_trans (add_le_add_right h K) (add_comm_le H K))

theorem add_le_add {G H K M : PGame} (h1 : G ≤ H) (h2 : K ≤ M) : G + K ≤ H + M :=
  le_trans (add_le_add_right h1 K) (add_le_add_left h2 H)

theorem add_congr {G H K M : PGame} (h1 : G ≈ H) (h2 : K ≈ M) : G + K ≈ H + M :=
  ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

theorem add_neg_le (G : PGame) : G + -G ≤ 0 := by
  refine le_iff.mpr ⟨fun x hx => ?_, fun x hx => by cases hx⟩
  rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
  · exact not_le_of_right (mem_R_add.mpr (.inr ⟨-g, mem_R_neg.mpr ⟨g, hg, rfl⟩, rfl⟩))
      (add_neg_le g)
  · obtain ⟨g, hg, rfl⟩ := mem_L_neg.mp hh
    exact not_le_of_right (mem_R_add.mpr (.inl ⟨g, hg, rfl⟩)) (add_neg_le g)
termination_by sizeOf G
decreasing_by
  · exact sizeOf_L hg
  · exact sizeOf_R hg

theorem le_add_neg (G : PGame) : 0 ≤ G + -G := by
  refine le_iff.mpr ⟨fun x hx => (by cases hx), fun x hx => ?_⟩
  rcases mem_R_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
  · exact not_le_of_left (mem_L_add.mpr (.inr ⟨-g, mem_L_neg.mpr ⟨g, hg, rfl⟩, rfl⟩))
      (le_add_neg g)
  · obtain ⟨g, hg, rfl⟩ := mem_R_neg.mp hh
    exact not_le_of_left (mem_L_add.mpr (.inl ⟨g, hg, rfl⟩)) (le_add_neg g)
termination_by sizeOf G
decreasing_by
  · exact sizeOf_R hg
  · exact sizeOf_L hg

/-- **Inverse.** `G + -G` has value zero, for every finite game. -/
theorem add_neg (G : PGame) : G + -G ≈ 0 := ⟨add_neg_le G, le_add_neg G⟩

theorem neg_add_self (G : PGame) : -G + G ≈ 0 := equiv_trans (add_comm _ _) (add_neg G)

theorem add_neg_cancel_right (G K : PGame) : (G + K) + -K ≈ G := by
  have h := add_congr (equiv_refl G) (add_neg K)
  rw [add_zero, ← add_assoc] at h; exact h

theorem neg_add_cancel_right (G K : PGame) : (G + -K) + K ≈ G := by
  have h := add_congr (equiv_refl G) (neg_add_self K)
  rw [add_zero, ← add_assoc] at h; exact h

theorem le_of_add_le_add_right {G H K : PGame} (h : G + K ≤ H + K) : G ≤ H :=
  le_trans (add_neg_cancel_right G K).2
    (le_trans (add_le_add_right h (-K)) (add_neg_cancel_right H K).1)

theorem add_le_add_right_iff {G H K : PGame} : G + K ≤ H + K ↔ G ≤ H :=
  ⟨le_of_add_le_add_right, fun h => add_le_add_right h K⟩

theorem add_lt_add_right {G H : PGame} (h : G < H) (K : PGame) : G + K < H + K :=
  ⟨add_le_add_right h.1 K, fun h1 => h.2 (le_of_add_le_add_right h1)⟩

theorem add_lt_add_left {G H : PGame} (h : G < H) (K : PGame) : K + G < K + H :=
  lt_of_le_of_lt (add_comm_le K G) (lt_of_lt_of_le (add_lt_add_right h K) (add_comm_le H K))

/-- Moving a summand across the order. -/
theorem le_iff_add_neg_le {G H : PGame} : G ≤ H ↔ G + -H ≤ 0 :=
  ⟨fun h => le_trans (add_le_add_right h (-H)) (add_neg_le H), fun h =>
    le_of_add_le_add_right (K := -H) (le_trans h (le_add_neg H))⟩

theorem le_iff_zero_le_add_neg {G H : PGame} : G ≤ H ↔ 0 ≤ H + -G :=
  ⟨fun h => le_trans (le_add_neg G) (add_le_add_right h (-G)), fun h =>
    le_of_add_le_add_right (K := -G) (le_trans (add_neg_le G) h)⟩

/-- Negation reverses the order. -/
theorem neg_le_neg {G H : PGame} (h : G ≤ H) : -H ≤ -G := by
  have h1 := le_iff_add_neg_le.mp h
  rw [le_iff_add_neg_le, neg_neg]
  exact le_trans (add_comm_le _ _) h1

theorem neg_le_neg_iff {G H : PGame} : -H ≤ -G ↔ G ≤ H :=
  ⟨fun h => by have := neg_le_neg h; rwa [neg_neg, neg_neg] at this, neg_le_neg⟩

theorem neg_congr {G H : PGame} (h : G ≈ H) : -G ≈ -H := ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem add_pos {G H : PGame} (h1 : 0 < G) (h2 : 0 ≤ H) : 0 < G + H := by
  have h := add_le_add_left h2 G
  rw [add_zero] at h
  exact lt_of_lt_of_le h1 h

/-! ## Dyadic rationals -/

/-- The game of a natural number. -/
def natGame : Nat → PGame
  | 0 => 0
  | n + 1 => mk [natGame n] []

/-- The game of an integer. -/
def intGame : Int → PGame
  | .ofNat n => natGame n
  | .negSucc n => -natGame (n + 1)

/-- The canonical game of `k / 2 ^ n`. -/
def dyadic (k : Int) : Nat → PGame
  | 0 => intGame k
  | n + 1 => if k % 2 = 0 then dyadic (k / 2) n else mk [dyadic (k / 2) n] [dyadic (k / 2 + 1) n]

theorem even_or_odd (k : Int) : k % 2 = 0 ∨ k % 2 = 1 := by omega

theorem dyadic_even (m : Int) (n : Nat) : dyadic (2 * m) (n + 1) = dyadic m n := by
  rw [dyadic]
  split
  · rw [Int.mul_ediv_cancel_left _ (by omega)]
  · omega

/-- **Canonical form** of an odd numerator: the two neighbours at the same level. -/
theorem dyadic_odd {k : Int} {n : Nat} (hk : k % 2 = 1) :
    dyadic k (n + 1) = mk [dyadic (k - 1) (n + 1)] [dyadic (k + 1) (n + 1)] := by
  have h1 : dyadic (k - 1) (n + 1) = dyadic (k / 2) n := by
    rw [← dyadic_even (k / 2) n]; congr 1; omega
  have h2 : dyadic (k + 1) (n + 1) = dyadic (k / 2 + 1) n := by
    rw [← dyadic_even (k / 2 + 1) n]; congr 1; omega
  rw [h1, h2]
  conv => lhs; rw [dyadic]
  split
  · omega
  · rfl

/-- **Conway's simplest form** `(2 m + 1) / 2 ^ (n + 1) = {m / 2 ^ n | (m + 1) / 2 ^ n}`. -/
theorem dyadic_between (m : Int) (n : Nat) :
    dyadic (2 * m + 1) (n + 1) = mk [dyadic m n] [dyadic (m + 1) n] := by
  rw [dyadic_odd (by omega), show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, dyadic_even, dyadic_even]

theorem dyadic_lift (k : Int) (n j : Nat) : dyadic (k * 2 ^ j) (n + j) = dyadic k n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, Int.pow_succ, ← Int.mul_assoc, Int.mul_comm _ 2]; exact dyadic_even _ _

theorem dyadic_zero (n : Nat) : dyadic 0 n = 0 := by
  have := dyadic_lift 0 0 n
  rw [Int.zero_mul, Nat.zero_add] at this
  rw [this]; rfl

theorem mem_L_intGame {k : Int} {g : PGame} :
    g ∈ (intGame k).L ↔ 0 < k ∧ g = intGame (k - 1) := by
  match k with
  | .ofNat 0 => exact ⟨fun h => (by cases h), fun h => absurd h.1 (by decide)⟩
  | .ofNat (n + 1) =>
    have : intGame (Int.ofNat (n + 1) - 1) = natGame n := by
      rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by simp only [Int.ofNat_eq_natCast]; omega]; rfl
    rw [this]
    exact ⟨fun h => ⟨by simp only [Int.ofNat_eq_natCast]; omega, List.mem_singleton.mp h⟩,
      fun h => List.mem_singleton.mpr h.2⟩
  | .negSucc n =>
    refine ⟨fun h => ?_, fun h => absurd h.1 (by omega)⟩
    rw [intGame, mem_L_neg] at h
    obtain ⟨r, hr, _⟩ := h
    cases hr

theorem intGame_neg (k : Int) : -intGame k = intGame (-k) := by
  match k with
  | .ofNat 0 => exact neg_zero
  | .ofNat (n + 1) => rfl
  | .negSucc n =>
    show - -natGame (n + 1) = _
    rw [neg_neg]; rfl

theorem mem_R_intGame {k : Int} {g : PGame} :
    g ∈ (intGame k).R ↔ k < 0 ∧ g = intGame (k + 1) := by
  have e : intGame k = -intGame (-k) := by rw [intGame_neg, Int.neg_neg]
  rw [e, mem_R_neg]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨h1, rfl⟩ := mem_L_intGame.mp hr
    exact ⟨by omega, by rw [intGame_neg]; congr 1; omega⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨intGame (-k - 1), mem_L_intGame.mpr ⟨by omega, rfl⟩,
      by rw [intGame_neg]; congr 1; omega⟩

/-- Left options of a dyadic are smaller dyadics of the same level. -/
theorem mem_L_dyadic {k : Int} {n : Nat} {g : PGame} (h : g ∈ (dyadic k n).L) :
    ∃ j, j < k ∧ g = dyadic j n := by
  induction n generalizing k with
  | zero =>
    obtain ⟨_, rfl⟩ := mem_L_intGame.mp h
    exact ⟨k - 1, by omega, rfl⟩
  | succ n ih =>
    rcases even_or_odd k with hk | hk
    · rw [show k = 2 * (k / 2) by omega, dyadic_even] at h
      obtain ⟨j, hj, rfl⟩ := ih h
      exact ⟨2 * j, by omega, (dyadic_even j n).symm⟩
    · rw [dyadic_odd hk] at h
      exact ⟨k - 1, by omega, List.mem_singleton.mp h⟩

theorem mem_R_dyadic {k : Int} {n : Nat} {g : PGame} (h : g ∈ (dyadic k n).R) :
    ∃ j, k < j ∧ g = dyadic j n := by
  induction n generalizing k with
  | zero =>
    obtain ⟨_, rfl⟩ := mem_R_intGame.mp h
    exact ⟨k + 1, by omega, rfl⟩
  | succ n ih =>
    rcases even_or_odd k with hk | hk
    · rw [show k = 2 * (k / 2) by omega, dyadic_even] at h
      obtain ⟨j, hj, rfl⟩ := ih h
      exact ⟨2 * j, by omega, (dyadic_even j n).symm⟩
    · rw [dyadic_odd hk] at h
      exact ⟨k + 1, by omega, List.mem_singleton.mp h⟩

theorem odd_mem_L {k : Int} {n : Nat} (hk : k % 2 = 1) :
    dyadic (k - 1) (n + 1) ∈ (dyadic k (n + 1)).L := by
  rw [dyadic_odd hk]; exact List.mem_singleton.mpr rfl
theorem odd_mem_R {k : Int} {n : Nat} (hk : k % 2 = 1) :
    dyadic (k + 1) (n + 1) ∈ (dyadic k (n + 1)).R := by
  rw [dyadic_odd hk]; exact List.mem_singleton.mpr rfl

/-- The induction step for the order at one level. The hypothesis says that a wrongly ordered
pair has a neighbour among its options, or is already settled at the level below. -/
theorem dyadic_order_step {n : Nat}
    (red : ∀ k l : Int, l < k → dyadic (k - 1) n ∈ (dyadic k n).L ∨
      dyadic (l + 1) n ∈ (dyadic l n).R ∨ ¬ dyadic k n ≤ dyadic l n) (k l : Int) :
    dyadic k n ≤ dyadic l n ↔ k ≤ l := by
  constructor
  · intro h
    refine Int.le_of_not_gt fun hlt => ?_
    rcases red k l hlt with hm | hm | hm
    · refine not_le_of_left hm ?_ h
      exact (dyadic_order_step red l (k - 1)).mpr (by omega)
    · refine not_le_of_right hm ?_ h
      exact (dyadic_order_step red (l + 1) k).mpr (by omega)
    · exact hm h
  · intro h
    refine le_iff.mpr ⟨fun g hg h1 => ?_, fun g hg h1 => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hg
      have := (dyadic_order_step red l j).mp h1; omega
    · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hg
      have := (dyadic_order_step red j k).mp h1; omega
termination_by sizeOf (dyadic k n) + sizeOf (dyadic l n)
decreasing_by
  · have := sizeOf_L hm; omega
  · have := sizeOf_R hm; omega
  · have := sizeOf_L hg; omega
  · have := sizeOf_R hg; omega

theorem dyadic_le_level (n : Nat) (k l : Int) : dyadic k n ≤ dyadic l n ↔ k ≤ l := by
  induction n generalizing k l with
  | zero =>
    refine dyadic_order_step (fun k l h => ?_) k l
    rcases Int.lt_or_le 0 k with hk | hk
    · exact .inl (mem_L_intGame.mpr ⟨hk, rfl⟩)
    · exact .inr (.inl (mem_R_intGame.mpr ⟨by omega, rfl⟩))
  | succ n ih =>
    refine dyadic_order_step (fun k l h => ?_) k l
    rcases even_or_odd k with hk | hk
    · rcases even_or_odd l with hl | hl
      · refine .inr (.inr ?_)
        rw [show k = 2 * (k / 2) by omega, show l = 2 * (l / 2) by omega, dyadic_even,
          dyadic_even, ih]
        omega
      · exact .inr (.inl (odd_mem_R hl))
    · exact .inl (odd_mem_L hk)

theorem dyadic_lt_level (n : Nat) (k l : Int) : dyadic k n < dyadic l n ↔ k < l := by
  rw [lt_iff, dyadic_le_level, dyadic_le_level]; omega

theorem dyadic_common (k l : Int) (m n : Nat) :
    dyadic k m = dyadic (k * 2 ^ n) (m + n) ∧ dyadic l n = dyadic (l * 2 ^ m) (m + n) := by
  refine ⟨(dyadic_lift k m n).symm, ?_⟩
  rw [Nat.add_comm]; exact (dyadic_lift l n m).symm

/-- **Order embedding.** Dyadic games compare exactly like the rationals `k / 2 ^ n`. -/
theorem dyadic_le_iff (k1 k2 : Int) (n1 n2 : Nat) :
    dyadic k1 n1 ≤ dyadic k2 n2 ↔ k1 * 2 ^ n2 ≤ k2 * 2 ^ n1 := by
  obtain ⟨h1, h2⟩ := dyadic_common k1 k2 n1 n2
  rw [h1, h2, dyadic_le_level]

theorem dyadic_lt_iff (k1 k2 : Int) (n1 n2 : Nat) :
    dyadic k1 n1 < dyadic k2 n2 ↔ k1 * 2 ^ n2 < k2 * 2 ^ n1 := by
  rw [lt_iff, dyadic_le_iff, dyadic_le_iff]; omega

theorem dyadic_equiv_iff (k1 k2 : Int) (n1 n2 : Nat) :
    dyadic k1 n1 ≈ dyadic k2 n2 ↔ k1 * 2 ^ n2 = k2 * 2 ^ n1 := by
  rw [equiv_iff, dyadic_le_iff, dyadic_le_iff]; omega

/-- Two dyadic games are never fuzzy. -/
theorem dyadic_not_fuzzy (k1 k2 : Int) (n1 n2 : Nat) : ¬ dyadic k1 n1 ∥ dyadic k2 n2 := by
  rw [fuzzy_iff, dyadic_le_iff, dyadic_le_iff]; omega

theorem dyadic_pos_iff {k : Int} {n : Nat} : 0 < dyadic k n ↔ 0 < k := by
  rw [← dyadic_zero n, dyadic_lt_level]
theorem dyadic_neg_iff {k : Int} {n : Nat} : dyadic k n < 0 ↔ k < 0 := by
  rw [← dyadic_zero n, dyadic_lt_level]

/-- Negation of dyadics, as an identity of games. -/
theorem dyadic_neg (k : Int) (n : Nat) : -dyadic k n = dyadic (-k) n := by
  induction n generalizing k with
  | zero => exact intGame_neg k
  | succ n ih =>
    rcases even_or_odd k with hk | hk
    · rw [show k = 2 * (k / 2) by omega, show -(2 * (k / 2)) = 2 * (-(k / 2)) by omega,
        dyadic_even, dyadic_even, ih]
    · have e1 : dyadic k (n + 1) = dyadic (2 * (k / 2) + 1) (n + 1) := by congr 1; omega
      have e2 : dyadic (-k) (n + 1) = dyadic (2 * (-(k / 2) - 1) + 1) (n + 1) := by
        congr 1; omega
      rw [e1, e2, dyadic_between, dyadic_between, neg_eq]
      simp only [R_mk, L_mk, List.map_cons, List.map_nil, ih]
      rw [show -(k / 2 + 1) = -(k / 2) - 1 by omega,
        show -(k / 2) - 1 + 1 = -(k / 2) by omega]

/-- The induction step for sums at one level. -/
theorem dyadic_add_step {n : Nat}
    (red : ∀ k l : Int, (dyadic k n + dyadic l n ≈ dyadic (k + l) n) ∨
      ((∀ g, g ∈ (dyadic (k + l) n).L →
          dyadic (k - 1) n ∈ (dyadic k n).L ∨ dyadic (l - 1) n ∈ (dyadic l n).L) ∧
        (∀ g, g ∈ (dyadic (k + l) n).R →
          dyadic (k + 1) n ∈ (dyadic k n).R ∨ dyadic (l + 1) n ∈ (dyadic l n).R)))
    (k l : Int) : dyadic k n + dyadic l n ≈ dyadic (k + l) n := by
  rcases red k l with h | ⟨hL, hR⟩
  · exact h
  have ord := dyadic_le_level n
  refine ⟨le_iff.mpr ⟨fun x hx h1 => ?_, fun x hx => ?_⟩,
    le_iff.mpr ⟨fun x hx => ?_, fun x hx h1 => ?_⟩⟩
  · rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hg
      have := (ord _ _).mp (le_trans h1 (dyadic_add_step red j l).1); omega
    · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hg
      have := (ord _ _).mp (le_trans h1 (dyadic_add_step red k j).1); omega
  · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hx
    rcases hR _ hx with hm | hm
    · refine not_le_of_right (mem_R_add.mpr (.inl ⟨_, hm, rfl⟩)) ?_
      exact le_trans (dyadic_add_step red (k + 1) l).1 ((ord _ _).mpr (by omega))
    · refine not_le_of_right (mem_R_add.mpr (.inr ⟨_, hm, rfl⟩)) ?_
      exact le_trans (dyadic_add_step red k (l + 1)).1 ((ord _ _).mpr (by omega))
  · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hx
    rcases hL _ hx with hm | hm
    · refine not_le_of_left (mem_L_add.mpr (.inl ⟨_, hm, rfl⟩)) ?_
      exact le_trans ((ord _ _).mpr (by omega)) (dyadic_add_step red (k - 1) l).2
    · refine not_le_of_left (mem_L_add.mpr (.inr ⟨_, hm, rfl⟩)) ?_
      exact le_trans ((ord _ _).mpr (by omega)) (dyadic_add_step red k (l - 1)).2
  · rcases mem_R_add.mp hx with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hg
      have := (ord _ _).mp (le_trans (dyadic_add_step red j l).2 h1); omega
    · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hg
      have := (ord _ _).mp (le_trans (dyadic_add_step red k j).2 h1); omega
termination_by sizeOf (dyadic k n) + sizeOf (dyadic l n)
decreasing_by
  · have := sizeOf_L hg; omega
  · have := sizeOf_L hg; omega
  · have := sizeOf_R hm; omega
  · have := sizeOf_R hm; omega
  · have := sizeOf_L hm; omega
  · have := sizeOf_L hm; omega
  · have := sizeOf_R hg; omega
  · have := sizeOf_R hg; omega

theorem dyadic_add_level (n : Nat) (k l : Int) :
    dyadic k n + dyadic l n ≈ dyadic (k + l) n := by
  induction n generalizing k l with
  | zero =>
    refine dyadic_add_step (fun k l => .inr ⟨fun g hg => ?_, fun g hg => ?_⟩) k l
    · have h := (mem_L_intGame.mp hg).1
      rcases Int.lt_or_le 0 k with hk | hk
      · exact .inl (mem_L_intGame.mpr ⟨hk, rfl⟩)
      · exact .inr (mem_L_intGame.mpr ⟨by omega, rfl⟩)
    · have h := (mem_R_intGame.mp hg).1
      rcases Int.lt_or_le k 0 with hk | hk
      · exact .inl (mem_R_intGame.mpr ⟨hk, rfl⟩)
      · exact .inr (mem_R_intGame.mpr ⟨by omega, rfl⟩)
  | succ n ih =>
    refine dyadic_add_step (fun k l => ?_) k l
    rcases even_or_odd k with hk | hk
    · rcases even_or_odd l with hl | hl
      · left
        have h := ih (k / 2) (l / 2)
        rw [← dyadic_even (k / 2), ← dyadic_even (l / 2), ← dyadic_even (k / 2 + l / 2)] at h
        rwa [show 2 * (k / 2) = k by omega, show 2 * (l / 2) = l by omega,
          show 2 * (k / 2 + l / 2) = k + l by omega] at h
      · exact .inr ⟨fun _ _ => .inr (odd_mem_L hl), fun _ _ => .inr (odd_mem_R hl)⟩
    · exact .inr ⟨fun _ _ => .inl (odd_mem_L hk), fun _ _ => .inl (odd_mem_R hk)⟩

/-- **Additive embedding.** Sums of dyadic games are the dyadic games of the sums. -/
theorem dyadic_add (k1 k2 : Int) (n1 n2 : Nat) :
    dyadic k1 n1 + dyadic k2 n2 ≈ dyadic (k1 * 2 ^ n2 + k2 * 2 ^ n1) (n1 + n2) := by
  obtain ⟨h1, h2⟩ := dyadic_common k1 k2 n1 n2
  rw [h1, h2]; exact dyadic_add_level _ _ _

/-! ## Numbers, simplicity and number avoidance -/

/-- A game is a number when every option is a number and Left options lie below Right options. -/
inductive Numeric : PGame → Prop where
  | intro (G : PGame) (h : ∀ g ∈ G.L, ∀ r ∈ G.R, g < r) (hL : ∀ g ∈ G.L, Numeric g)
      (hR : ∀ r ∈ G.R, Numeric r) : Numeric G

theorem dyadic_numeric (k : Int) (n : Nat) : Numeric (dyadic k n) := by
  refine .intro _ (fun g hg r hr => ?_) (fun g hg => ?_) (fun r hr => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_L_dyadic hg
    obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hr
    exact (dyadic_lt_level n i j).mpr (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_L_dyadic hg; exact dyadic_numeric i n
  · obtain ⟨i, hi, rfl⟩ := mem_R_dyadic hr; exact dyadic_numeric i n
termination_by sizeOf (dyadic k n)
decreasing_by
  · exact sizeOf_L hg
  · exact sizeOf_R hr

/-- `x` lies strictly between the Left and the Right options of `G`. -/
def Fits (G x : PGame) : Prop := (∀ g ∈ G.L, ¬ x ≤ g) ∧ (∀ r ∈ G.R, ¬ r ≤ x)

/-- **Simplicity theorem.** If a dyadic number fits in `G`, and none of its own options fits,
then `G` equals that number. -/
theorem simplicity {G : PGame} {k : Int} {n : Nat} (hfit : Fits G (dyadic k n))
    (hL : ∀ x ∈ (dyadic k n).L, ¬ Fits G x) (hR : ∀ x ∈ (dyadic k n).R, ¬ Fits G x) :
    G ≈ dyadic k n := by
  refine ⟨le_iff.mpr ⟨hfit.1, fun x hx => ?_⟩, le_iff.mpr ⟨fun x hx => ?_, hfit.2⟩⟩
  · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hx
    refine fun h1 => hR _ hx ⟨fun g hg h2 => ?_, fun r hr h2 => ?_⟩
    · exact hfit.1 g hg (le_trans ((dyadic_le_level n k j).mpr (by omega)) h2)
    · exact (le_iff.mp h1).2 r hr h2
  · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hx
    refine fun h1 => hL _ hx ⟨fun g hg h2 => ?_, fun r hr h2 => ?_⟩
    · exact (le_iff.mp h1).1 g hg h2
    · exact hfit.2 r hr (le_trans h2 ((dyadic_le_level n j k).mpr (by omega)))

/-- Zero is the simplest number between a negative and a positive one. -/
theorem simplest_zero {a b : Int} {m n : Nat} (ha : a < 0) (hb : 0 < b) :
    mk [dyadic a m] [dyadic b n] ≈ 0 := by
  refine simplicity (k := 0) (n := 0) ⟨fun g hg => ?_, fun r hr => ?_⟩
    (fun x hx => by cases hx) (fun x hx => by cases hx)
  · rw [List.mem_singleton.mp hg]; exact (dyadic_neg_iff.mpr ha).2
  · rw [List.mem_singleton.mp hr]; exact (dyadic_pos_iff.mpr hb).2

/-- **Number avoidance.** If `G` is not equal to a dyadic number and Left wins `G + x` moving
first, where `x` is dyadic, then Left has a winning move in `G`. -/
theorem number_avoidance {G : PGame} (hG : ∀ (j : Int) (m : Nat), ¬ G ≈ dyadic j m)
    (k : Int) (n : Nat) (h : ¬ G + dyadic k n ≤ 0) : ∃ g ∈ G.L, 0 ≤ g + dyadic k n := by
  rcases not_le_iff.mp h with ⟨x, hx, h0⟩ | ⟨x, hx, _⟩
  · rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨g, hg, h0⟩
    · obtain ⟨j, hj, rfl⟩ := mem_L_dyadic hy
      have h1 : ¬ G + dyadic j n ≤ 0 := by
        intro h2
        refine hG (-j) n ?_
        rw [← dyadic_neg]
        refine ⟨?_, ?_⟩
        · rw [le_iff_add_neg_le, neg_neg]; exact h2
        · rw [le_iff_zero_le_add_neg, neg_neg]; exact h0
      obtain ⟨g, hg, h3⟩ := number_avoidance hG j n h1
      exact ⟨g, hg, le_trans h3
        (add_le_add_left ((dyadic_le_level n j k).mpr (by omega)) g)⟩
  · cases hx
termination_by sizeOf (dyadic k n)
decreasing_by exact sizeOf_L hy

/-! ## Impartial games inside partizan games -/

/-- An impartial game is a partizan game whose two players have the same options. -/
def ofIGame (G : IGame) : PGame :=
  mk (G.opts.attach.map fun g => ofIGame g.1) (G.opts.attach.map fun g => ofIGame g.1)
termination_by sizeOf G
decreasing_by
  · exact IGame.sizeOf_lt g.2
  · exact IGame.sizeOf_lt g.2

theorem ofIGame_eq (G : IGame) :
    ofIGame G = mk (G.opts.map ofIGame) (G.opts.map ofIGame) := by
  rw [ofIGame, IGame.map_attach_val (f := ofIGame)]

theorem L_ofIGame (G : IGame) : (ofIGame G).L = G.opts.map ofIGame := by rw [ofIGame_eq]; rfl
theorem R_ofIGame (G : IGame) : (ofIGame G).R = G.opts.map ofIGame := by rw [ofIGame_eq]; rfl

theorem ofIGame_add (G H : IGame) : ofIGame (G + H) = ofIGame G + ofIGame H := by
  have key : (G + H).opts.map ofIGame =
      (G.opts.map ofIGame).map (· + ofIGame H) ++ (H.opts.map ofIGame).map (ofIGame G + ·) := by
    rw [IGame.opts_add, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun g hg => ofIGame_add g H
    · exact List.map_congr_left fun h hh => ofIGame_add G h
  refine ext ?_ ?_
  · rw [L_ofIGame, key, L_add, L_ofIGame, L_ofIGame]
  · rw [R_ofIGame, key, R_add, R_ofIGame, R_ofIGame]
termination_by sizeOf G + sizeOf H
decreasing_by
  · have := IGame.sizeOf_lt hg; omega
  · have := IGame.sizeOf_lt hh; omega

theorem ofIGame_neg (G : IGame) : -ofIGame G = ofIGame G := by
  induction G using IGame.ind with
  | h G ih =>
    refine ext ?_ ?_
    · rw [L_neg, R_ofIGame, L_ofIGame, List.map_map]
      exact List.map_congr_left fun g hg => ih g hg
    · rw [R_neg, L_ofIGame, R_ofIGame, List.map_map]
      exact List.map_congr_left fun g hg => ih g hg

theorem ofIGame_le_zero_iff (G : IGame) :
    (ofIGame G ≤ 0 ↔ IGame.PPos G) ∧ (0 ≤ ofIGame G ↔ IGame.PPos G) := by
  induction G using IGame.ind with
  | h G ih =>
    rw [IGame.pPos_iff, le_iff, le_iff, L_ofIGame, R_ofIGame]
    constructor
    · constructor
      · intro h g hg hp
        exact h.1 _ (List.mem_map_of_mem hg) ((ih g hg).2.mpr hp)
      · intro h
        refine ⟨fun x hx h1 => ?_, fun x hx => by cases hx⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact h g hg ((ih g hg).2.mp h1)
    · constructor
      · intro h g hg hp
        exact h.2 _ (List.mem_map_of_mem hg) ((ih g hg).1.mpr hp)
      · intro h
        refine ⟨fun x hx => (by cases hx), fun x hx h1 => ?_⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact h g hg ((ih g hg).1.mp h1)

/-- **The two notions of equality agree** on impartial games. -/
theorem ofIGame_equiv_iff (G H : IGame) : ofIGame G ≈ ofIGame H ↔ G ≈ H := by
  have h1 : ofIGame G ≤ ofIGame H ↔ IGame.PPos (G + H) := by
    rw [le_iff_add_neg_le, ofIGame_neg, ← ofIGame_add, (ofIGame_le_zero_iff _).1]
  have h2 : ofIGame H ≤ ofIGame G ↔ IGame.PPos (G + H) := by
    rw [le_iff_zero_le_add_neg, ofIGame_neg, ← ofIGame_add, (ofIGame_le_zero_iff _).2]
  rw [equiv_iff, h1, h2]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Every impartial game is its own negative, so twice it is zero. -/
theorem ofIGame_add_self (G : IGame) : ofIGame G + ofIGame G ≈ 0 := by
  have h := add_neg (ofIGame G)
  rwa [ofIGame_neg] at h

/-! ## All-small games are infinitesimal -/

/-- In every position, either both players can move or neither can. -/
inductive AllSmall : PGame → Prop where
  | intro (G : PGame) (h : G.L = [] ↔ G.R = []) (hL : ∀ g ∈ G.L, AllSmall g)
      (hR : ∀ g ∈ G.R, AllSmall g) : AllSmall G

theorem allSmall_zero : AllSmall 0 :=
  .intro _ ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ h => by cases h) (fun _ h => by cases h)

theorem allSmall_add {G H : PGame} (h1 : AllSmall G) (h2 : AllSmall H) : AllSmall (G + H) := by
  induction h1 generalizing H with
  | intro G hG hGL hGR ihL ihR =>
    induction h2 with
    | intro H hH hHL hHR jhL jhR =>
      refine .intro _ ?_ (fun x hx => ?_) (fun x hx => ?_)
      · rw [L_add, R_add]; simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, hG, hH]
      · rcases mem_L_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
        · exact ihL g hg (.intro H hH hHL hHR)
        · exact jhL h hh
      · rcases mem_R_add.mp hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
        · exact ihR g hg (.intro H hH hHL hHR)
        · exact jhR h hh

theorem allSmall_neg {G : PGame} (h : AllSmall G) : AllSmall (-G) := by
  induction h with
  | intro G hG _ _ ihL ihR =>
    refine .intro _ ?_ (fun x hx => ?_) (fun x hx => ?_)
    · rw [L_neg, R_neg]; simp only [List.map_eq_nil_iff, hG]
    · obtain ⟨g, hg, rfl⟩ := mem_L_neg.mp hx; exact ihR g hg
    · obtain ⟨g, hg, rfl⟩ := mem_R_neg.mp hx; exact ihL g hg

theorem allSmall_ofIGame (G : IGame) : AllSmall (ofIGame G) := by
  induction G using IGame.ind with
  | h G ih =>
    refine .intro _ ?_ (fun x hx => ?_) (fun x hx => ?_)
    · rw [L_ofIGame, R_ofIGame]
    · rw [L_ofIGame] at hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact ih g hg
    · rw [R_ofIGame] at hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact ih g hg

theorem dyadic_one_L (n : Nat) : 0 ∈ (dyadic 1 n).L := by
  cases n with
  | zero => exact List.mem_singleton.mpr rfl
  | succ n =>
    have := odd_mem_L (k := 1) (n := n) (by decide)
    rwa [show (1 : Int) - 1 = 0 from rfl, dyadic_zero] at this

theorem dyadic_one_R {n : Nat} {g : PGame} (h : g ∈ (dyadic 1 n).R) :
    ∃ m, m < n ∧ g = dyadic 1 m := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [dyadic_odd (by decide)] at h
    refine ⟨n, by omega, ?_⟩
    rw [List.mem_singleton.mp h]; exact dyadic_even 1 n

/-- **Lawnmower theorem.** Every all-small game is below every positive dyadic number. -/
theorem allSmall_lt_dyadic {G : PGame} (hG : AllSmall G) (n : Nat) : G < dyadic 1 n := by
  induction n using Nat.strongRecOn generalizing G with
  | _ n ihn =>
    induction hG with
    | intro G hG hGL hGR ihL ihR =>
      have hAS : AllSmall G := .intro G hG hGL hGR
      refine ⟨le_iff.mpr ⟨fun g hg => (ihL g hg).2, fun r hr => ?_⟩, ?_⟩
      · obtain ⟨m, hm, rfl⟩ := dyadic_one_R hr
        exact (ihn m hm hAS).2
      · by_cases h0 : G.R = []
        · refine not_le_of_left (dyadic_one_L n) (le_iff.mpr ⟨fun g hg => ?_, fun r hr => ?_⟩)
          · rw [hG.mpr h0] at hg; cases hg
          · cases hr
        · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h0
          exact not_le_of_right hr (ihR r hr).1

theorem neg_dyadic_lt_allSmall {G : PGame} (hG : AllSmall G) (n : Nat) : -dyadic 1 n < G := by
  have h := allSmall_lt_dyadic (allSmall_neg hG) n
  refine ⟨?_, fun h1 => h.2 ?_⟩
  · have := neg_le_neg h.1; rwa [neg_neg] at this
  · have := neg_le_neg h1; rwa [neg_neg] at this

theorem allSmall_lt_of_pos {G : PGame} (hG : AllSmall G) {k : Int} {n : Nat} (hk : 0 < k) :
    G < dyadic k n :=
  lt_of_lt_of_le (allSmall_lt_dyadic hG n) ((dyadic_le_level n 1 k).mpr (by omega))

theorem lt_allSmall_of_neg {G : PGame} (hG : AllSmall G) {k : Int} {n : Nat} (hk : k < 0) :
    dyadic k n < G := by
  refine lt_of_le_of_lt ?_ (neg_dyadic_lt_allSmall hG n)
  rw [dyadic_neg]; exact (dyadic_le_level n k (-1)).mpr (by omega)

/-- The only dyadic number that is all-small in value is zero. -/
theorem allSmall_equiv_dyadic {G : PGame} (hG : AllSmall G) {k : Int} {n : Nat}
    (h : G ≈ dyadic k n) : k = 0 ∧ G ≈ 0 := by
  have hk : k = 0 := by
    rcases Int.lt_trichotomy k 0 with h1 | h1 | h1
    · exact absurd h.1 (lt_allSmall_of_neg hG h1).2
    · exact h1
    · exact absurd h.2 (allSmall_lt_of_pos hG h1).2
  subst hk
  rw [dyadic_zero] at h; exact ⟨rfl, h⟩

/-! ## Star -/

/-- The game `* = {0 | 0}`. -/
def star : PGame := mk [0] [0]

theorem star_eq_ofIGame : star = ofIGame (IGame.nim 1) := by
  have h : (IGame.nim 1).opts = [IGame.nim 0] := by rw [IGame.nim]; rfl
  have h0 : (IGame.nim 0).opts = [] := by rw [IGame.nim]; rfl
  have e : ofIGame (IGame.nim 0) = 0 := by rw [ofIGame_eq, h0]; rfl
  rw [ofIGame_eq, h]; simp only [List.map_cons, List.map_nil, e]; rfl

theorem allSmall_star : AllSmall star := star_eq_ofIGame ▸ allSmall_ofIGame _

/-- **Star is fuzzy with zero.** -/
theorem star_fuzzy_zero : star ∥ 0 :=
  ⟨fun h => (le_iff.mp h).1 0 (List.mem_singleton.mpr rfl) (le_refl 0),
    fun h => (le_iff.mp h).2 0 (List.mem_singleton.mpr rfl) (le_refl 0)⟩

/-- **Star plus star is zero.** -/
theorem star_add_star : star + star ≈ 0 := by
  rw [star_eq_ofIGame]; exact ofIGame_add_self _

/-- **Star is not a dyadic number.** -/
theorem star_not_dyadic (k : Int) (n : Nat) : ¬ star ≈ dyadic k n := fun h =>
  star_fuzzy_zero.1 (allSmall_equiv_dyadic allSmall_star h).2.1

/-! ## Up -/

/-- The game `↑ = {0 | *}`. -/
def up : PGame := mk [0] [star]

/-- The sum of `m` copies of a game. -/
def nsmul : Nat → PGame → PGame
  | 0, _ => 0
  | m + 1, G => nsmul m G + G

theorem allSmall_up : AllSmall up := by
  refine .intro _ ⟨fun h => (by cases h), fun h => (by cases h)⟩ (fun g hg => ?_) (fun g hg => ?_)
  · rw [List.mem_singleton.mp hg]; exact allSmall_zero
  · rw [List.mem_singleton.mp hg]; exact allSmall_star

theorem allSmall_nsmul {G : PGame} (h : AllSmall G) (m : Nat) : AllSmall (nsmul m G) := by
  induction m with
  | zero => exact allSmall_zero
  | succ m ih => exact allSmall_add ih h

/-- **Up is strictly positive.** -/
theorem up_pos : 0 < up := by
  refine ⟨le_iff.mpr ⟨fun g hg => (by cases hg), fun r hr => ?_⟩, ?_⟩
  · rw [List.mem_singleton.mp hr]; exact star_fuzzy_zero.1
  · exact fun h => (le_iff.mp h).1 0 (List.mem_singleton.mpr rfl) (le_refl 0)

/-- **Up is below every `1 / 2 ^ n`.** -/
theorem up_lt_dyadic (n : Nat) : up < dyadic 1 n := allSmall_lt_dyadic allSmall_up n

theorem nsmul_up_nonneg (m : Nat) : 0 ≤ nsmul m up := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    have h := add_le_add ih up_pos.1
    rwa [add_zero] at h

theorem nsmul_up_pos {m : Nat} (hm : 0 < m) : 0 < nsmul m up := by
  cases m with
  | zero => omega
  | succ m =>
    exact lt_of_lt_of_le (add_pos up_pos (nsmul_up_nonneg m)) (add_comm_le _ _)

/-- **Every finite multiple of up is below every `1 / 2 ^ n`.** -/
theorem nsmul_up_lt_dyadic (m n : Nat) : nsmul m up < dyadic 1 n :=
  allSmall_lt_dyadic (allSmall_nsmul allSmall_up m) n

/-- The multiples of up increase strictly. -/
theorem nsmul_up_strictMono {i j : Nat} (h : i < j) : nsmul i up < nsmul j up := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := add_lt_add_left up_pos (nsmul j up)
    rw [add_zero] at h1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h2
    · exact h1
    · exact lt_trans (ih h2) h1

theorem nsmul_up_not_dyadic {m : Nat} (hm : 0 < m) (k : Int) (n : Nat) :
    ¬ nsmul m up ≈ dyadic k n := fun h =>
  (nsmul_up_pos hm).2 (allSmall_equiv_dyadic (allSmall_nsmul allSmall_up m) h).2.1

/-- **Up is not a dyadic number.** -/
theorem up_not_dyadic (k : Int) (n : Nat) : ¬ up ≈ dyadic k n := fun h =>
  up_pos.2 (allSmall_equiv_dyadic allSmall_up h).2.1

/-- Up and star are incomparable. -/
theorem up_fuzzy_star : up ∥ star := by
  constructor
  · exact fun h => (le_iff.mp h).2 0 (List.mem_singleton.mpr rfl) up_pos.1
  · exact fun h => (le_iff.mp h).2 star (List.mem_singleton.mpr rfl) (le_refl star)

/-- Twice up is above star. -/
theorem star_lt_two_up : star < up + up := by
  have hpos : 0 < up + up := add_pos up_pos up_pos.1
  have hs : ∀ x, x ≈ star + up → ¬ x ≤ star := by
    intro x hx h
    have h1 : up + star ≤ 0 + star := by
      rw [zero_add]; exact le_trans (add_comm_le _ _) (le_trans hx.2 h)
    exact up_pos.2 (le_of_add_le_add_right h1)
  refine ⟨le_iff.mpr ⟨fun g hg => ?_, fun r hr => ?_⟩, ?_⟩
  · rw [List.mem_singleton.mp hg]; exact hpos.2
  · rcases mem_R_add.mp hr with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · rw [List.mem_singleton.mp hg]; exact hs _ (equiv_refl _)
    · rw [List.mem_singleton.mp hg]; exact hs _ (add_comm _ _)
  · exact fun h => (le_iff.mp h).2 0 (List.mem_singleton.mpr rfl) hpos.1

/-! ## Switches -/

/-- The switch `±x = {x | -x}`. -/
def switch (x : PGame) : PGame := mk [x] [-x]

theorem switch_neg (x : PGame) : -switch x = switch x := by
  rw [neg_eq]; simp only [switch, L_mk, R_mk, List.map_cons, List.map_nil, neg_neg]

/-- A switch and its negative cancel. -/
theorem switch_add_neg (x : PGame) : switch x + -switch x ≈ 0 := add_neg _

theorem switch_add_self (x : PGame) : switch x + switch x ≈ 0 := by
  have h := add_neg (switch x)
  rwa [switch_neg] at h

/-- **Exact upper comparison**: for `x > 0`, `±x ≤ y` holds exactly when `x < y`. -/
theorem switch_le_dyadic {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    switch (dyadic k n) ≤ dyadic l e ↔ dyadic k n < dyadic l e := by
  constructor
  · intro h
    have h1 := (le_iff.mp h).1 _ (List.mem_singleton.mpr rfl)
    rw [dyadic_le_iff] at h1
    rw [dyadic_lt_iff]; omega
  · intro h
    refine le_iff.mpr ⟨fun g hg => ?_, fun r hr => ?_⟩
    · rw [List.mem_singleton.mp hg]; exact h.2
    · obtain ⟨j, hj, rfl⟩ := mem_R_dyadic hr
      refine not_le_of_right (G := switch (dyadic k n)) (List.mem_singleton.mpr rfl) ?_
      have h1 : -dyadic k n ≤ dyadic k n := by
        rw [dyadic_neg, dyadic_le_level]; omega
      exact le_trans h1 (le_trans h.1 ((dyadic_le_level e l j).mpr (by omega)))

/-- **Exact lower comparison**: for `x > 0`, `y ≤ ±x` holds exactly when `y < -x`. -/
theorem dyadic_le_switch {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    dyadic l e ≤ switch (dyadic k n) ↔ dyadic l e < -dyadic k n := by
  rw [← neg_le_neg_iff, switch_neg, dyadic_neg, switch_le_dyadic hk, dyadic_neg, dyadic_lt_iff,
    dyadic_lt_iff, Int.neg_mul, Int.neg_mul]
  omega

/-- **The confusion interval of a switch is closed**: `±x ∥ y` exactly for `-x ≤ y ≤ x`. -/
theorem switch_fuzzy_iff {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    switch (dyadic k n) ∥ dyadic l e ↔ -dyadic k n ≤ dyadic l e ∧ dyadic l e ≤ dyadic k n := by
  rw [fuzzy_iff, switch_le_dyadic hk, dyadic_le_switch hk, dyadic_neg, dyadic_lt_iff,
    dyadic_lt_iff, dyadic_le_iff, dyadic_le_iff]
  omega

theorem switch_lt_iff {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    switch (dyadic k n) < dyadic l e ↔ dyadic k n < dyadic l e := by
  rw [lt_iff, switch_le_dyadic hk, dyadic_le_switch hk, dyadic_neg, dyadic_lt_iff,
    dyadic_lt_iff, Int.neg_mul]
  have : 0 < k * 2 ^ e := Int.mul_pos hk (Int.pow_pos (by decide))
  omega

theorem lt_switch_iff {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    dyadic l e < switch (dyadic k n) ↔ dyadic l e < -dyadic k n := by
  rw [lt_iff, switch_le_dyadic hk, dyadic_le_switch hk, dyadic_neg, dyadic_lt_iff,
    dyadic_lt_iff, Int.neg_mul]
  have : 0 < k * 2 ^ e := Int.mul_pos hk (Int.pow_pos (by decide))
  omega

/-- **A switch is fuzzy with zero.** -/
theorem switch_fuzzy_zero {k : Int} {n : Nat} (hk : 0 < k) : switch (dyadic k n) ∥ 0 := by
  rw [← dyadic_zero n, switch_fuzzy_iff hk, dyadic_neg, dyadic_le_level, dyadic_le_level]
  omega

/-- **The endpoints are fuzzy too**, so `±x < x` and `-x < ±x` are both false. -/
theorem switch_fuzzy_endpoints {k : Int} {n : Nat} (hk : 0 < k) :
    switch (dyadic k n) ∥ dyadic k n ∧ switch (dyadic k n) ∥ -dyadic k n := by
  constructor
  · rw [switch_fuzzy_iff hk, dyadic_neg, dyadic_le_level, dyadic_le_level]; omega
  · rw [dyadic_neg, switch_fuzzy_iff hk, dyadic_neg, dyadic_le_level, dyadic_le_level]; omega

theorem switch_not_strictly_between {k : Int} {n : Nat} (hk : 0 < k) :
    ¬ switch (dyadic k n) < dyadic k n ∧ ¬ -dyadic k n < switch (dyadic k n) :=
  ⟨fun h => (switch_fuzzy_endpoints hk).1.1 h.1, fun h => (switch_fuzzy_endpoints hk).2.2 h.1⟩

/-- A switch lies strictly between `-y` and `y` exactly when `y > x`. -/
theorem switch_bounds_iff {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    (-dyadic l e < switch (dyadic k n) ∧ switch (dyadic k n) < dyadic l e) ↔
      dyadic k n < dyadic l e := by
  rw [dyadic_neg, lt_switch_iff hk, switch_lt_iff hk, dyadic_neg, dyadic_lt_iff, dyadic_lt_iff,
    Int.neg_mul, Int.neg_mul]
  omega

/-- **A switch is not a dyadic number.** -/
theorem switch_not_dyadic {k : Int} {n : Nat} (hk : 0 < k) (l : Int) (e : Nat) :
    ¬ switch (dyadic k n) ≈ dyadic l e := by
  intro h
  have h1 := (switch_le_dyadic hk l e).mp h.1
  have h2 := (dyadic_le_switch hk l e).mp h.2
  rw [dyadic_lt_iff] at h1
  rw [dyadic_neg, dyadic_lt_iff, Int.neg_mul] at h2
  have : 0 < k * 2 ^ e := Int.mul_pos hk (Int.pow_pos (by decide))
  omega

end PGame

end CombinatorialGames
