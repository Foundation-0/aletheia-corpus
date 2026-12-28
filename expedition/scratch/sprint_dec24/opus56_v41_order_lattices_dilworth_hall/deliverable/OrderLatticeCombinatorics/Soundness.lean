import OrderLatticeCombinatorics.Checker
import OrderLatticeCombinatorics.Lattice
import OrderLatticeCombinatorics.Matching

/-!
# Soundness of the certificate checker

For each kind there is a statement about posets, lattices, families or graphs, and a proof that an
accepted certificate implies it. The proofs use the general theorems of the other files.
-/

namespace OrderLatticeCombinatorics

theorem ensure_ok {b : Bool} {c : FaultCode} {k : CheckResult} :
    ensure b c k = .ok ↔ b = true ∧ k = .ok := by
  cases b <;> simp [ensure]

theorem allB_iff {n : Nat} {p : Nat → Bool} : allB n p = true ↔ ∀ i, i < n → p i = true := by
  simp [allB]

theorem imp_iff {a b : Bool} : imp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem rel_iff {w : Nat} {t : List Nat} {i j : Nat} : rel w t i j = true ↔ entry w t i j = 1 := by
  simp [rel]

theorem allLt_iff {b : Nat} {l : List Nat} : allLt b l = true ↔ ∀ x, x ∈ l → x < b := by
  simp [allLt]

theorem nodupB_iff {l : List Nat} : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons a l ih => simp [nodupB, ih]

theorem getD_lt {b : Nat} {l : List Nat} (h : allLt b l = true) {i : Nat} (hi : i < l.length) :
    l.getD i 0 < b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact allLt_iff.1 h _ (List.getElem_mem hi)

theorem entry_index {n w i j : Nat} (hi : i < n) (hj : j < w) : i * w + j < n * w := by
  have := Nat.mul_le_mul_right w (show i + 1 ≤ n from hi)
  rw [Nat.succ_mul] at this
  omega

theorem entry_lt {b n w : Nat} {t : List Nat} (h : allLt b t = true) (hl : t.length = n * w)
    {i j : Nat} (hi : i < n) (hj : j < w) : entry w t i j < b :=
  getD_lt h (hl ▸ entry_index hi hj)

/-! ## Reading lists as maps and tables as orders -/

/-- The table `t` lists the order of `P`. -/
def Realizes {n : Nat} (P : Poset (Fin n)) (t : List Nat) : Prop :=
  ∀ i j : Fin n, P.le i j ↔ entry n t i.1 j.1 = 1

/-- The list `l` lists the values of `F`. -/
def Lists {n m : Nat} (F : Fin n → Fin m) (l : List Nat) : Prop := ∀ i, (F i).1 = l.getD i.1 0

theorem exists_lists {n m : Nat} {l : List Nat} (hl : l.length = n) (h : allLt m l = true) :
    ∃ F : Fin n → Fin m, Lists F l :=
  ⟨fun i => ⟨l.getD i.1 0, getD_lt h (hl ▸ i.2)⟩, fun _ => rfl⟩

/-- The tests in `withPoset`. -/
structure PosetOk (n : Nat) (t : List Nat) : Prop where
  refl : ∀ i, i < n → entry n t i i = 1
  antisymm : ∀ i, i < n → ∀ j, j < n → entry n t i j = 1 → entry n t j i = 1 → i = j
  trans : ∀ i, i < n → ∀ j, j < n → entry n t i j = 1 → ∀ l, l < n → entry n t j l = 1 →
    entry n t i l = 1

theorem withPoset_ok {n : Nat} {t : List Nat} {k : CheckResult} :
    withPoset n t k = .ok ↔ PosetOk n t ∧ k = .ok := by
  simp only [withPoset, ensure_ok, allB_iff, imp_iff, rel_iff, Bool.and_eq_true, beq_iff_eq, and_imp]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The order given by a table that passed the tests. -/
@[instance_reducible] def tablePoset {n : Nat} {t : List Nat} (h : PosetOk n t) : Poset (Fin n) where
  le i j := entry n t i.1 j.1 = 1
  le_refl i := h.refl i.1 i.2
  le_antisymm {i j} h1 h2 := Fin.ext (h.antisymm i.1 i.2 j.1 j.2 h1 h2)
  le_trans {i j l} h1 h2 := h.trans i.1 i.2 j.1 j.2 h1 l.1 l.2 h2

/-- The members of a list of numbers below `n`, as elements of `Fin n`. -/
theorem exists_fins {n : Nat} {l : List Nat} (h : allLt n l = true) :
    ∃ m : List (Fin n), m.map Fin.val = l := by
  refine ⟨l.pmap Fin.mk (allLt_iff.1 h), ?_⟩
  rw [List.map_pmap]
  simp

theorem card_mem_le {n : Nat} {l : List Nat} (h : allLt n l = true) :
    card (fun i : Fin n => i.1 ∈ l) ≤ l.length := by
  obtain ⟨m, rfl⟩ := exists_fins h
  rw [List.length_map]
  refine card_le_length fun x hx => ?_
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
  exact Fin.ext e ▸ hy

theorem card_mem_eq {n : Nat} {l : List Nat} (h : allLt n l = true) (hn : l.Nodup) :
    card (fun i : Fin n => i.1 ∈ l) = l.length := by
  obtain ⟨m, rfl⟩ := exists_fins h
  rw [List.length_map]
  refine card_eq_length (nodup_of_map hn) fun x => ⟨List.mem_map_of_mem, fun hx => ?_⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
  exact Fin.ext e ▸ hy

/-! ## What an accepted certificate means -/

/-- Kind 1: `f` and `g` are adjoint, and `c = g ∘ f` is a closure operator. -/
def GaloisValid (n m : Nat) (p q f g c : List Nat) : Prop :=
  ∃ (P : Poset (Fin n)) (Q : Poset (Fin m)) (F : Fin n → Fin m) (G : Fin m → Fin n)
    (C : Fin n → Fin n), Realizes P p ∧ Realizes Q q ∧ Lists F f ∧ Lists G g ∧ Lists C c ∧
    GaloisConnection F G ∧ (∀ a, C a = G (F a)) ∧ IsClosure C

/-- Kind 2: `x` is the least fixed point of the monotone map `f`, reached from the least element in
exactly `k` steps, and `k ≤ n - 1`. -/
def KleeneValid (n bot k x : Nat) (p f : List Nat) : Prop :=
  ∃ (P : Poset (Fin n)) (F : Fin n → Fin n) (b y : Fin n), b.1 = bot ∧ y.1 = x ∧ Realizes P p ∧
    Lists F f ∧ Monotone F ∧ (∀ a, b ⊑ a) ∧ F y = y ∧ (∀ z, F z = z → y ⊑ z) ∧ iter F k b = y ∧
    (∀ j, j < k → iter F j b ≠ y) ∧ k ≤ n - 1

/-- Kind 3: `f` is not monotone and has no fixed point. -/
def NoFixedPointValid (n x y : Nat) (p f : List Nat) : Prop :=
  ∃ (P : Poset (Fin n)) (F : Fin n → Fin n) (a b : Fin n), a.1 = x ∧ b.1 = y ∧ Realizes P p ∧
    Lists F f ∧ a ⊑ b ∧ ¬ F a ⊑ F b ∧ ¬ Monotone F ∧ ∀ z, F z ≠ z

/-- The tables `s` and `m` list the join and the meet. -/
def LatticeTables {n : Nat} (L : Lattice (Fin n)) (p s m : List Nat) : Prop :=
  Realizes L.toPoset p ∧ (∀ a b : Fin n, (a ⊔ b).1 = entry n s a.1 b.1) ∧
    ∀ a b : Fin n, (a ⊓ b).1 = entry n m a.1 b.1

/-- Kind 4: the tables describe a bounded distributive lattice, `js` lists its join-irreducible
elements, and the lattice is isomorphic to the downsets of those elements. -/
def BirkhoffValid (n bot top : Nat) (p s m js : List Nat) : Prop :=
  ∃ L : BoundedLattice (Fin n), LatticeTables L.toLattice p s m ∧ L.bot.1 = bot ∧ L.top.1 = top ∧
    IsDistributive (Fin n) ∧ (∀ j : Fin n, IsJoinIrreducible j ↔ j.1 ∈ js) ∧
    Nonempty (LatticeIso (Fin n) (Downset (JoinIrr (Fin n))))

/-- Kind 5: the lattice contains a diamond and is not distributive, or contains a pentagon and is
not modular. -/
def ObstructionValid (n shape : Nat) (p s m : List Nat) : Prop :=
  ∃ L : Lattice (Fin n), LatticeTables L p s m ∧ ¬ IsDistributive (Fin n) ∧
    ((shape = 0 ∧ ∃ f : M3 → Fin n, IsEmbedding f) ∨
      (shape = 1 ∧ (∃ f : N5 → Fin n, IsEmbedding f) ∧ ¬ IsModular (Fin n)))

/-- Kind 6: the largest chain and the smallest antichain cover have size `k`. -/
def MirskyValid (n k : Nat) (p : List Nat) : Prop :=
  ∃ P : Poset (Fin n), Realizes P p ∧ height (Fin n) = k ∧ antichainCoverNumber (Fin n) = k

/-- Kind 7: the largest antichain and the smallest chain cover have size `k`. -/
def DilworthValid (n k : Nat) (p : List Nat) : Prop :=
  ∃ P : Poset (Fin n), Realizes P p ∧ width (Fin n) = k ∧ chainCoverNumber (Fin n) = k

/-- The subset of `Fin n` given by a bit mask. -/
def maskSet (n a : Nat) : Fin n → Prop := fun i => a.testBit i.1 = true

/-- Kind 8: the masks form an antichain with LYM sum `s`, and both bounds hold. -/
def SpernerValid (n s : Nat) (l : List Nat) : Prop :=
  IsAntichainFamily (l.map (maskSet n)) ∧
    ((l.map (maskSet n)).map fun A => factorial (card A) * factorial (n - card A)).sum = s ∧
    s ≤ factorial n ∧ l.length ≤ choose n (n / 2)

/-- The bipartite relation given by a table with rows of length `r`. -/
def tableRel (l r : Nat) (e : List Nat) : Fin l → Fin r → Prop := fun x y => entry r e x.1 y.1 = 1

/-- Kind 9: the largest matching and the smallest cover have size `k`. -/
def KonigValid (l r k : Nat) (e : List Nat) : Prop :=
  matchingNumber (bip (tableRel l r e)) = k ∧ coverNumber (bip (tableRel l r e)) = k

/-- Kind 10: no matching saturates the left side, and `ν + |S| ≤ l + |T|`. -/
def HallValid (l r : Nat) (e s t : List Nat) : Prop :=
  (¬ ∃ f : Fin l → Fin r, (∀ x, tableRel l r e x (f x)) ∧ ∀ x y, f x = f y → x = y) ∧
    matchingNumber (bip (tableRel l r e)) + s.length ≤ l + t.length

/-- Kind 11: the listed edges form a matching of the odd cycle with `k` edges, the listed cover has
exactly `k + 1` vertices, and the cycle has matching number `k`, cover number `k + 1`, and no
bipartition. -/
def OddCycleValid (n k : Nat) (xs ys c : List Nat) : Prop :=
  n = 2 * k + 1 ∧ 1 ≤ k ∧
    (∃ M, IsMatching (cycle n) M ∧ M.length = k ∧
      ∀ i, i < k → ∃ e, e ∈ M ∧ e.1.1 = xs.getD i 0 ∧ e.2.1 = ys.getD i 0) ∧
    IsCover (cycle n) (fun i => i.1 ∈ c) ∧
    card (fun i : Fin n => i.1 ∈ c) = k + 1 ∧ matchingNumber (cycle n) = k ∧
    coverNumber (cycle n) = k + 1 ∧ ¬ ∃ side, IsBipartition (cycle n) side

/-- Kind 12: the matrix is the sum of `k` permutation matrices, so its rows and columns sum
to `k`. -/
def FactorValid (n k : Nat) (a f : List Nat) : Prop :=
  ∃ F : Fin k → Fin n → Fin n, (∀ i x, (F i x).1 = entry n f i.1 x.1) ∧ (∀ i, IsBijective (F i)) ∧
    (∀ x y : Fin n, entry n a x.1 y.1 = card fun i => F i x = y) ∧
    (∀ x : Fin n, sum (fun y : Fin n => entry n a x.1 y.1) = k) ∧
    ∀ y : Fin n, sum (fun x : Fin n => entry n a x.1 y.1) = k

/-! ## Soundness of each kind -/

theorem checkGalois_sound {n m : Nat} {p q f g c : List Nat}
    (h : checkGalois n m p q f g c = .ok) : GaloisValid n m p q f g c := by
  simp only [checkGalois, ensure_ok, withPoset_ok, Bool.and_eq_true, beq_iff_eq, allB_iff] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, lf⟩, lg⟩, lc⟩, ⟨⟨⟨⟨-, -⟩, rf⟩, rg⟩, rc⟩, hP, hQ, hadj, hcl, -⟩ := h
  obtain ⟨F, hF⟩ := exists_lists lf rf
  obtain ⟨G, hG⟩ := exists_lists lg rg
  obtain ⟨C, hC⟩ := exists_lists lc rc
  letI := tablePoset hP
  letI := tablePoset hQ
  have gc : GaloisConnection F G := by
    intro a b
    show entry m q (F a).1 b.1 = 1 ↔ entry n p a.1 (G b).1 = 1
    rw [hF, hG, ← rel_iff, ← rel_iff, hadj a.1 a.2 b.1 b.2]
  have e : C = fun a => G (F a) := by
    funext a
    apply Fin.ext
    rw [hC, hG, hF, hcl a.1 a.2]
  exact ⟨tablePoset hP, tablePoset hQ, F, G, C, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, hF, hG, hC,
    gc, fun a => congrFun e a, e ▸ gc.closure⟩

theorem iter_lists {n : Nat} {F : Fin n → Fin n} {f : List Nat} (hF : Lists F f) (b : Fin n) :
    ∀ k, (iter F k b).1 = iterL f k b.1
  | 0 => rfl
  | k + 1 => by rw [iter, iterL, hF, iter_lists hF b k]

theorem checkKleene_sound {n bot k x : Nat} {p f : List Nat}
    (h : checkKleene n bot k x p f = .ok) : KleeneValid n bot k x p f := by
  simp only [checkKleene, ensure_ok, withPoset_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, monotoneB,
    imp_iff, bne_iff_ne] at h
  obtain ⟨⟨-, lf⟩, ⟨⟨hb, -⟩, rf⟩, hP, hbot, hmono, hiter, hfix, hleast, -⟩ := h
  obtain ⟨F, hF⟩ := exists_lists lf rf
  have hb1 : bot < n := allLt_iff.1 hb bot (.head _)
  have hx1 : x < n := allLt_iff.1 hb x (.tail _ (.head _))
  letI := tablePoset hP
  have hm : Monotone F := by
    intro a b hab
    show entry n p (F a).1 (F b).1 = 1
    rw [hF, hF]
    exact rel_iff.1 (hmono a.1 a.2 b.1 b.2 (rel_iff.2 hab))
  have hbl : ∀ a : Fin n, (⟨bot, hb1⟩ : Fin n) ⊑ a := fun a => rel_iff.1 (hbot a.1 a.2)
  have hit : iter F k ⟨bot, hb1⟩ = ⟨x, hx1⟩ := Fin.ext ((iter_lists hF _ k).trans hiter)
  have hne : ∀ j, j < k → iter F j ⟨bot, hb1⟩ ≠ (⟨x, hx1⟩ : Fin n) := fun j hj e =>
    hleast j hj ((iter_lists hF _ j).symm.trans (congrArg Fin.val e))
  have hfx : F ⟨x, hx1⟩ = ⟨x, hx1⟩ := Fin.ext ((hF _).trans hfix)
  have kl := kleene_finite hm hbl
  have hlow : ∀ z, F z ⊑ z → (⟨x, hx1⟩ : Fin n) ⊑ z := by
    intro z hz
    rw [← hit]
    clear hit hne hiter hleast
    induction k with
    | zero => exact hbl z
    | succ k ih => exact le_trans (hm _ _ ih) hz
  have hk : k ≤ n - 1 := by
    apply Classical.byContradiction
    intro hk
    have h1 := kl (n - 1) (by rw [size_fin]; exact Nat.le_refl _)
    exact hne (n - 1) (by omega) (le_antisymm (h1.2 _ (le_of_eq hfx)) (hlow _ (le_of_eq h1.1)))
  exact ⟨tablePoset hP, F, ⟨bot, hb1⟩, ⟨x, hx1⟩, rfl, rfl, fun _ _ => Iff.rfl, hF, hm, hbl, hfx,
    fun z hz => hlow z (le_of_eq hz), hit, hne, hk⟩

theorem checkNoFixedPoint_sound {n x y : Nat} {p f : List Nat}
    (h : checkNoFixedPoint n x y p f = .ok) : NoFixedPointValid n x y p f := by
  simp only [checkNoFixedPoint, ensure_ok, withPoset_ok, Bool.and_eq_true, beq_iff_eq, allB_iff,
    bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨-, lf⟩, ⟨⟨hxy, -⟩, rf⟩, hP, hle, hnle, hfix, -⟩ := h
  obtain ⟨F, hF⟩ := exists_lists lf rf
  have hx : x < n := allLt_iff.1 hxy x (.head _)
  have hy : y < n := allLt_iff.1 hxy y (.tail _ (.head _))
  letI := tablePoset hP
  have h1 : (⟨x, hx⟩ : Fin n) ⊑ ⟨y, hy⟩ := rel_iff.1 hle
  have h2 : ¬ F ⟨x, hx⟩ ⊑ F ⟨y, hy⟩ := by
    intro h2
    replace h2 : entry n p (F ⟨x, hx⟩).1 (F ⟨y, hy⟩).1 = 1 := h2
    rw [hF, hF] at h2
    rw [rel_iff.2 h2] at hnle
    cases hnle
  exact ⟨tablePoset hP, F, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, fun _ _ => Iff.rfl, hF, h1, h2,
    fun hm => h2 (hm _ _ h1), fun z hz => hfix z.1 z.2 ((hF z).symm.trans (congrArg Fin.val hz))⟩

/-- The tests in `withLattice` after `withPoset`. -/
structure LatticeOk (n : Nat) (p s m : List Nat) : Prop extends PosetOk n p where
  join : ∀ a, a < n → ∀ b, b < n → (entry n p a (entry n s a b) = 1 ∧ entry n p b (entry n s a b) = 1) ∧
    ∀ c, c < n → entry n p a c = 1 → entry n p b c = 1 → entry n p (entry n s a b) c = 1
  meet : ∀ a, a < n → ∀ b, b < n → (entry n p (entry n m a b) a = 1 ∧ entry n p (entry n m a b) b = 1) ∧
    ∀ c, c < n → entry n p c a = 1 → entry n p c b = 1 → entry n p c (entry n m a b) = 1

theorem withLattice_ok {n : Nat} {p s m : List Nat} {k : CheckResult} :
    withLattice n p s m k = .ok ↔ LatticeOk n p s m ∧ k = .ok := by
  simp only [withLattice, withPoset_ok, ensure_ok, allB_iff, imp_iff, rel_iff, Bool.and_eq_true,
    and_imp]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The lattice given by three tables that passed the tests. -/
@[instance_reducible] def tableLattice {n : Nat} {p s m : List Nat} (h : LatticeOk n p s m)
    (hs : ∀ a b : Fin n, entry n s a.1 b.1 < n) (hm : ∀ a b : Fin n, entry n m a.1 b.1 < n) :
    Lattice (Fin n) where
  toPoset := tablePoset h.toPosetOk
  sup a b := ⟨entry n s a.1 b.1, hs a b⟩
  inf a b := ⟨entry n m a.1 b.1, hm a b⟩
  le_sup_left a b := (h.join a.1 a.2 b.1 b.2).1.1
  le_sup_right a b := (h.join a.1 a.2 b.1 b.2).1.2
  sup_le {a b c} := (h.join a.1 a.2 b.1 b.2).2 c.1 c.2
  inf_le_left a b := (h.meet a.1 a.2 b.1 b.2).1.1
  inf_le_right a b := (h.meet a.1 a.2 b.1 b.2).1.2
  le_inf {a b c} := (h.meet a.1 a.2 b.1 b.2).2 c.1 c.2

theorem checkBirkhoff_sound {n bot top : Nat} {p s m js : List Nat}
    (h : checkBirkhoff n bot top p s m js = .ok) : BirkhoffValid n bot top p s m js := by
  simp only [checkBirkhoff, ensure_ok, withLattice_ok, Bool.and_eq_true, beq_iff_eq, allB_iff] at h
  obtain ⟨⟨⟨-, ls⟩, lm⟩, ⟨⟨⟨⟨hbt, -⟩, rs⟩, rm⟩, -⟩, hL, hbot, htop, hdist, hirr, -⟩ := h
  have hb : bot < n := allLt_iff.1 hbt bot (.head _)
  have ht : top < n := allLt_iff.1 hbt top (.tail _ (.head _))
  letI L : BoundedLattice (Fin n) :=
    { tableLattice hL (fun a b => entry_lt rs ls a.2 b.2) (fun a b => entry_lt rm lm a.2 b.2) with
      bot := ⟨bot, hb⟩
      top := ⟨top, ht⟩
      bot_le := fun a => rel_iff.1 (hbot a.1 a.2)
      le_top := fun a => rel_iff.1 (htop a.1 a.2) }
  have hd : IsDistributive (Fin n) := fun a b c => Fin.ext (hdist a.1 a.2 b.1 b.2 c.1 c.2)
  refine ⟨L, ⟨fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl, rfl, hd, fun j => ?_,
    ⟨birkhoffIso hd⟩⟩
  have h1 : IsJoinIrreducible j ↔ irreducibleB n bot s j.1 = true := by
    simp only [irreducibleB, Bool.and_eq_true, bne_iff_ne, allB_iff, imp_iff, beq_iff_eq,
      Bool.or_eq_true]
    refine and_congr ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩ ?_
    constructor
    · intro h a ha b hb e
      exact (h ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext e.symm)).imp (fun e => (congrArg Fin.val e).symm)
        fun e => (congrArg Fin.val e).symm
    · intro h a b e
      exact (h a.1 a.2 b.1 b.2 (congrArg Fin.val e).symm).imp (fun e => Fin.ext e.symm)
        fun e => Fin.ext e.symm
  rw [h1, hirr j.1 j.2, List.contains_iff_mem]

theorem checkObstruction_sound {n shape o a b c i : Nat} {p s m : List Nat}
    (h : checkObstruction n shape p s m o a b c i = .ok) : ObstructionValid n shape p s m := by
  simp only [checkObstruction, ensure_ok, withLattice_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, ls⟩, lm⟩, ⟨⟨⟨⟨hsh, hw⟩, -⟩, rs⟩, rm⟩, hL, h⟩ := h
  have ho : o < n := allLt_iff.1 hw o (by simp)
  have ha : a < n := allLt_iff.1 hw a (by simp)
  have hb : b < n := allLt_iff.1 hw b (by simp)
  have hc : c < n := allLt_iff.1 hw c (by simp)
  have hi : i < n := allLt_iff.1 hw i (by simp)
  have hsh : shape < 2 := allLt_iff.1 hsh shape (.head _)
  letI L := tableLattice hL (fun a b => entry_lt rs ls a.2 b.2) (fun a b => entry_lt rm lm a.2 b.2)
  have hT : LatticeTables L p s m := ⟨fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases h0 : shape = 0
  · simp only [h0, ↓reduceIte, ensure_ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hoi, ab⟩, bc⟩, ac⟩, ab'⟩, bc'⟩, ac'⟩, -⟩ := h
    have hf : ∃ f : M3 → Fin n, IsEmbedding f :=
      diamond_embedding (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (o := ⟨o, ho⟩) (i := ⟨i, hi⟩)
        (fun e => hoi (congrArg Fin.val e)) (Fin.ext ab) (Fin.ext bc) (Fin.ext ac) (Fin.ext ab')
        (Fin.ext bc') (Fin.ext ac')
    exact ⟨L, hT, fun hd => (distributive_iff_no_n5_m3.1 hd).2 hf, .inl ⟨h0, hf⟩⟩
  · simp only [h0, ↓reduceIte, ensure_ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨hab, hle⟩, ac⟩, bc⟩, ac'⟩, bc'⟩, -⟩ := h
    have hf : ∃ f : N5 → Fin n, IsEmbedding f :=
      pentagon_embedding (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩)
        ⟨rel_iff.1 hle, fun e => hab (congrArg Fin.val e)⟩ (Fin.ext (ac.trans bc.symm))
        (Fin.ext (ac'.trans bc'.symm))
    have hm : ¬ IsModular (Fin n) := fun hm => modular_iff_no_n5.1 hm hf
    exact ⟨L, hT, fun hd => hm hd.modular, .inr ⟨by omega, hf, hm⟩⟩

theorem checkMirsky_sound {n k : Nat} {p c f : List Nat} (h : checkMirsky n k p c f = .ok) :
    MirskyValid n k p := by
  simp only [checkMirsky, ensure_ok, withPoset_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, imp_iff,
    nodupB_iff, List.all_eq_true, Bool.or_eq_true, rel_iff, and_imp] at h
  obtain ⟨⟨-, lf⟩, ⟨⟨-, rc⟩, rf⟩, hP, hnd, hch, hk, hcl, -⟩ := h
  letI := tablePoset hP
  exact ⟨tablePoset hP, fun _ _ => Iff.rfl, height_certificate (c := fun i => i.1 ∈ c)
    (fun x y hx hy => hch x.1 hx y.1 hy) ((card_mem_eq rc hnd).trans hk)
    ⟨fun i x => f.getD x.1 0 = i, fun i _ x y hx hy hxy =>
      Fin.ext (hcl x.1 x.2 y.1 y.2 (hx.trans hy.symm) hxy),
      fun x => ⟨_, getD_lt rf (lf ▸ x.2), rfl⟩⟩⟩

theorem checkDilworth_sound {n k : Nat} {p c f : List Nat} (h : checkDilworth n k p c f = .ok) :
    DilworthValid n k p := by
  simp only [checkDilworth, ensure_ok, withPoset_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, imp_iff,
    nodupB_iff, List.all_eq_true, Bool.or_eq_true, rel_iff] at h
  obtain ⟨⟨-, lf⟩, ⟨⟨-, rc⟩, rf⟩, hP, hnd, hch, hk, hcl, -⟩ := h
  letI := tablePoset hP
  exact ⟨tablePoset hP, fun _ _ => Iff.rfl, width_certificate (a := fun i => i.1 ∈ c)
    (fun x y hx hy hxy => Fin.ext (hch x.1 hx y.1 hy hxy)) ((card_mem_eq rc hnd).trans hk)
    ⟨fun i x => f.getD x.1 0 = i, fun i _ x y hx hy =>
      hcl x.1 x.2 y.1 y.2 (hx.trans hy.symm), fun x => ⟨_, getD_lt rf (lf ▸ x.2), rfl⟩⟩⟩

theorem card_maskSet (n a : Nat) : card (maskSet n a) = countB n a.testBit := by
  unfold countB
  have h : allLt n ((List.range n).filter a.testBit) = true := by
    rw [allLt_iff]; intro x hx; exact List.mem_range.1 (List.mem_filter.1 hx).1
  rw [← card_mem_eq h (List.nodup_range.filter _)]
  exact card_congr fun i => by simp [maskSet, List.mem_filter]

theorem checkSperner_sound {n s : Nat} {l : List Nat} (h : checkSperner n s l = .ok) :
    SpernerValid n s l := by
  simp only [checkSperner, ensure_ok, beq_iff_eq, allB_iff, imp_iff, nodupB_iff, List.all_eq_true,
    subsetB] at h
  obtain ⟨-, hnd, hanti, hsum, -⟩ := h
  have hF : IsAntichainFamily (l.map (maskSet n)) := by
    constructor
    · exact nodup_map_of_inj hnd fun a b ha hb e => hanti a ha b hb fun i hi =>
        (congrFun e ⟨i, hi⟩).mp
    · intro A B hA hB hAB
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hA
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
      rw [hanti a ha b hb fun i hi => hAB ⟨i, hi⟩]
  have hs : ((l.map (maskSet n)).map fun A => factorial (card A) * factorial (n - card A)).sum = s := by
    rw [List.map_map, ← hsum]
    exact list_sum_congr fun a _ => by simp only [Function.comp, card_maskSet, weight]
  have h1 := lym (Fin n) _ hF
  have h2 := sperner _ hF
  simp only [size_fin] at h1 h2
  rw [List.length_map] at h2
  exact ⟨hF, hs, hs ▸ h1, h2⟩

theorem getD_inj {zs : List Nat} (hz : zs.Nodup) {i j : Nat} (hi : i < zs.length)
    (hj : j < zs.length) (e : zs.getD i 0 = zs.getD j 0) : i = j := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] at e
  have hp := List.pairwise_iff_getElem.1 hz
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp i j hi hj h e
  · exact hp j i hj hi h e.symm

theorem getD_mem {zs : List Nat} {i : Nat} (hi : i < zs.length) : zs.getD i 0 ∈ zs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- Two lists of equal length without repetition, read as pairs. -/
theorem exists_pairing {l r : Nat} {xs ys : List Nat} (hlen : xs.length = ys.length)
    (hx : allLt l xs = true) (hy : allLt r ys = true) (nx : xs.Nodup) (ny : ys.Nodup)
    {E : Fin l → Fin r → Prop} (hE : ∀ i, i < xs.length → ∀ x y, x.1 = xs.getD i 0 →
      y.1 = ys.getD i 0 → E x y) : ∃ Q, IsPairing E Q ∧ Q.length = xs.length := by
  let q : Fin xs.length → Fin l × Fin r := fun i =>
    (⟨xs.getD i.1 0, getD_lt hx i.2⟩, ⟨ys.getD i.1 0, getD_lt hy (hlen ▸ i.2)⟩)
  refine ⟨(List.finRange xs.length).map q, ⟨fun e he => ?_, ?_, ?_⟩, by simp⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    exact hE i.1 i.2 _ _ rfl rfl
  · rw [List.map_map]
    exact nodup_map_of_inj (List.nodup_finRange _) fun i j _ _ e =>
      Fin.ext (getD_inj nx i.2 j.2 (congrArg Fin.val e))
  · rw [List.map_map]
    exact nodup_map_of_inj (List.nodup_finRange _) fun i j _ _ e =>
      Fin.ext (getD_inj ny (hlen ▸ i.2) (hlen ▸ j.2) (congrArg Fin.val e))

theorem checkKonig_sound {l r k : Nat} {e xs ys cl cr : List Nat}
    (h : checkKonig l r k e xs ys cl cr = .ok) : KonigValid l r k e := by
  simp only [checkKonig, ensure_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, imp_iff, rel_iff,
    nodupB_iff, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨-, hlen⟩, ⟨⟨⟨⟨-, rx⟩, ry⟩, rl⟩, rr⟩, hedge, ⟨nx, ny⟩, hk, hcov, hck, -⟩ := h
  obtain ⟨Q, hQ, hQl⟩ := exists_pairing (E := tableRel l r e) hlen rx ry nx ny
    fun i hi x y hx hy => by
      show entry r e x.1 y.1 = 1
      rw [hx, hy]; exact hedge i hi
  obtain ⟨M, hM, hMl⟩ := (matching_iff_pairing _ _).2 ⟨Q, hQ, hQl.trans hk⟩
  let C : Fin l ⊕ Fin r → Prop := fun | .inl x => x.1 ∈ cl | .inr y => y.1 ∈ cr
  have hC : IsCover (bip (tableRel l r e)) C := by
    intro u v h
    cases u with
    | inl x => cases v with
      | inl y => exact h.elim
      | inr y => exact hcov x.1 x.2 y.1 y.2 h
    | inr y => cases v with
      | inl x => exact (hcov x.1 x.2 y.1 y.2 h).symm
      | inr z => exact h.elim
  have h1 : card C ≤ k := by
    rw [card_sum, ← hck]
    exact Nat.add_le_add (card_mem_le rl) (card_mem_le rr)
  have h2 := matching_le_cover hM hC
  exact matching_certificate hM hC hMl (by omega)

theorem checkHall_sound {l r : Nat} {e s t : List Nat} (h : checkHall l r e s t = .ok) :
    HallValid l r e s t := by
  simp only [checkHall, ensure_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, imp_iff, rel_iff,
    nodupB_iff, List.all_eq_true, List.contains_iff_mem, decide_eq_true_iff] at h
  obtain ⟨-, ⟨⟨-, rs⟩, rt⟩, ns, hN, hlt, -⟩ := h
  have h1 : card (nbhd (tableRel l r e) fun x => x.1 ∈ s) ≤ t.length :=
    Nat.le_trans (card_mono fun y ⟨x, hx, hxy⟩ => hN x.1 hx y.1 y.2 hxy) (card_mem_le rt)
  have h2 := card_mem_eq rs ns
  refine ⟨hall_violator _ (fun x => x.1 ∈ s) (by omega), ?_⟩
  have := matching_add_card_le (tableRel l r e) fun x => x.1 ∈ s
  rw [size_fin] at this
  omega

theorem checkOddCycle_sound {n k : Nat} {xs ys c : List Nat} (h : checkOddCycle n k xs ys c = .ok) :
    OddCycleValid n k xs ys c := by
  simp only [checkOddCycle, ensure_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, bne_iff_ne,
    Bool.or_eq_true, List.contains_iff_mem, nodupB_iff] at h
  obtain ⟨hlen, ⟨⟨rx, ry⟩, rc⟩, ⟨hk, rfl⟩, hedge, hnd, hxk, hcov, hcl, -⟩ := h
  obtain ⟨nx, ny, hdisj⟩ := List.nodup_append.1 hnd
  let q : Fin xs.length → Fin (2 * k + 1) × Fin (2 * k + 1) := fun i =>
    (⟨xs.getD i.1 0, getD_lt rx i.2⟩, ⟨ys.getD i.1 0, getD_lt ry (hlen ▸ i.2)⟩)
  have hd : ∀ i j : Fin xs.length, xs.getD i.1 0 ≠ ys.getD j.1 0 := fun i j =>
    hdisj _ (getD_mem i.2) _ (getD_mem (hlen ▸ j.2))
  have hM : ∃ M, IsMatching (cycle (2 * k + 1)) M ∧ M.length = k ∧
      ∀ i, i < k → ∃ e, e ∈ M ∧ e.1.1 = xs.getD i 0 ∧ e.2.1 = ys.getD i 0 := by
    refine ⟨(List.finRange xs.length).map q, ⟨fun e he => ?_, ?_⟩, by simp [hxk], fun i hi =>
      ⟨q ⟨i, hxk ▸ hi⟩, List.mem_map_of_mem (List.mem_finRange _), rfl, rfl⟩⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
      exact ⟨fun e => hd i i (congrArg Fin.val e), (hedge i.1 i.2).imp Fin.ext Fin.ext⟩
    · refine List.pairwise_flatMap.2 ⟨fun e he => ?_, List.pairwise_map.2 ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
        exact List.nodup_cons.2 ⟨fun h => hd i i (congrArg Fin.val (List.mem_singleton.1 h)),
          List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩⟩
      · refine (List.nodup_finRange xs.length).imp fun {i j} hij x hx y hy e => ?_
        subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with e | e
        · exact hij (Fin.ext (getD_inj nx i.2 j.2 (congrArg Fin.val e)))
        · exact hd i j (congrArg Fin.val e)
        · exact hd j i (congrArg Fin.val e).symm
        · exact hij (Fin.ext (getD_inj ny (hlen ▸ i.2) (hlen ▸ j.2) (congrArg Fin.val e)))
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk
  have hC : IsCover (cycle (2 * k + 1)) fun i => i.1 ∈ c := by
    rintro i j ⟨_, rfl | rfl⟩
    · exact hcov i.1 i.2
    · exact (hcov j.1 j.2).symm
  have h1 := odd_cycle k hk
  have h2 := (coverNumber_spec (G := cycle (2 * k + 1))).2 _ ⟨_, hC, rfl⟩
  have h3 := card_mem_le rc
  exact ⟨rfl, hk, hM, hC, by omega, h1.1, h1.2, (odd_cycle_obstruction k hk).2⟩

theorem card_fin_eq_countB (k : Nat) (p : Nat → Bool) :
    card (fun i : Fin k => p i.1 = true) = countB k p := by
  have h : allLt k ((List.range k).filter p) = true := by
    rw [allLt_iff]; intro x hx; exact List.mem_range.1 (List.mem_filter.1 hx).1
  unfold countB
  rw [← card_mem_eq h (List.nodup_range.filter _)]
  exact card_congr fun i => by simp [List.mem_filter]

theorem checkFactor_sound {n k : Nat} {a f : List Nat} (h : checkFactor n k a f = .ok) :
    FactorValid n k a f := by
  simp only [checkFactor, ensure_ok, Bool.and_eq_true, beq_iff_eq, allB_iff, imp_iff] at h
  obtain ⟨⟨-, lf⟩, rf, hperm, hsum, -⟩ := h
  let F : Fin k → Fin n → Fin n := fun i x => ⟨entry n f i.1 x.1, entry_lt rf lf i.2 x.2⟩
  have hinj : ∀ i x y, F i x = F i y → x = y := fun i x y e =>
    Fin.ext (hperm i.1 i.2 x.1 x.2 y.1 y.2 (congrArg Fin.val e))
  have hbij : ∀ i, IsBijective (F i) := fun i => bijective_of_size (hinj i) rfl
  have hA : ∀ x y : Fin n, entry n a x.1 y.1 = card fun i => F i x = y := by
    intro x y
    rw [hsum x.1 x.2 y.1 y.2, ← card_fin_eq_countB]
    exact card_congr fun i => by simp [F, Fin.ext_iff]
  refine ⟨F, fun _ _ => rfl, hbij, hA, fun x => ?_, fun y => ?_⟩
  · rw [sum_congr (hA x), double_count fun (y : Fin n) (i : Fin k) => F i x = y,
      sum_congr (g := fun _ => 1) fun i => ?_, sum_const, size_fin, Nat.mul_one]
    rw [card_congr (t := fun y => y = F i x) fun y => eq_comm, card_eq_one]
  · rw [sum_congr fun x => hA x y, double_count fun (x : Fin n) (i : Fin k) => F i x = y,
      sum_congr (g := fun _ => 1) fun i => ?_, sum_const, size_fin, Nat.mul_one]
    obtain ⟨x₀, hx₀⟩ := (hbij i).2 y
    rw [card_congr (t := fun x => x = x₀) fun x => ⟨fun h => hinj i x x₀ (h.trans hx₀.symm),
      fun h => h ▸ hx₀⟩, card_eq_one]

/-! ## The checker as a whole -/

/-- What an accepted certificate states. A certificate without a meaning states `False`. -/
def Valid (pkg : CertPkg) : Prop :=
  match pkg.kind with
  | 1 => match pkg.fields with
    | [[n, m], p, q, f, g, c] => GaloisValid n m p q f g c
    | _ => False
  | 2 => match pkg.fields with
    | [[n, bot, k, x], p, f] => KleeneValid n bot k x p f
    | _ => False
  | 3 => match pkg.fields with
    | [[n, x, y], p, f] => NoFixedPointValid n x y p f
    | _ => False
  | 4 => match pkg.fields with
    | [[n, bot, top], p, s, m, js] => BirkhoffValid n bot top p s m js
    | _ => False
  | 5 => match pkg.fields with
    | [[n, shape], p, s, m, _] => ObstructionValid n shape p s m
    | _ => False
  | 6 => match pkg.fields with
    | [[n, k], p, _, _] => MirskyValid n k p
    | _ => False
  | 7 => match pkg.fields with
    | [[n, k], p, _, _] => DilworthValid n k p
    | _ => False
  | 8 => match pkg.fields with
    | [[n, s], l] => SpernerValid n s l
    | _ => False
  | 9 => match pkg.fields with
    | [[l, r, k], e, _, _, _, _] => KonigValid l r k e
    | _ => False
  | 10 => match pkg.fields with
    | [[l, r], e, s, t] => HallValid l r e s t
    | _ => False
  | 11 => match pkg.fields with
    | [[n, k], xs, ys, c] => OddCycleValid n k xs ys c
    | _ => False
  | 12 => match pkg.fields with
    | [[n, k], a, f] => FactorValid n k a f
    | _ => False
  | _ => False

theorem sizes_ok {l : List Nat} {k : CheckResult} : sizes l k = .ok → k = .ok :=
  fun h => (ensure_ok.1 h).2

/-- **Soundness.** Every accepted certificate states a true theorem. -/
theorem check_sound (pkg : CertPkg) (h : check pkg = .ok) : Valid pkg := by
  obtain ⟨kind, fields⟩ := pkg
  unfold check at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · exact checkGalois_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkKleene_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkNoFixedPoint_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkBirkhoff_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkObstruction_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkMirsky_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkDilworth_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkSperner_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkKonig_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkHall_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkOddCycle_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkFactor_sound (sizes_ok h)
      · cases h
    · cases h
  · cases h

/-- The checker gives the recorded code. A row is a kind, the fields, and a code. -/
def rowOk (r : Nat × List (List Nat) × Nat) : Bool := (check ⟨r.1, r.2.1⟩).code == r.2.2

/-- The numeric verdict is zero exactly for accepted certificates. -/
theorem code_eq_zero {r : CheckResult} : r.code = 0 ↔ r = .ok := by
  cases r with
  | ok => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fault c => exact ⟨fun h => (by cases c <;> cases h), fun h => (by cases h)⟩

/-- Different faults have different codes. -/
theorem code_injective (a b : FaultCode) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end OrderLatticeCombinatorics
