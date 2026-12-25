import Conjectures.MonophonicPrismLift

/-! The exact independent monophonic chromatic number of every subdivided
expanded prism, and hence the whole counterexample family. -/

namespace MonophonicProduct

variable {s : ℕ}

theorem family_no_three {n : ℕ} {p : Fin n → PrismVertex s} (hp : InducedPath (subdivision s) p)
    {q : Port s} {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : (subdivision s).Adj (.inl q) (p i)) (sj : (subdivision s).Adj (.inl q) (p j))
    (sk : (subdivision s).Adj (.inl q) (p k)) : False := by
  have dij : i.val ≠ j.val := fun e => ij (Fin.ext e)
  have dik : i.val ≠ k.val := fun e => ik (Fin.ext e)
  have djk : j.val ≠ k.val := fun e => jk (Fin.ext e)
  have center : ∀ i : Fin n, (subdivision s).Adj (.inl q) (p i) → 0 < i.val → i.val + 1 < n →
      ∃ a : Fin n, p a = .inl q := by
    intro i si left right
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, right⟩
    have ha : (subdivision s).Adj (p i) (p a) := (hp.2 i a).2 (Or.inr (by dsimp [a]; omega))
    have hb : (subdivision s).Adj (p i) (p b) := (hp.2 i b).2 (Or.inl rfl)
    have ne : p a ≠ p b := by
      intro eq
      have bad := congrArg Fin.val (hp.1 a b eq)
      dsimp [a, b] at bad
      omega
    obtain ⟨e, he⟩ : ∃ e, p i = .inr e := by
      rcases h : p i with x | e
      · rw [h] at si
        exact False.elim si
      · exact ⟨e, rfl⟩
    rw [he] at si ha hb
    have port : ∀ x, (subdivision s).Adj (.inr e) x → ∃ t, x = .inl t ∧ incident s t e := by
      intro x h
      rcases x with t | e'
      · exact ⟨t, rfl, h⟩
      · exact False.elim h
    obtain ⟨t, et, it⟩ := port _ ha
    obtain ⟨u, eu, iu⟩ := port _ hb
    have tu : t ≠ u := fun h => ne (by rw [et, eu, h])
    have iq : incident s q e := si
    have : t = q ∨ u = q := by
      unfold incident at it iu iq
      rcases it with h1 | h1 <;> rcases iu with h2 | h2 <;> rcases iq with h3 | h3
      all_goals first
        | exact Or.inl (h1.trans h3.symm)
        | exact Or.inr (h2.trans h3.symm)
        | exact absurd (h1.trans h2.symm) tu
    rcases this with h | h
    · exact ⟨a, by rw [et, h]⟩
    · exact ⟨b, by rw [eu, h]⟩
  have interior : (0 < i.val ∧ i.val + 1 < n) ∨ (0 < j.val ∧ j.val + 1 < n) ∨
      (0 < k.val ∧ k.val + 1 < n) := by omega
  have existsCenter : ∃ a : Fin n, p a = .inl q := by
    rcases interior with h | h | h
    · exact center i si h.1 h.2
    · exact center j sj h.1 h.2
    · exact center k sk h.1 h.2
  obtain ⟨a, ha⟩ := existsCenter
  have near (b : Fin n) (hb : (subdivision s).Adj (.inl q) (p b)) : consecutive a b := by
    apply (hp.2 a b).1
    rw [ha]
    exact hb
  have x := near i si
  have y := near j sj
  have z := near k sk
  unfold consecutive at x y z
  omega

abbrev FamilyColor (s : ℕ) := Station s ⊕ (Fin (3 * s) ⊕ Fin ((3 * s + 1) / 2))

def portNumber (p : Port s) : Fin (2 * s * 3) := finProdFinEquiv (finProdFinEquiv p.1, p.2)

def portPair (p : Port s) : Fin (3 * s) :=
  ⟨(portNumber p).val / 2, by have := (portNumber p).isLt; omega⟩

def restPair (m : ℕ) (h : m < 3 * s) : Fin ((3 * s + 1) / 2) := ⟨m / 2, by omega⟩

def familyLabel : PrismVertex s → FamilyColor s
  | .inl p => .inr (.inl (portPair p))
  | .inr (.inl (u, j)) =>
    if j = 1 then .inr (.inr (restPair (finProdFinEquiv u).val (by
      have := (finProdFinEquiv u).isLt; omega))) else .inl u
  | .inr (.inr (.inl u)) => .inl u
  | .inr (.inr (.inr i)) => .inr (.inr (restPair (2 * s + i.val) (by have := i.isLt; omega)))

def restNumber : PrismEdge s → ℕ
  | .inl (u, _) => (finProdFinEquiv u).val
  | .inr (.inl u) => (finProdFinEquiv u).val
  | .inr (.inr i) => 2 * s + i.val

theorem family_label_star (u : Station s) (x : PrismVertex s) (h : familyLabel x = .inl u) :
    (subdivision s).Adj (.inl (u, 0)) x := by
  rcases x with p | ⟨v, j⟩ | v | i
  · simp [familyLabel] at h
  · simp only [familyLabel] at h
    split at h
    · simp at h
    · rename_i j1
      cases Sum.inl.inj h
      change incident s (u, 0) (.inl (u, j))
      have : ∀ j : Fin 3, j ≠ 1 → (0 : Fin 3) = j ∨ (0 : Fin 3) = finRotate 3 j := by decide
      rcases this j j1 with c | c
      · exact Or.inl (by simp [prismEnds, ← c])
      · exact Or.inr (by simp [prismEnds, ← c])
  · cases Sum.inl.inj h
    exact Or.inl rfl
  · simp [familyLabel] at h

theorem family_label_pairs (a b c : PrismVertex s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : familyLabel a = familyLabel b) (hc : familyLabel a = familyLabel c) :
    ∃ u : Station s, familyLabel a = .inl u := by
  rcases h : familyLabel a with u | w
  · exact ⟨u, rfl⟩
  exfalso
  rw [h] at hb hc
  have portCase : ∀ (x : PrismVertex s) (n : Fin (3 * s)), familyLabel x = .inr (.inl n) →
      ∃ p, x = .inl p ∧ (portNumber p).val / 2 = n.val := by
    intro x n e
    rcases x with p | ⟨v, j⟩ | v | i
    · exact ⟨p, rfl, congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))⟩
    · simp only [familyLabel] at e
      split at e <;> simp at e
    · simp [familyLabel] at e
    · simp [familyLabel] at e
  have restCase : ∀ (x : PrismVertex s) (n : Fin ((3 * s + 1) / 2)),
      familyLabel x = .inr (.inr n) → ∃ e, x = .inr e ∧ restNumber e / 2 = n.val ∧
        ((∃ u, e = .inl (u, 1)) ∨ ∃ i, e = .inr (.inr i)) := by
    intro x n e
    rcases x with p | ⟨v, j⟩ | v | i
    · simp [familyLabel] at e
    · simp only [familyLabel] at e
      split at e
      · rename_i j1
        subst j1
        exact ⟨_, rfl, congrArg Fin.val (Sum.inr.inj (Sum.inr.inj e)), Or.inl ⟨v, rfl⟩⟩
      · simp at e
    · simp [familyLabel] at e
    · exact ⟨_, rfl, congrArg Fin.val (Sum.inr.inj (Sum.inr.inj e)), Or.inr ⟨i, rfl⟩⟩
  rcases w with n | n
  · obtain ⟨p, rfl, hp⟩ := portCase a n h
    obtain ⟨q, rfl, hq⟩ := portCase b n hb.symm
    obtain ⟨r, rfl, hr⟩ := portCase c n hc.symm
    have inj : ∀ p q : Port s, (portNumber p).val = (portNumber q).val → p = q := by
      intro p q e
      have := finProdFinEquiv.injective (Fin.ext e : portNumber p = portNumber q)
      rw [Prod.mk.injEq] at this
      exact Prod.ext (finProdFinEquiv.injective this.1) this.2
    have d1 : (portNumber p).val ≠ (portNumber q).val := fun e => ab (by rw [inj _ _ e])
    have d2 : (portNumber p).val ≠ (portNumber r).val := fun e => ac (by rw [inj _ _ e])
    have d3 : (portNumber q).val ≠ (portNumber r).val := fun e => bc (by rw [inj _ _ e])
    omega
  · obtain ⟨p, rfl, hp, kp⟩ := restCase a n h
    obtain ⟨q, rfl, hq, kq⟩ := restCase b n hb.symm
    obtain ⟨r, rfl, hr, kr⟩ := restCase c n hc.symm
    have inj : ∀ p q : PrismEdge s, ((∃ u, p = .inl (u, 1)) ∨ ∃ i, p = .inr (.inr i)) →
        ((∃ u, q = .inl (u, 1)) ∨ ∃ i, q = .inr (.inr i)) → restNumber p = restNumber q →
        p = q := by
      rintro p q (⟨u, rfl⟩ | ⟨i, rfl⟩) (⟨v, rfl⟩ | ⟨j, rfl⟩) e <;> simp only [restNumber] at e
      · rw [finProdFinEquiv.injective (Fin.ext e)]
      · have := (finProdFinEquiv u).isLt
        omega
      · have := (finProdFinEquiv v).isLt
        omega
      · rw [show i = j from Fin.ext (by omega)]
    have d1 : restNumber p ≠ restNumber q := fun e => ab (by rw [inj _ _ kp kq e])
    have d2 : restNumber p ≠ restNumber r := fun e => ac (by rw [inj _ _ kp kr e])
    have d3 : restNumber q ≠ restNumber r := fun e => bc (by rw [inj _ _ kq kr e])
    omega

theorem family_label_proper (a b : PrismVertex s) (adj : (subdivision s).Adj a b) :
    familyLabel a ≠ familyLabel b := by
  intro same
  have key : ∀ (p : Port s) (e : PrismEdge s), familyLabel (.inl p) ≠ familyLabel (.inr e) := by
    intro p e h
    rcases e with ⟨v, j⟩ | v | i
    · simp only [familyLabel] at h
      split at h <;> simp at h
    · simp [familyLabel] at h
    · simp [familyLabel] at h
  rcases a with p | e <;> rcases b with q | e'
  · exact adj
  · exact key p e' same
  · exact key q e same.symm
  · exact adj

theorem family_upper (s : ℕ) : HasColoring (subdivision s) ((13 * s + 1) / 2) := by
  have card : Fintype.card (FamilyColor s) = (13 * s + 1) / 2 := by
    simp only [FamilyColor, Station, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun v => e (familyLabel v), ?_, ?_⟩
  · intro a b adj same
    exact family_label_proper a b adj (e.injective same)
  · intro n p hp i j l ij il jl eqj eql
    have ne : ∀ {i j : Fin n}, i ≠ j → p i ≠ p j := fun h e => h (hp.1 _ _ e)
    have hj := e.injective eqj
    have hl := e.injective eql
    obtain ⟨u, hu⟩ := family_label_pairs _ _ _ (ne ij) (ne il) (ne jl) hj hl
    exact family_no_three hp ij il jl (family_label_star u _ hu)
      (family_label_star u _ (hj.symm.trans hu)) (family_label_star u _ (hl.symm.trans hu))

def externalEdge : Port s → PrismEdge s
  | ((r, i), d) =>
    if d = 0 then .inr (.inl (r, i))
    else if d = 1 then .inr (.inl (r, (finRotate s).symm i))
    else .inr (.inr i)

def portStar (q : Port s) : Finset (PrismVertex s) :=
  {.inr (.inl q), .inr (.inl (q.1, (finRotate 3).symm q.2)), .inr (externalEdge q)}

theorem mem_portStar (q : Port s) (x : PrismVertex s) (h : (subdivision s).Adj (.inl q) x) :
    x ∈ portStar q := by
  rcases x with p | ⟨v, j⟩ | ⟨r, i⟩ | i
  · exact False.elim h
  · change incident s q (.inl (v, j)) at h
    rcases h with h | h
    · change q = (v, j) at h
      subst q
      simp [portStar]
    · change q = (v, finRotate 3 j) at h
      subst q
      simp only [portStar, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_apply]
      exact Or.inr (Or.inl trivial)
  · change incident s q (.inr (.inl (r, i))) at h
    rcases h with h | h
    · change q = ((r, i), 0) at h
      subst q
      simp [portStar, externalEdge]
    · change q = ((r, finRotate s i), 1) at h
      subst q
      have back : externalEdge (((r, finRotate s i), 1) : Port s) = .inr (.inl (r, i)) := by
        unfold externalEdge
        dsimp only
        rw [ite_eq_right (show (1 : Fin 3) ≠ 0 by decide), ite_eq_left rfl, Equiv.symm_apply_apply]
      simp only [portStar, back, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr trivial)
  · change incident s q (.inr (.inr i)) at h
    have two : (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
    rcases h with h | h
    · change q = ((0, i), 2) at h
      subst q
      simp [portStar, externalEdge, two.1, two.2]
    · change q = ((1, i), 2) at h
      subst q
      simp [portStar, externalEdge, two.1, two.2]

def edgeOf (a b : Port s) : PrismEdge s :=
  if a.1 = b.1 then .inl (a.1, if b.2 = finRotate 3 a.2 then a.2 else b.2)
  else if a.2 = 0 then .inr (.inl a.1)
  else if a.2 = 1 then .inr (.inl b.1)
  else .inr (.inr a.1.2)

theorem edgeOf_ends (hs : 3 ≤ s) (e : PrismEdge s) :
    edgeOf (prismEnds s e).1 (prismEnds s e).2 = e ∧
      edgeOf (prismEnds s e).2 (prismEnds s e).1 = e := by
  rcases e with ⟨u, j⟩ | ⟨r, i⟩ | i
  · have h1 : ∀ j : Fin 3, ¬j = finRotate 3 (finRotate 3 j) := by decide
    constructor
    · change edgeOf (u, j) (u, finRotate 3 j) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · change edgeOf (u, finRotate 3 j) (u, j) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (h1 j)]
  · have moved : finRotate s i ≠ i := by
      have : NeZero s := ⟨by omega⟩
      intro h
      rw [finRotate_apply] at h
      have one : (1 : Fin s) = 0 := add_left_cancel (a := i) (by rw [h, add_zero])
      have := congrArg Fin.val one
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have ne : ((r, i) : Station s) ≠ (r, finRotate s i) := fun h => moved (congrArg Prod.snd h).symm
    constructor
    · change edgeOf ((r, i), 0) ((r, finRotate s i), 1) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_right ne, ite_eq_left rfl]
    · change edgeOf ((r, finRotate s i), 1) ((r, i), 0) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_right ne.symm, ite_eq_right (show (1 : Fin 3) ≠ 0 by decide), ite_eq_left rfl]
  · have two : (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
    have ne : ((0, i) : Station s) ≠ (1, i) := fun h =>
      (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
    constructor
    · change edgeOf ((0, i), 2) ((1, i), 2) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_right ne, ite_eq_right two.1, ite_eq_right two.2]
    · change edgeOf ((1, i), 2) ((0, i), 2) = _
      unfold edgeOf
      dsimp only
      rw [ite_eq_right ne.symm, ite_eq_right two.1, ite_eq_right two.2]

theorem common_port (hs : 3 ≤ s) {a b : PrismVertex s} (ab : a ≠ b) {q t : Port s}
    (qa : (subdivision s).Adj (.inl q) a) (qb : (subdivision s).Adj (.inl q) b)
    (ta : (subdivision s).Adj (.inl t) a) (tb : (subdivision s).Adj (.inl t) b) : q = t := by
  by_contra qt
  apply ab
  have ends : ∀ x, (subdivision s).Adj (.inl q) x → (subdivision s).Adj (.inl t) x →
      x = .inr (edgeOf q t) := by
    intro x h1 h2
    rcases x with p | e
    · exact False.elim h1
    change incident s q e at h1
    change incident s t e at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) qt
    · rw [h1, h2, (edgeOf_ends hs e).1]
    · rw [h1, h2, (edgeOf_ends hs e).2]
    · exact absurd (h1.trans h2.symm) qt
  rw [ends a qa ta, ends b qb tb]

theorem family_lower (hs : 3 ≤ s) {k : ℕ} {col : PrismVertex s → Fin k}
    (valid : ValidColoring (subdivision s) col) : (13 * s + 1) / 2 ≤ k := by
  classical
  let fib (c : Fin k) := Finset.univ.filter (col · = c)
  have mem_fib : ∀ c x, x ∈ fib c ↔ col x = c := fun c x => by simp [fib]
  have triple : ∀ a b c : PrismVertex s, a ≠ b → a ≠ c → b ≠ c → col a = col b → col a = col c →
      ∃ q : Port s, (subdivision s).Adj (.inl q) a ∧ (subdivision s).Adj (.inl q) b ∧
        (subdivision s).Adj (.inl q) c := by
    intro a b c ab ac bc same1 same2
    rcases family_triple hs a b c ab ac bc with ⟨m, p, hp, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩ | h
    · exact False.elim (valid.monophonic p hp i j l (fun e => ab (congrArg _ e))
        (fun e => ac (congrArg _ e)) (fun e => bc (congrArg _ e)) same1 same2)
    · exact h
  have large : ∀ c, 2 < (fib c).card → ∃ q : Port s, fib c = portStar q := by
    intro c big
    obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := Finset.two_lt_card_iff.mp big
    have ea := (mem_fib _ _).1 ha
    have eb := (mem_fib _ _).1 hb
    have ed := (mem_fib _ _).1 hd
    obtain ⟨q, qa, qb, _⟩ := triple a b d ab ad bd (ea.trans eb.symm) (ea.trans ed.symm)
    have subset : fib c ⊆ portStar q := by
      intro x hx
      by_cases ax : x = a
      · exact mem_portStar q x (ax ▸ qa)
      by_cases bx : x = b
      · exact mem_portStar q x (bx ▸ qb)
      have ex := (mem_fib _ _).1 hx
      obtain ⟨t, ta, tb, tx⟩ := triple a b x ab (Ne.symm ax) (Ne.symm bx) (ea.trans eb.symm)
        (ea.trans ex.symm)
      exact mem_portStar q x (common_port hs ab qa qb ta tb ▸ tx)
    exact ⟨q, Finset.eq_of_subset_of_card_le subset (Finset.card_le_three.trans big)⟩
  let bigs := Finset.univ.filter fun c => 2 < (fib c).card
  have few : bigs.card ≤ 2 * s := by
    have center (c : ↥bigs) : ∃ q : Port s, fib c.val = portStar q :=
      large c.val (Finset.mem_filter.mp c.property).2
    choose q hq using center
    have inj : Function.Injective fun c => (q c).1 := by
      intro c d e
      have shared : ∀ i j : Fin 3, ∃ l : Fin 3, (i = l ∨ i = finRotate 3 l) ∧
          (j = l ∨ j = finRotate 3 l) := by decide
      obtain ⟨l, h1, h2⟩ := shared (q c).2 (q d).2
      have inStar : ∀ (p : Port s), p.1 = (q c).1 → (p.2 = l ∨ p.2 = finRotate 3 l) →
          (.inr (.inl ((q c).1, l)) : PrismVertex s) ∈ portStar p := by
        intro p hp h
        apply mem_portStar
        change incident s p (.inl ((q c).1, l))
        rcases h with h | h
        · exact Or.inl (Prod.ext hp h)
        · exact Or.inr (Prod.ext hp h)
      have m1 := inStar (q c) rfl h1
      have m2 := inStar (q d) e.symm h2
      rw [← hq] at m1 m2
      exact Subtype.ext (((mem_fib _ _).1 m1).symm.trans ((mem_fib _ _).1 m2))
    have := Fintype.card_le_of_injective _ inj
    simpa only [Fintype.card_coe, Station, Fintype.card_prod, Fintype.card_fin] using this
  have each (c : Fin k) : (fib c).card ≤ 2 + (if c ∈ bigs then 1 else 0) := by
    by_cases h : c ∈ bigs
    · obtain ⟨q, e⟩ := large c (Finset.mem_filter.mp h).2
      have : (portStar q).card ≤ 3 := Finset.card_le_three
      rw [ite_eq_left h, e]
      exact this
    · have small : ¬2 < (fib c).card := by simpa [bigs] using h
      rw [ite_eq_right h]
      omega
  have total : 15 * s = ∑ c : Fin k, (fib c).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, vertex_count] at h
    exact h
  have ex : (∑ c : Fin k, if c ∈ bigs then 1 else 0 : ℕ) = bigs.card := by
    rw [← Finset.sum_filter]
    simp
  have count := Finset.sum_le_sum (s := Finset.univ) (fun c _ => each c)
  rw [← total, Finset.sum_add_distrib, ex] at count
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at count
  omega

/-- The independent monophonic chromatic number of the subdivided expanded
prism of length `s` is `⌈13 s / 2⌉`. -/
theorem family_primal_exact (hs : 3 ≤ s) :
    ChromaticNumber (subdivision s) ((13 * s + 1) / 2) :=
  ⟨family_upper s, fun _ ⟨_, h⟩ => family_lower hs h⟩

/-- Every member of the family disproves the monophonic product bound. -/
theorem expanded_prism_family_counterexample (hs : 3 ≤ s) :
    Fintype.card (PrismVertex s) = 15 * s ∧
    ChromaticNumber (subdivision s) ((13 * s + 1) / 2) ∧
    ChromaticNumber (subdivision s)ᶜ (9 * s) ∧
    ((Fintype.card (PrismVertex s) + 1 : ℝ) / 2) ^ 2 <
      (((13 * s + 1) / 2 : ℕ) : ℝ) * ((9 * s : ℕ) : ℝ) := by
  refine ⟨vertex_count s, family_primal_exact hs, family_dual_exact s, ?_⟩
  rw [vertex_count]
  rcases hs.lt_or_eq with h | h
  · have four : (4 : ℝ) ≤ s := by exact_mod_cast h
    have half : 13 * s ≤ 2 * ((13 * s + 1) / 2) := by omega
    have half' : (13 : ℝ) * s ≤ 2 * (((13 * s + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast half
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right half' (show (0 : ℝ) ≤ s by positivity)]
  · subst s
    norm_num

end MonophonicProduct
