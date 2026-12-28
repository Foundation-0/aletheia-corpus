import ExtremalRamsey.Checker
import ExtremalRamsey.ErdosKoRado

/-!
# Soundness of the checker

`Valid` states the meaning of each kind of certificate in terms of graphs, colourings and families.
`check_sound` proves that every accepted certificate is valid.
-/

namespace ExtremalRamsey

open Graph

/-! ## Meaning of the tests -/

theorem ensure_ok {b : Bool} {c : FaultCode} {k : CheckResult} :
    ensure b c k = .ok ↔ b = true ∧ k = .ok := by
  cases b <;> simp [ensure]

theorem allLt_iff {b : Nat} {l : List Nat} : allLt b l = true ↔ ∀ x, x ∈ l → x < b := by
  simp [allLt, List.all_eq_true]

theorem nodupB_iff : ∀ {l : List Nat}, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | a :: l => by simp [nodupB, List.nodup_cons, nodupB_iff (l := l)]

theorem pairB_iff {p : Nat → Nat → Bool} : ∀ {l : List Nat},
    pairB p l = true ↔ l.Pairwise fun x y => p x y = true
  | [] => by simp [pairB]
  | a :: l => by simp [pairB, List.pairwise_cons, List.all_eq_true, pairB_iff (l := l)]

theorem binom_eq : ∀ n k, binom n k = choose n k
  | _, 0 => by rw [choose_zero_right, binom]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    rw [binom, binom_eq n k, succ_mul_choose, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]

/-- A list of numbers below `n` is a list of elements of `Fin n`. -/
theorem exists_fin_list {n : Nat} : ∀ {l : List Nat}, (∀ x, x ∈ l → x < n) →
    ∃ l' : List (Fin n), l'.map Fin.val = l
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨l', hl⟩ := exists_fin_list (l := l) fun x hx => h x (.tail _ hx)
    exact ⟨⟨a, h a (.head _)⟩ :: l', by rw [List.map_cons, hl]⟩

/-- Accepted rows describe a graph. -/
theorem withGraph_ok {n : Nat} {rows : List Nat} {k : CheckResult} (h : withGraph n rows k = .ok) :
    (∃ G : Graph (Fin n), Describes (rowAdj rows) G) ∧ k = .ok := by
  simp only [withGraph, ensure_ok, allB_iff, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨_, _, h1, h2, h3⟩ := h
  refine ⟨⟨⟨fun i j => rowAdj rows i.1 j.1, fun i j => ?_, fun i => h1 i.1 i.2⟩, fun _ _ => rfl⟩, h3⟩
  rcases Nat.lt_trichotomy i.1 j.1 with g | g | g
  · exact (h2 j.1 j.2 i.1 g).symm
  · rw [g]
  · exact h2 i.1 i.2 j.1 g

/-! ## Families stored as masks -/

/-- The subset of `Fin n` stored in a mask. -/
def setOf (n m : Nat) : Fin n → Prop := fun i => bit m i.1 = true

/-- The family of subsets stored in a list of masks. -/
def familyOf (n : Nat) (ms : List Nat) : (Fin n → Prop) → Prop := fun A => ∃ m, m ∈ ms ∧ setOf n m = A

theorem maskOf_bit (m : Nat) : ∀ n, maskOf (bit m) n = m % 2 ^ n
  | 0 => by rw [maskOf, Nat.pow_zero, Nat.mod_one]
  | n + 1 => by
    rw [maskOf, maskOf_bit m n, Nat.pow_succ, Nat.mod_mul, bit_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> simp [h]

theorem setOf_inj {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : setOf n a = setOf n b) : a = b := by
  have h1 : maskOf (bit a) n = maskOf (bit b) n := maskOf_congr fun i hi =>
    Bool.eq_iff_iff.2 (Eq.to_iff (congrFun h ⟨i, hi⟩))
  rwa [maskOf_bit, maskOf_bit, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1

theorem card_setOf (n m : Nat) : card (setOf n m) = pop n m := card_fin n (bit m)

/-- Accepted masks are different subsets with `k` elements. -/
theorem withFamily_ok {n k : Nat} {ms : List Nat} {r : CheckResult} (h : withFamily n k ms r = .ok) :
    (card (familyOf n ms) = ms.length ∧ ∀ A, familyOf n ms A → card A = k) ∧ r = .ok := by
  simp only [withFamily, ensure_ok, allLt_iff, nodupB_iff, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, h4⟩
  · rw [← List.length_map (f := setOf n) (as := ms)]
    refine card_eq_length (nodup_map_of_inj h2 fun x y hx hy => setOf_inj (h1 x hx) (h1 y hy)) fun A => ?_
    rw [List.mem_map]
    exact Iff.rfl
  · rintro _ ⟨m, hm, rfl⟩
    rw [card_setOf]
    exact h3 m hm

/-! ## The meaning of a certificate -/

/-- What a certificate of each kind claims. -/
def Valid (p : CertPkg) : Prop :=
  match p.kind, p.fields with
  | 1, [[n, r, e, d], rows] => 1 ≤ r ∧ ∃ G : Graph (Fin n), Describes (rowAdj rows) G ∧ G.edges = e ∧
      ¬ G.HasClique (r + 1) ∧ e + d = (turan n r).edges
  | 2, [[n, r, u, v], l] => ∃ (x y : Fin n) (hne : x ≠ y), x.1 = u ∧ y.1 = v ∧
      (turan n r).adj x y = false ∧ ∃ l' : List (Fin n), l'.map Fin.val = l ∧ l'.length = r + 1 ∧
        l'.Pairwise fun a b => ((turan n r).addEdge x y hne).adj a b = true
  | 3, [[n, e], rows] => ∃ G : Graph (Fin n), Describes (rowAdj rows) G ∧ G.edges = e ∧ ¬ G.HasC4 ∧
      4 * (e * e) + n * n ≤ 2 * n * e + n * (n * n)
  | 4, [[m, n, d], rows] => ∃ R : Fin m → Fin n → Bool, (∀ i j, R i j = rowAdj rows i.1 j.1) ∧ ¬ HasK22 R ∧
      (sum fun i => choose (rowDeg R i) 2) + d = choose n 2
  | 5, [[n, a, b, c, d], rows] => ∃ G : Graph (Fin n), Describes (rowAdj rows) G ∧
      ∃ w x y z : Fin n, (w.1 = a ∧ x.1 = b ∧ y.1 = c ∧ z.1 = d) ∧ w ≠ y ∧ x ≠ z ∧ G.adj w x = true ∧
        G.adj x y = true ∧ G.adj y z = true ∧ G.adj z w = true
  | 6, [[n, s, t], rows] => (∃ G : Graph (Fin n), Describes (rowAdj rows) G ∧ ¬ G.HasClique s ∧
      ¬ G.HasIndep t) ∧ n < ramsey s t
  | 7, [[n, s, t, side], rows, l] => choose (s + t - 2) (s - 1) ≤ n ∧ ramsey s t ≤ n ∧
      ∃ G : Graph (Fin n), Describes (rowAdj rows) G ∧ ∃ l' : List (Fin n), l'.map Fin.val = l ∧
        ((side = 0 ∧ l.length = s ∧ l'.Pairwise fun x y => G.adj x y = true) ∨
          (side = 1 ∧ l.length = t ∧ l'.Pairwise fun x y => x ≠ y ∧ G.adj x y = false))
  | 8, [[n, k], c] => SumFree n k (colourOf c) ∧ n ≤ schurNumber k
  | 9, [[n, k, x, y, z], c] => (1 ≤ x ∧ 1 ≤ y ∧ x + y = z ∧ z ≤ n) ∧ colourOf c x = colourOf c y ∧
      colourOf c y = colourOf c z ∧ ¬ SumFree n k (colourOf c)
  | 10, [[n, k], ms] => 2 * k ≤ n ∧ Intersecting k (familyOf n ms) ∧ card (familyOf n ms) = ms.length ∧
      ms.length ≤ choose (n - 1) (k - 1)
  | 11, [[n, k, x], ms] => ∃ c : Fin n, c.1 = x ∧ (∀ A, familyOf n ms A ↔ star k c A) ∧
      ms.length = choose (n - 1) (k - 1)
  | 12, [[n, k], ms] => k < n ∧ n < 2 * k ∧ (∀ A, familyOf n ms A ↔ card A = k) ∧
      Intersecting k (familyOf n ms) ∧ ms.length = choose n k ∧ choose (n - 1) (k - 1) < ms.length
  | _, _ => False

/-! ## Soundness, kind by kind -/

theorem turan_describes (n r : Nat) : Describes (fun i j => i % r != j % r) (turan n r) := fun _ _ => rfl

theorem turan_sound {n r e d : Nat} {rows : List Nat} (h : checkTuran n r e d rows = .ok) :
    Valid ⟨1, [[n, r, e, d], rows]⟩ := by
  simp only [checkTuran, ensure_ok, decide_eq_true_iff] at h
  obtain ⟨_, hr, h⟩ := h
  obtain ⟨⟨G, hG⟩, h⟩ := withGraph_ok h
  simp only [ensure_ok, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  rw [← edges_eq hG] at h1
  rw [← edges_eq (turan_describes n r)] at h3
  exact ⟨hr, G, hG, by omega, not_hasClique hG h2, by omega⟩

theorem saturated_sound {n r u v : Nat} {l : List Nat} (h : checkSaturated n r u v l = .ok) :
    Valid ⟨2, [[n, r, u, v], l]⟩ := by
  simp only [checkSaturated, ensure_ok, decide_eq_true_iff, allLt_iff, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, pairB_iff] at h
  obtain ⟨_, _, h1, ⟨h2, h3⟩, h4, h5, _⟩ := h
  have hu := h1 u (.head _)
  have hv := h1 v (.tail _ (.head _))
  obtain ⟨l', hl⟩ := exists_fin_list fun x hx => h1 x (.tail _ (.tail _ hx))
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => h2 (Fin.mk.inj e), rfl, rfl, by simp [turan, h3], l', hl,
    by rw [← h4, ← hl, List.length_map], ?_⟩
  rw [← hl, List.pairwise_map] at h5
  exact h5.imp fun h => by
    simpa [addEdge, turan, Fin.ext_iff] using h

theorem c4Free_sound {n e : Nat} {rows : List Nat} (h : checkC4Free n e rows = .ok) :
    Valid ⟨3, [[n, e], rows]⟩ := by
  simp only [checkC4Free, ensure_ok] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨⟨G, hG⟩, h⟩ := withGraph_ok h
  simp only [ensure_ok, beq_iff_eq] at h
  obtain ⟨h1, h2, _⟩ := h
  rw [← edges_eq hG] at h1
  obtain rfl : G.edges = e := by omega
  have h3 := (hasC4_iff hG).1 h2
  exact ⟨G, hG, rfl, h3, G.kst h3⟩

theorem incidence_sound {m n d : Nat} {rows : List Nat} (h : checkIncidence m n d rows = .ok) :
    Valid ⟨4, [[m, n, d], rows]⟩ := by
  simp only [checkIncidence, ensure_ok, beq_iff_eq, pairB_iff, decide_eq_true_iff, binom_eq] at h
  obtain ⟨_, h1, _, h2, h3, _⟩ := h
  subst h1
  refine ⟨fun i j => rowAdj rows i.1 j.1, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨a, a', b, b', h4, h5, h6, h7, h8, h9⟩
    have key : ∀ i j : Fin rows.length, i.1 < j.1 → rowAdj rows i.1 b.1 = true → rowAdj rows i.1 b'.1 = true →
        rowAdj rows j.1 b.1 = true → rowAdj rows j.1 b'.1 = true → False := by
      intro i j hij g1 g2 g3 g4
      have h10 := List.pairwise_iff_getElem.1 h2 i.1 j.1 i.2 j.2 hij
      have g := card_fin n fun x => bit rows[i.1] x && bit rows[j.1] x
      have e1 : rows.getD i.1 0 = rows[i.1] := by simp [List.getD]
      have e2 : rows.getD j.1 0 = rows[j.1] := by simp [List.getD]
      rw [rowAdj, e1] at g1 g2
      rw [rowAdj, e2] at g3 g4
      have h11 := length_le_card (s := fun x : Fin n => (bit rows[i.1] x.1 && bit rows[j.1] x.1) = true)
        (l := [b, b']) (by simpa using h5) (by simp [g1, g2, g3, g4])
      simp only [List.length_cons, List.length_nil] at h11
      omega
    rcases Nat.lt_or_gt_of_ne fun e => h4 (Fin.ext e) with g | g
    · exact key a a' g h6 h7 h8 h9
    · exact key a' a g h8 h9 h6 h7
  · have h4 : ∀ i : Fin rows.length, rowDeg (fun (i : Fin rows.length) (j : Fin n) => rowAdj rows i.1 j.1) i =
        pop n (rows.getD i.1 0) := fun i => card_fin n (bit (rows.getD i.1 0))
    rw [sum_congr fun i => by rw [h4 i], sum_fin rows.length fun i => choose (pop n (rows.getD i 0)) 2, ← h3]
    congr 2
    apply List.ext_getElem
    · simp
    · intro i h5 h6
      simp only [List.length_map, List.length_range] at h5
      simp [h5]

theorem fourCycle_sound {n a b c d : Nat} {rows : List Nat} (h : checkFourCycle n a b c d rows = .ok) :
    Valid ⟨5, [[n, a, b, c, d], rows]⟩ := by
  simp only [checkFourCycle, ensure_ok] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨⟨G, hG⟩, h⟩ := withGraph_ok h
  simp only [ensure_ok, allLt_iff, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨h1, ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩ := h
  have ha := h1 a (by simp)
  have hb := h1 b (by simp)
  have hc := h1 c (by simp)
  have hd := h1 d (by simp)
  exact ⟨G, hG, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨rfl, rfl, rfl, rfl⟩, fun e => h2 (Fin.mk.inj e),
    fun e => h3 (Fin.mk.inj e), by rw [hG]; exact h4, by rw [hG]; exact h5, by rw [hG]; exact h6,
    by rw [hG]; exact h7⟩

theorem avoid_sound {n s t : Nat} {rows : List Nat} (h : checkAvoid n s t rows = .ok) :
    Valid ⟨6, [[n, s, t], rows]⟩ := by
  simp only [checkAvoid, ensure_ok] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨⟨G, hG⟩, h⟩ := withGraph_ok h
  simp only [ensure_ok] at h
  have h1 := not_hasClique hG h.1
  have h2 := not_hasIndep hG h.2.1
  exact ⟨⟨G, hG, h1, h2⟩, Nat.lt_of_not_le fun h => (arrows_iff.2 h G).elim h1 h2⟩

theorem forced_sound {n s t side : Nat} {rows l : List Nat} (h : checkForced n s t side rows l = .ok) :
    Valid ⟨7, [[n, s, t, side], rows, l]⟩ := by
  simp only [checkForced, ensure_ok, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨_, ⟨⟨hs, ht⟩, hside⟩, h⟩ := h
  obtain ⟨⟨G, hG⟩, h⟩ := withGraph_ok h
  simp only [ensure_ok, decide_eq_true_iff, allLt_iff, binom_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨l', rfl⟩ := exists_fin_list h2
  refine ⟨h1, Nat.le_trans (ramsey_le_choose hs ht) h1, G, hG, l', rfl, ?_⟩
  match side, h3 with
  | 0, h3 =>
    simp only [ensure_ok, beq_iff_eq, pairB_iff, List.pairwise_map] at h3
    exact .inl ⟨rfl, h3.1, h3.2.1.imp fun h => (hG _ _).trans h⟩
  | side + 1, h3 =>
    simp only [ensure_ok, beq_iff_eq, pairB_iff, List.pairwise_map] at h3
    refine .inr ⟨by omega, h3.1, h3.2.1.imp fun h => ?_⟩
    rw [coAdj, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
    exact ⟨fun e => h.1 (congrArg Fin.val e), (hG _ _).trans h.2⟩

theorem schur_sound {n k : Nat} {c : List Nat} (h : checkSchur n k c = .ok) : Valid ⟨8, [[n, k], c]⟩ := by
  simp only [checkSchur, ensure_ok, sumFreeB_iff] at h
  exact ⟨h.2.2.2.1, sumFree_iff.1 ⟨_, h.2.2.2.1⟩⟩

theorem monoSum_sound {n k x y z : Nat} {c : List Nat} (h : checkMonoSum n k x y z c = .ok) :
    Valid ⟨9, [[n, k, x, y, z], c]⟩ := by
  simp only [checkMonoSum, ensure_ok, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨_, _, _, ⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩, ⟨h4, h5⟩, _⟩ := h
  exact ⟨⟨h1, h2, rfl, h3⟩, h4, h5, fun h => h.2 x y h1 h2 h3 ⟨h4, h5⟩⟩

theorem intersecting_sound {n k : Nat} {ms : List Nat} (h : checkIntersecting n k ms = .ok) :
    Valid ⟨10, [[n, k], ms]⟩ := by
  simp only [checkIntersecting, ensure_ok, decide_eq_true_iff] at h
  obtain ⟨_, hk, hn, h⟩ := h
  obtain ⟨⟨h1, h2⟩, h⟩ := withFamily_ok h
  simp only [ensure_ok, pairB_iff, decide_eq_true_iff] at h
  have h3 : ∀ a b, 1 ≤ countB n (fun i => bit a i && bit b i) → ∃ x, setOf n a x ∧ setOf n b x := by
    intro a b h
    rw [← card_fin] at h
    obtain ⟨x, hx⟩ := card_pos.1 h
    rw [Bool.and_eq_true] at hx
    exact ⟨x, hx⟩
  have hF : Intersecting k (familyOf n ms) := by
    refine ⟨h2, ?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    by_cases e : a = b
    · subst e
      have : 0 < card (setOf n a) := by rw [h2 _ ⟨a, ha, rfl⟩]; exact hk
      obtain ⟨x, hx⟩ := card_pos.1 this
      exact ⟨x, hx, hx⟩
    · exact rel_of_pairwise (R := fun a b => ∃ x, setOf n a x ∧ setOf n b x)
        (fun _ _ ⟨x, h, h'⟩ => ⟨x, h', h⟩) (h.1.imp fun h => h3 _ _ h) a b ha hb e
  exact ⟨hn, hF, h1, h1 ▸ erdos_ko_rado hk hn hF⟩

theorem star_sound {n k x : Nat} {ms : List Nat} (h : checkStar n k x ms = .ok) :
    Valid ⟨11, [[n, k, x], ms]⟩ := by
  simp only [checkStar, ensure_ok, decide_eq_true_iff, allLt_iff] at h
  obtain ⟨_, hk, hx, h⟩ := h
  have hx := hx x (.head _)
  obtain ⟨⟨h1, h2⟩, h⟩ := withFamily_ok h
  simp only [ensure_ok, List.all_eq_true, beq_iff_eq, binom_eq] at h
  obtain ⟨h3, h4, _⟩ := h
  have h5 : ∀ A, familyOf n ms A → star k ⟨x, hx⟩ A := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨h2 _ ⟨m, hm, rfl⟩, h3 m hm⟩
  exact ⟨⟨x, hx⟩, rfl, fun A => ⟨h5 A, eq_of_card_le h5 (by rw [card_star hk, h1, h4]; exact Nat.le_refl _) A⟩, h4⟩

theorem full_sound {n k : Nat} {ms : List Nat} (h : checkFull n k ms = .ok) : Valid ⟨12, [[n, k], ms]⟩ := by
  simp only [checkFull, ensure_ok, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨_, ⟨hk, hn⟩, h⟩ := h
  obtain ⟨⟨h1, h2⟩, h⟩ := withFamily_ok h
  simp only [ensure_ok, beq_iff_eq, binom_eq] at h
  obtain ⟨h3, _⟩ := h
  have hl : card (fun A : Fin n → Prop => card A = k) = choose n k := by rw [card_layer, size_fin]
  have h4 : ∀ A, familyOf n ms A ↔ card A = k := fun A =>
    ⟨h2 A, eq_of_card_le h2 (by rw [hl, h1, h3]; exact Nat.le_refl _) A⟩
  obtain ⟨_, _, h5⟩ := full_family_exceeds hk hn
  refine ⟨hk, hn, h4, ⟨h2, fun A B hA hB => (full_intersecting hn).meets A B (h2 A hA) (h2 B hB)⟩, h3, ?_⟩
  rw [h3, ← hl]
  exact h5

/-- **Soundness**: every accepted certificate is valid. -/
theorem check_sound (p : CertPkg) (h : check p = .ok) : Valid p := by
  obtain ⟨kind, fields⟩ := p
  unfold check at h
  simp only at h
  split at h
  · split at h
    · exact turan_sound h
    · cases h
  · split at h
    · exact saturated_sound h
    · cases h
  · split at h
    · exact c4Free_sound h
    · cases h
  · split at h
    · exact incidence_sound h
    · cases h
  · split at h
    · exact fourCycle_sound h
    · cases h
  · split at h
    · exact avoid_sound h
    · cases h
  · split at h
    · exact forced_sound h
    · cases h
  · split at h
    · exact schur_sound h
    · cases h
  · split at h
    · exact monoSum_sound h
    · cases h
  · split at h
    · exact intersecting_sound h
    · cases h
  · split at h
    · exact star_sound h
    · cases h
  · split at h
    · exact full_sound h
    · cases h
  · cases h

/-! ## Rows of the parity table -/

theorem code_eq_zero {r : CheckResult} : r.code = 0 ↔ r = .ok := by
  cases r with
  | ok => simp [CheckResult.code]
  | fault c => cases c <;> simp [CheckResult.code, FaultCode.code]

/-- The verdict code of the checker equals the stored code. -/
def rowOk (r : Nat × List (List Nat) × Nat) : Bool := (check ⟨r.1, r.2.1⟩).code == r.2.2

end ExtremalRamsey
