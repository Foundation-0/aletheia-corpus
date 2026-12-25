import Conjectures.SylverCoinage16.Memory

/-!
# No finite-memory strategy survives a hundred rounds at `⟨16⟩`

A state is found which is available both at `⟨16⟩` and at an even position containing all large
even integers. From there the responses to large odd moves form an `OddGame`, which is impossible.
-/

namespace SylverCoinage16

variable {σ : Type*} {f : σ → ℕ → ℕ} {τ : σ → ℕ → σ} {L : ℕ} {i0 : σ}

/-- `S[x, y]` as a closure. -/
theorem adj_adj_opening (x y : ℕ) :
    adj (adj opening x) y = AddSubmonoid.closure ({16, x, y} : Set ℕ) := by
  unfold opening adj
  rw [Set.insert_eq, Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.closure_union,
    sup_assoc]

theorem mem_three {a b c z : ℕ} (i j k : ℕ) (h : z = i * a + j * b + k * c) :
    z ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) := by
  have m : ∀ v ∈ ({a, b, c} : Set ℕ), ∀ n : ℕ, n * v ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) :=
    fun v hv n => by
      have := nsmul_mem (AddSubmonoid.subset_closure hv) n
      rwa [smul_eq_mul] at this
  rw [h]
  exact add_mem (add_mem (m a (Set.mem_insert _ _) i)
    (m b (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) j))
    (m c (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) k)

theorem sixteen_opening : 16 ∈ opening := AddSubmonoid.subset_closure rfl

theorem safe_opening {x : ℕ} (hx : 2 ≤ x) (h : ¬ 16 ∣ x) : Safe opening x := by
  refine ⟨hx, fun c => h ?_⟩
  obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 c
  exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩

theorem sym_two_odd {k : ℕ} (hk : Odd k) (h2 : 2 ≤ k) :
    Sym (AddSubmonoid.closure ({2, k} : Set ℕ)) (k - 2) := by
  have h := sym_pair (Nat.coprime_two_left.2 hk) le_rfl h2
  rwa [show 2 * k - 2 - k = k - 2 by omega] at h

theorem mem_two_odd {k z : ℕ} (hk : Odd k) (hz : Odd z) (h : k ≤ z) :
    z ∈ AddSubmonoid.closure ({2, k} : Set ℕ) := by
  have k1 := Nat.odd_iff.1 hk
  have z1 := Nat.odd_iff.1 hz
  exact mem_pair.2 ⟨(z - k) / 2, 1, by omega⟩

theorem map_two (p a b : ℕ) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).map (AddMonoidHom.mulLeft p)
      = AddSubmonoid.closure ({p * a, p * b} : Set ℕ) := by
  rw [AddMonoidHom.map_mclosure, Set.image_pair]
  rfl

theorem adj_map_two (p a b z : ℕ) :
    adj ((AddSubmonoid.closure ({a, b} : Set ℕ)).map (AddMonoidHom.mulLeft p)) z
      = AddSubmonoid.closure ({p * a, p * b, z} : Set ℕ) := by
  rw [map_two]
  unfold adj
  rw [← AddSubmonoid.closure_union]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The object of the passage to gcd two: a state available both at the opening and at an even
position of gcd two. -/
structure EvenBase (σ : Type*) (f : σ → ℕ → ℕ) (τ : σ → ℕ → σ) (L : ℕ) (i0 : σ) where
  C : AddSubmonoid ℕ
  n : ℕ
  i : σ
  le : n ≤ 4
  even : ∀ a ∈ C, a % 2 = 0
  h16 : 16 ∈ C
  large : ∃ c, ∀ a, c ≤ a → a % 2 = 0 → a ∈ C
  atS : Av f τ L i0 n i opening
  atC : Av f τ L i0 n i C

theorem even_closure {s : Set ℕ} (h : ∀ v ∈ s, v % 2 = 0) :
    ∀ a ∈ AddSubmonoid.closure s, a % 2 = 0 := by
  intro a ha
  induction ha using AddSubmonoid.closure_induction with
  | mem v hv => exact h v hv
  | zero => rfl
  | add u v _ _ hu hv => omega

/-- An even position containing `16` and twice an odd number serves as a base. -/
def evenBase {s : Set ℕ} {n : ℕ} {i : σ} (hn : n ≤ 4) (hs : ∀ v ∈ s, v % 2 = 0) (h16 : 16 ∈ s)
    {q : ℕ} (hq : Odd q) (h2q : 2 * q ∈ AddSubmonoid.closure s)
    (atS : Av f τ L i0 n i opening) (atC : Av f τ L i0 n i (AddSubmonoid.closure s)) :
    EvenBase σ f τ L i0 where
  C := AddSubmonoid.closure s
  n := n
  i := i
  le := hn
  even := even_closure hs
  h16 := AddSubmonoid.subset_closure h16
  large := large_of_two_odd (AddSubmonoid.subset_closure h16) h2q hq
  atS := atS
  atC := atC

section

variable [Finite σ] (hW : Survives f τ L 100 i0 opening)

include hW

/-- Uniform cutoffs at two positions, with replies above `m`. -/
theorem cutoff₂ {B C : AddSubmonoid ℕ} (hB : 16 ∈ B) (hC : 16 ∈ C) (m : ℕ) :
    ∃ X, ∀ x, X ≤ x → ∀ n < 100, ∀ i,
      (Safe B x → Av f τ L i0 n i B → m < f i x ∧ Av f τ L i0 (n + 1) (τ i x) B) ∧
      (Safe C x → Av f τ L i0 n i C → m < f i x ∧ Av f τ L i0 (n + 1) (τ i x) C) := by
  obtain ⟨X, hX⟩ := cutoff hW hB m
  obtain ⟨Y, hY⟩ := cutoff hW hC m
  exact ⟨max X Y, fun x hx n hn i =>
    ⟨fun s a => hX x (le_trans (le_max_left _ _) hx) s n hn i a,
      fun s a => hY x (le_trans (le_max_right _ _) hx) s n hn i a⟩⟩

set_option maxHeartbeats 2000000 in
-- one long case analysis with many linear arithmetic goals
/-- **Passage to gcd two.** -/
theorem exists_evenBase : Nonempty (EvenBase σ f τ L i0) := by
  have av0 : Av f τ L i0 0 i0 opening := av_of_reach Reach.init
  obtain ⟨X0, hX0⟩ := cutoff hW sixteen_opening (4 * L + 100)
  set k := 2 * (X0 + L + 50) + 1 with hk
  have kodd : Odd k := ⟨_, hk⟩
  have k1 := Nat.odd_iff.1 kodd
  set x := 8 * k with hx
  have xsafe : Safe opening x := safe_opening (by omega) (by omega)
  have xL : L < x := by omega
  obtain ⟨_, av1⟩ := hX0 x (by omega) xsafe 0 (by omega) i0 av0
  set y := f i0 x with hy
  obtain ⟨sy, xn⟩ := av_safe hW (by omega) av0 xL xsafe
  rw [← hy] at sy xn
  have av1C : Av f τ L i0 1 (τ i0 x) (adj (adj opening x) y) := av_succ av0 xL xsafe
  have P : IsP (adj (adj opening x) y) := (round_at hW (by omega) Reach.init xL xsafe).2
  have yn : y ∉ AddSubmonoid.closure ({16, x} : Set ℕ) := by
    have := sy.2
    unfold opening at this
    rwa [adj_closure_singleton] at this
  have xn' : x ∉ AddSubmonoid.closure ({16, y} : Set ℕ) := by
    unfold opening at xn
    rwa [adj_closure_singleton] at xn
  have mem2 : ∀ a b z i j : ℕ, z = i * a + j * b → z ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
    fun a b z i j h => mem_pair.2 ⟨i, j, h⟩
  have y2 : 2 ≤ y := sy.1
  have y16 : ¬ 16 ∣ y := fun c => yn (by
    obtain ⟨d, hd⟩ := c
    exact mem2 16 x y d 0 (hd.trans (by ring)))
  rcases (show y % 2 = 1 ∨ y % 8 = 0 ∨ y % 4 = 2 ∨ y % 8 = 4 by omega) with hy2 | hy8 | hy4 | hy4
  · -- an odd reply
    exfalso
    have yodd : Odd y := Nat.odd_iff.2 hy2
    rcases le_or_gt y k with c | c
    · refine xn' (mem2 16 y x ((k - y) / 2) 8 ?_)
      omega
    · have s := (sym_two_odd kodd (by omega)).lift (p := 8) (z := y) (by omega)
        (mem_two_odd kodd yodd c.le) (by
          have : Nat.Coprime (2 ^ 3) y := Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 yodd)
          simpa using this)
      rw [adj_map_two] at s
      rw [adj_adj_opening, hx] at P
      exact s.not_isP (by omega) P
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, y = 8 * m := ⟨y / 8, by omega⟩
    have modd : m % 2 = 1 := by
      by_contra c
      exact y16 ⟨m / 2, by omega⟩
    rcases lt_trichotomy m k with c | c | c
    · exact xn' (mem2 16 y x ((k - m) / 2) 1 (by omega))
    · exact yn (mem2 16 x y 0 1 (by omega))
    · exact yn (mem2 16 x y ((m - k) / 2) 1 (by omega))
  · obtain ⟨q, hq⟩ : ∃ q, y = 2 * q := ⟨y / 2, by omega⟩
    have qodd : Odd q := Nat.odd_iff.2 (by omega)
    rw [adj_adj_opening] at av1C
    refine ⟨evenBase (s := {16, x, y}) (n := 1) (i := τ i0 x) (by omega) ?_
      (Set.mem_insert _ _) qodd ?_ av1 av1C⟩
    · rintro v (rfl | rfl | rfl) <;> omega
    · rw [← hq]
      exact AddSubmonoid.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  · obtain ⟨q, hq⟩ : ∃ q, y = 4 * q := ⟨y / 4, by omega⟩
    have qodd : Odd q := Nat.odd_iff.2 (by omega)
    have q1 := Nat.odd_iff.1 qodd
    have qk : k < q := by
      rcases lt_trichotomy q k with c | c | c
      · exact absurd (mem2 16 y x ((k - q) / 2) 2 (by omega)) xn'
      · exact absurd (mem2 16 y x 0 2 (by omega)) xn'
      · exact c
    set B := adj (adj opening x) y with hB
    have Bcl : B = AddSubmonoid.closure ({16, x, y} : Set ℕ) := adj_adj_opening x y
    set A := AddSubmonoid.closure ({4, 2 * k, q} : Set ℕ) with hA
    have Aadj : adj ((AddSubmonoid.closure ({2, k} : Set ℕ)).map (AddMonoidHom.mulLeft 2)) q
        = A := adj_map_two 2 2 k q
    have symA : Sym A (2 * (k - 2) + (2 - 1) * q) := by
      rw [← Aadj]
      exact (sym_two_odd kodd (by omega)).lift le_rfl (mem_two_odd kodd qodd qk.le)
        (Nat.coprime_two_left.2 qodd)
    have BA : B = A.map (AddMonoidHom.mulLeft 4) := by
      rw [Bcl, hA, AddMonoidHom.map_mclosure, Set.image_insert_eq, Set.image_pair]
      simp only [AddMonoidHom.coe_mulLeft]
      have e1 : 4 * (2 * k) = x := by omega
      rw [e1, ← hq]
      rfl
    have B16 : 16 ∈ B := by
      rw [Bcl]; exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
    have B4 : ∀ b ∈ B, b % 4 = 0 := by
      intro b hb
      rw [BA] at hb
      obtain ⟨a, _, rfl⟩ := AddSubmonoid.mem_map.1 hb
      change (4 * a) % 4 = 0
      omega
    have inB : ∀ a ∈ A, 4 * a ∈ B := fun a ha => by
      rw [BA]; exact AddSubmonoid.mem_map.2 ⟨a, ha, rfl⟩
    have ofB : ∀ a, 4 * a ∈ B → a ∈ A := fun a ha => by
      rw [BA] at ha
      obtain ⟨a', h', e⟩ := AddSubmonoid.mem_map.1 ha
      change 4 * a' = 4 * a at e
      rwa [show a = a' by omega]
    have A4 : 4 ∈ A := AddSubmonoid.subset_closure (Set.mem_insert _ _)
    -- all large integers lie in `A`
    obtain ⟨c, hc⟩ : ∃ c, ∀ a, c ≤ a → a ∈ A := by
      refine large_of_odd (S := A) ?_ (e := q) ?_ qodd
      · have := nsmul_mem A4 4
        rwa [smul_eq_mul] at this
      · exact AddSubmonoid.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have safeB : ∀ t, Odd t → Safe B (2 * t) ∧ Safe opening (2 * t) := by
      intro t ht
      have := Nat.odd_iff.1 ht
      refine ⟨⟨by omega, fun h => ?_⟩, safe_opening (by omega) (by omega)⟩
      have := B4 _ h
      omega
    by_cases even : ∃ j : σ, ∃ n, 1 ≤ n ∧ n ≤ 3 ∧ Av f τ L i0 n j B ∧ Av f τ L i0 n j opening ∧
        ∀ T, ∃ t, T < t ∧ Odd t ∧ f j (2 * t) % 2 = 0
    · obtain ⟨j, n, n1, n3, aB, aS, ev⟩ := even
      obtain ⟨X1, hX1⟩ := cutoff hW sixteen_opening 0
      obtain ⟨t, tT, todd, teven⟩ := ev (X1 + L)
      obtain ⟨sB, sS⟩ := safeB t todd
      have tL : L < 2 * t := by omega
      obtain ⟨_, aS'⟩ := hX1 (2 * t) (by omega) sS n (by omega) j aS
      have aC := av_succ aB tL sB
      set w := f j (2 * t) with hw
      have Ccl : adj (adj B (2 * t)) w
          = AddSubmonoid.closure ({16, x, y, 2 * t, w} : Set ℕ) := by
        rw [Bcl]
        unfold adj
        rw [← AddSubmonoid.closure_union, ← AddSubmonoid.closure_union]
        congr 1
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [Ccl] at aC
      refine ⟨evenBase (s := {16, x, y, 2 * t, w}) (n := n + 1) (i := τ j (2 * t)) (by omega) ?_
        (Set.mem_insert _ _) todd (AddSubmonoid.subset_closure ?_) aS' aC⟩
      · rintro v (rfl | rfl | rfl | rfl | rfl) <;> omega
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert _ _)))
    · exfalso
      -- uniform threshold above which replies to twice an odd number are odd
      have thr : ∀ p : σ × Fin 4, ∃ T : ℕ, 1 ≤ p.2.val → Av f τ L i0 p.2 p.1 B →
          Av f τ L i0 p.2 p.1 opening → ∀ t, T < t → Odd t → f p.1 (2 * t) % 2 = 1 := by
        intro p
        by_contra h
        push Not at h
        obtain ⟨n1, aB, aS, _⟩ := h 0
        refine even ⟨p.1, p.2, n1, by omega, aB, aS, fun T => ?_⟩
        obtain ⟨_, _, _, t, tT, todd, ne⟩ := h T
        exact ⟨t, tT, todd, by omega⟩
      choose T hT using thr
      obtain ⟨M, hM⟩ := (Set.finite_range T).bddAbove
      obtain ⟨X2, hX2⟩ := cutoff₂ hW B16 sixteen_opening (4 * (c + L + 100))
      have odd_reply : ∀ j : σ, ∀ n, 1 ≤ n → (h3 : n ≤ 3) → Av f τ L i0 n j B →
          Av f τ L i0 n j opening → ∀ t, M < t → Odd t → f j (2 * t) % 2 = 1 := by
        intro j n n1 n3 aB aS t tM todd
        have : T (j, ⟨n, by omega⟩) ≤ M := hM ⟨_, rfl⟩
        exact hT (j, ⟨n, by omega⟩) n1 aB aS t (by omega) todd
      -- one round on twice a large odd number
      have rnd : ∀ j : σ, ∀ n, 1 ≤ n → n ≤ 3 → Av f τ L i0 n j B → Av f τ L i0 n j opening →
          ∀ t, M + X2 + L + 4 * c + 100 < t → Odd t →
            Odd (f j (2 * t)) ∧ t ≤ f j (2 * t) + 2 * c ∧ f j (2 * t) ≤ t + 2 * c ∧
            f j (2 * t) % 8 ≠ t % 8 ∧ L < 2 * t ∧ Safe B (2 * t) ∧ Safe opening (2 * t) ∧
            Av f τ L i0 (n + 1) (τ j (2 * t)) B ∧ Av f τ L i0 (n + 1) (τ j (2 * t)) opening := by
        intro j n n1 n3 aB aS t tl todd
        obtain ⟨sB, sS⟩ := safeB t todd
        have tL : L < 2 * t := by omega
        have h2 := hX2 (2 * t) (by omega) n (by omega) j
        have a1 := (h2.1 sB aB).2
        have a2 := (h2.2 sS aS).2
        have wodd : Odd (f j (2 * t)) := Nat.odd_iff.2 (odd_reply j n n1 n3 aB aS t (by omega) todd)
        obtain ⟨sw, tn⟩ := av_safe hW (by omega) aB tL sB
        set w := f j (2 * t) with hw
        have w1 := Nat.odd_iff.1 wodd
        have t1 := Nat.odd_iff.1 todd
        have P : IsP (adj (adj B (2 * t)) w) := by
          refine av_isP hW (by omega) (av_succ aB tL sB) ?_
          refine large_of_odd (mem_adj_of_mem (mem_adj_of_mem B16)) (self_mem_adj _ _) wodd
        -- `t - w` is not in `2 A`
        have low : ∀ a ∈ A, t = w + 2 * a → False := by
          intro a ha e
          refine tn (mem_adj.2 ⟨4 * a, inB a ha, 2, by omega⟩)
        have tA : t ∈ A := hc t (by omega)
        have Hadj : adj (adj B (2 * t)) w
            = adj ((adj (A.map (AddMonoidHom.mulLeft 2)) t).map (AddMonoidHom.mulLeft 2)) w := by
          congr 1
          rw [BA, hA]
          unfold adj
          rw [AddMonoidHom.map_mclosure, AddMonoidHom.map_mclosure,
            ← AddSubmonoid.closure_union, ← AddSubmonoid.closure_union,
            AddMonoidHom.map_mclosure, Set.image_union, Set.image_image, Set.image_singleton]
          congr 2
          ext v
          simp only [Set.mem_image, AddMonoidHom.coe_mulLeft]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u, hu, by ring⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u, hu, by ring⟩
        have high : ∀ a ∈ A, w = t + 2 * a → False := by
          intro a ha e
          have wH : w ∈ adj (A.map (AddMonoidHom.mulLeft 2)) t :=
            mem_adj.2 ⟨2 * a, AddSubmonoid.mem_map.2 ⟨a, ha, rfl⟩, 1, by omega⟩
          have s := (symA.lift le_rfl tA (Nat.coprime_two_left.2 todd)).lift le_rfl wH
            (Nat.coprime_two_left.2 wodd)
          rw [← Hadj] at s
          exact s.not_isP (by omega) P
        have zeroA : 0 ∈ A := A.zero_mem
        have hi : w ≤ t + 2 * c := by
          by_contra h
          exact high ((w - t) / 2) (hc _ (by omega)) (by omega)
        have lo : t ≤ w + 2 * c := by
          by_contra h
          exact low ((t - w) / 2) (hc _ (by omega)) (by omega)
        have m8 : ∀ a, a % 4 = 0 → a ∈ A := by
          intro a ha
          have := nsmul_mem A4 (a / 4)
          rwa [smul_eq_mul, show a / 4 * 4 = a by omega] at this
        have ne8 : w % 8 ≠ t % 8 := by
          intro e
          rcases le_total w t with h | h
          · exact low ((t - w) / 2) (m8 _ (by omega)) (by omega)
          · exact high ((w - t) / 2) (m8 _ (by omega)) (by omega)
        exact ⟨wodd, lo, hi, ne8, tL, sB, sS, a1, a2⟩
      -- the reply to the second input is determined modulo eight
      have two : ∀ j : σ, ∀ n, 1 ≤ n → n ≤ 2 → Av f τ L i0 n j B → Av f τ L i0 n j opening →
          ∀ t r, M + X2 + L + 4 * c + 100 < t → Odd t → M + X2 + L + 4 * c + 100 < r →
            r % 8 = f j (2 * t) % 8 → 7 * t < 10 * r → 10 * r < 8 * t → 20 * c + 100 < t →
            f (τ j (2 * t)) (2 * r) % 8 = (r + 4) % 8 := by
        intro j n n1 n2 aB aS t r tl todd rl r8 rlo rhi tc
        obtain ⟨wodd, lo, hi, _, tL, sB, sS, a1, a2⟩ := rnd j n n1 (by omega) aB aS t tl todd
        set w := f j (2 * t) with hw
        set j' := τ j (2 * t) with hj
        have w1 := Nat.odd_iff.1 wodd
        have rodd : Odd r := Nat.odd_iff.2 (by omega)
        have r1 := Nat.odd_iff.1 rodd
        have t1 := Nat.odd_iff.1 todd
        obtain ⟨w'odd, lo', hi', ne', rL, rB, rS, _, _⟩ :=
          rnd j' (n + 1) (by omega) (by omega) a1 a2 r rl rodd
        set w' := f j' (2 * r) with hw'
        have w'1 := Nat.odd_iff.1 w'odd
        set C1 := adj (adj B (2 * t)) w with hC1
        have aC1 : Av f τ L i0 (n + 1) j' C1 := av_succ aB tL sB
        have C1mem : ∀ z ∈ C1, z % 2 = 0 → z < 2 * w → z < 2 * t → z % 4 = 0 := by
          intro z hz ze zw zt
          obtain ⟨u, hu, β, rfl⟩ := mem_adj.1 hz
          obtain ⟨b, hb, α, rfl⟩ := mem_adj.1 hu
          have b4 := B4 b hb
          have α0 : α = 0 := by
            by_contra h
            have : 2 * t ≤ α * (2 * t) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have β2 : β < 2 := by
            by_contra h
            have : 2 * w ≤ β * w := Nat.mul_le_mul_right _ (by omega)
            omega
          subst α0
          rcases (show β = 0 ∨ β = 1 by omega) with rfl | rfl <;> omega
        have safeC1 : Safe C1 (2 * r) := by
          refine ⟨by omega, fun h => ?_⟩
          have := C1mem _ h (by omega) (by omega) (by omega)
          omega
        have P1 : IsP (adj (adj B (2 * r)) w') :=
          av_isP hW (by omega) (av_succ a1 rL rB)
            (large_of_odd (mem_adj_of_mem (mem_adj_of_mem B16)) (self_mem_adj _ _) w'odd)
        have P2 : IsP (adj (adj C1 (2 * r)) w') :=
          av_isP hW (by omega) (av_succ aC1 rL safeC1)
            (large_of_odd (mem_adj_of_mem (mem_adj_of_mem (mem_adj_of_mem (mem_adj_of_mem B16))))
              (self_mem_adj _ _) w'odd)
        have tr : 2 * t ∈ adj (adj B (2 * r)) w' := by
          refine mem_adj_of_mem (mem_adj.2 ⟨4 * ((t - r) / 2), inB _ (hc _ (by omega)), 1, ?_⟩)
          omega
        have wmem : w ∈ adj (adj B (2 * r)) w' := by
          by_contra h
          refine not_isP_adj P1 (x := w) ⟨by omega, h⟩ ?_
          have e : adj (adj (adj B (2 * r)) w') w = adj (adj C1 (2 * r)) w' := by
            have m : 2 * t ∈ adj (adj (adj B (2 * r)) w') w := mem_adj_of_mem tr
            rw [← adj_eq_self m, hC1]
            unfold adj
            ac_rfl
          rw [e]
          exact P2
        have diff : w' ≤ w ∧ (w - w') % 4 = 0 := by
          obtain ⟨u, hu, β, e⟩ := mem_adj.1 wmem
          obtain ⟨b, hb, α, rfl⟩ := mem_adj.1 hu
          have b4 := B4 b hb
          have α0 : α = 0 := by
            by_contra h
            have : 2 * r ≤ α * (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          subst α0
          have β3 : β < 3 := by
            by_contra h
            have : 3 * w' ≤ β * w' := Nat.mul_le_mul_right _ (by omega)
            omega
          rcases (show β = 0 ∨ β = 1 ∨ β = 2 by omega) with rfl | rfl | rfl <;> omega
        have m4 : w' % 4 = r % 4 := by omega
        have key : ∀ a b : ℕ, a % 4 = b % 4 → a % 8 ≠ b % 8 → a % 8 = (b + 4) % 8 :=
          fun a b h1 h2 => by omega
        exact key _ _ m4 ne'
      -- choose the rounds
      set N := 10 * (M + X2 + L + 20 * c + 200) with hN
      have T8 : ∀ (lo res : ℕ), res % 2 = 1 → ∃ v, lo ≤ v ∧ v < lo + 8 ∧ v % 8 = res % 8 :=
        fun lo res _ => ⟨lo + (res % 8 + 8 - lo % 8) % 8, by omega, by omega, by omega⟩
      set j := τ i0 x with hj
      set t := 2 * N + 1 with ht
      have todd : Odd t := ⟨_, ht⟩
      have aB1 : Av f τ L i0 1 j B := av1C
      have tl : M + X2 + L + 4 * c + 100 < t := by omega
      obtain ⟨wodd, lo, hi, _, _, _, _, a1, a2⟩ := rnd j 1 le_rfl (by omega) aB1 av1 t tl todd
      set w := f j (2 * t) with hw
      set j' := τ j (2 * t) with hj'
      have w1 := Nat.odd_iff.1 wodd
      obtain ⟨r, r0, r1, r8⟩ := T8 (3 * t / 4) w w1
      have rodd : Odd r := Nat.odd_iff.2 (by omega)
      have rl : M + X2 + L + 4 * c + 100 < r := by omega
      have w'8 := two j 1 le_rfl (by omega) aB1 av1 t r tl todd rl r8 (by omega) (by omega)
        (by omega)
      rw [← hj'] at w'8
      obtain ⟨w'odd, lo', hi', _, rL, rB, rS, a3, a4⟩ :=
        rnd j' 2 (by omega) (by omega) a1 a2 r rl rodd
      set w' := f j' (2 * r) with hw'
      set j'' := τ j' (2 * r) with hj''
      have w'1 := Nat.odd_iff.1 w'odd
      obtain ⟨v, v0, v1, v8⟩ := T8 (3 * r / 4) w' w'1
      have vodd : Odd v := Nat.odd_iff.2 (by omega)
      have vl : M + X2 + L + 4 * c + 100 < v := by omega
      have w''8 := two j' 2 (by omega) le_rfl a1 a2 r v rl rodd vl v8 (by omega) (by omega)
        (by omega)
      rw [← hj''] at w''8
      obtain ⟨w''odd, lo'', hi'', _, vL, _, vS, _, _⟩ :=
        rnd j'' 3 (by omega) le_rfl a3 a4 v vl vodd
      set w'' := f j'' (2 * v) with hw''
      have w''1 := Nat.odd_iff.1 w''odd
      set D1 := adj (adj opening (2 * r)) w' with hD1
      have aD1 : Av f τ L i0 3 j'' D1 := av_succ a2 rL rS
      have safeD1 : Safe D1 (2 * v) := by
        refine ⟨by omega, fun h => ?_⟩
        rw [hD1, adj_adj_opening] at h
        have : ∀ z ∈ AddSubmonoid.closure ({16, 2 * r, w'} : Set ℕ), z % 2 = 0 → z < 2 * w' →
            z < 2 * r → z % 16 = 0 := by
          intro z hz ze zw zr
          rw [← adj_adj_opening] at hz
          obtain ⟨u, hu, β, rfl⟩ := mem_adj.1 hz
          obtain ⟨b, hb, α, rfl⟩ := mem_adj.1 hu
          obtain ⟨d, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hb
          rw [smul_eq_mul] at ze zw zr ⊢
          have α0 : α = 0 := by
            by_contra h
            have : 2 * r ≤ α * (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have β2 : β < 2 := by
            by_contra h
            have : 2 * w' ≤ β * w' := Nat.mul_le_mul_right _ (by omega)
            omega
          subst α0
          rcases (show β = 0 ∨ β = 1 by omega) with rfl | rfl <;> omega
        have := this _ h (by omega) (by omega) (by omega)
        omega
      have P1 : IsP (adj (adj opening (2 * v)) w'') :=
        av_isP hW (by omega) (av_succ a4 vL vS)
          (large_of_odd (mem_adj_of_mem (mem_adj_of_mem sixteen_opening)) (self_mem_adj _ _)
            w''odd)
      have P2 : IsP (adj (adj D1 (2 * v)) w'') :=
        av_isP hW (by omega) (av_succ aD1 vL safeD1)
          (large_of_odd (mem_adj_of_mem (mem_adj_of_mem (mem_adj_of_mem (mem_adj_of_mem
            sixteen_opening)))) (self_mem_adj _ _) w''odd)
      have rmem : 2 * r ∈ adj (adj opening (2 * v)) w'' := by
        refine mem_adj.2 ⟨16 * ((r - w'') / 8), mem_adj_of_mem ?_, 2, by omega⟩
        have := nsmul_mem sixteen_opening ((r - w'') / 8)
        rwa [smul_eq_mul, mul_comm] at this
      have w'mem : w' ∈ adj (adj opening (2 * v)) w'' := by
        by_contra h
        refine not_isP_adj P1 (x := w') ⟨by omega, h⟩ ?_
        have e : adj (adj (adj opening (2 * v)) w'') w' = adj (adj D1 (2 * v)) w'' := by
          have m : 2 * r ∈ adj (adj (adj opening (2 * v)) w'') w' := mem_adj_of_mem rmem
          rw [← adj_eq_self m, hD1]
          unfold adj
          ac_rfl
        rw [e]
        exact P2
      obtain ⟨u, hu, β, e⟩ := mem_adj.1 w'mem
      obtain ⟨b, hb, α, rfl⟩ := mem_adj.1 hu
      obtain ⟨d, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hb
      rw [smul_eq_mul] at e
      have α0 : α = 0 := by
        by_contra h
        have : 2 * v ≤ α * (2 * v) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      subst α0
      have β3 : β < 3 := by
        by_contra h
        have : 3 * w'' ≤ β * w'' := Nat.mul_le_mul_right _ (by omega)
        omega
      rcases (show β = 0 ∨ β = 1 ∨ β = 2 by omega) with rfl | rfl | rfl <;> omega

end

theorem pos_empty : pos ∅ = opening := by
  unfold pos opening
  rw [insert_empty_eq]

/-- **Finite memory does not suffice.** For no finite set of memory states, initial state, reply
function, transition function and cutoff does the responder have a strategy surviving a hundred
rounds from `⟨16⟩`. -/
theorem no_finite_memory [Finite σ] (i0 : σ) (L : ℕ) (f : σ → ℕ → ℕ) (τ : σ → ℕ → σ) :
    ¬ Survives f τ L 100 i0 (AddSubmonoid.closure {16}) := by
  intro hW
  obtain ⟨E⟩ := exists_evenBase (i0 := i0) hW
  obtain ⟨c, hc⟩ := E.large
  obtain ⟨X, hX⟩ := cutoff₂ (i0 := i0) hW sixteen_opening E.h16 (L + c)
  have safeS : ∀ x, Odd x → L + c + 2 ≤ x → Safe opening x := fun x hx h => by
    have := Nat.odd_iff.1 hx
    exact safe_opening (by omega) (by omega)
  have safeC : ∀ x, Odd x → L + c + 2 ≤ x → Safe E.C x := fun x hx h => by
    have := Nat.odd_iff.1 hx
    exact ⟨by omega, fun m => by have := E.even x m; omega⟩
  let G : OddGame σ :=
    { f := f
      τ := τ
      K := fun n i => Av f τ L i0 n i opening ∧ Av f τ L i0 n i E.C
      V := fun n i F => Av f τ L i0 n i (pos F)
      X := X + L + c + 2
      D := c
      step := by
        intro n i x hn hK hx hX'
        have sS := safeS x hx (by omega)
        have sC := safeC x hx (by omega)
        have h := hX x (by omega) n hn i
        obtain ⟨big, a1⟩ := h.1 sS hK.1
        obtain ⟨_, a2⟩ := h.2 sC hK.2
        obtain ⟨sy, xn⟩ := av_safe hW hn hK.2 (by omega) sC
        set y := f i x with hy
        have x1 := Nat.odd_iff.1 hx
        have yodd : y % 2 = 1 := by
          by_contra h
          exact sy.2 (mem_adj_of_mem (hc y (by omega) (by omega)))
        refine ⟨Nat.odd_iff.2 yodd, ?_, ?_, a1, a2⟩
        · by_contra h
          refine xn (mem_adj.2 ⟨x - y, hc _ (by omega) (by omega), 1, by omega⟩)
        · by_contra h
          exact sy.2 (mem_adj.2 ⟨y - x, hc _ (by omega) (by omega), 1, by omega⟩)
      pos_step := by
        intro n i F x hn _ hV hx hX' hxF
        have xl : L < x := by omega
        have x1 := Nat.odd_iff.1 hx
        have s : Safe (pos F) x := ⟨by omega, hxF⟩
        obtain ⟨sy, xn⟩ := av_safe hW hn hV xl s
        have a := av_succ hV xl s
        refine ⟨?_, ?_, ?_⟩
        · rw [pos_insert]; exact sy.2
        · rw [pos_insert]; exact xn
        · rwa [Set.insert_comm, pos_insert, pos_insert] 
      restart := by
        intro n i h
        rw [pos_empty]
        exact h.1
      isP := by
        intro n i F hn _ hV ho
        obtain ⟨e, he, eo⟩ := ho
        exact av_isP hW hn hV (large_of_odd (sixteen_mem_pos F) (mem_pos he) eo) }
  exact G.false E.le ⟨E.atS, E.atC⟩

end SylverCoinage16
