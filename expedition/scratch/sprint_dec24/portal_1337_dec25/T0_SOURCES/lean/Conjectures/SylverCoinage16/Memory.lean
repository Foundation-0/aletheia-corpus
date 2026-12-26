import Conjectures.SylverCoinage16.OddGame
import Mathlib.Data.Fintype.Prod

/-!
# Finite memory does not rescue a hundred-round strategy at `⟨16⟩`

A responder with finitely many memory states answers the input `x` in state `i` by `f i x`
and moves to the state `τ i x`.
-/

namespace SylverCoinage16

variable {σ : Type*} (f : σ → ℕ → ℕ) (τ : σ → ℕ → σ) (L : ℕ)

/-- Starting in state `i` at `S`, the responder can answer every safe input above `L` for `k`
rounds, and every position it leaves is a P-position. -/
def Survives : ℕ → σ → AddSubmonoid ℕ → Prop
  | 0, _, S => IsP S
  | k + 1, i, S => IsP S ∧ ∀ x, L < x → Safe S x →
      Safe (adj S x) (f i x) ∧ Survives k (τ i x) (adj (adj S x) (f i x))

theorem Survives.isP {k : ℕ} {i : σ} {S : AddSubmonoid ℕ} (h : Survives f τ L k i S) : IsP S := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- The opening position. -/
abbrev opening : AddSubmonoid ℕ := AddSubmonoid.closure {16}

variable (i0 : σ)

/-- The state and position after `n` rounds of play from the opening. -/
inductive Reach : ℕ → σ → AddSubmonoid ℕ → Prop
  | init : Reach 0 i0 opening
  | step {n i S x} : Reach n i S → L < x → Safe S x →
      Reach (n + 1) (τ i x) (adj (adj S x) (f i x))

/-- The state `i` is available at `B` after `n` rounds: it is reached by histories whose extra
generators are arbitrarily large. -/
def Av (n : ℕ) (i : σ) (B : AddSubmonoid ℕ) : Prop :=
  ∀ m : ℕ, ∃ E : Set ℕ, (∀ e ∈ E, m < e) ∧ Reach f τ L i0 n i (B ⊔ AddSubmonoid.closure E)

theorem mem_sup_large {B : AddSubmonoid ℕ} {E : Set ℕ} {m a : ℕ} (hE : ∀ e ∈ E, m < e)
    (ha : a ≤ m) : a ∈ B ⊔ AddSubmonoid.closure E ↔ a ∈ B := by
  constructor
  · intro h
    obtain ⟨b, hb, c, hc, rfl⟩ := AddSubmonoid.mem_sup.1 h
    have : c = 0 ∨ m < c := by
      clear h ha
      induction hc using AddSubmonoid.closure_induction with
      | mem v hv => exact Or.inr (hE v hv)
      | zero => exact Or.inl rfl
      | add u v _ _ hu hv => omega
    rcases this with rfl | h'
    · simpa using hb
    · omega
  · intro h
    exact AddSubmonoid.mem_sup_left h

theorem safe_sup {B : AddSubmonoid ℕ} {E : Set ℕ} {m x : ℕ} (hE : ∀ e ∈ E, m < e) (hx : x ≤ m)
    (h : Safe B x) : Safe (B ⊔ AddSubmonoid.closure E) x :=
  ⟨h.1, fun c => h.2 ((mem_sup_large hE hx).1 c)⟩

theorem adj_sup (B T : AddSubmonoid ℕ) (x : ℕ) : adj (B ⊔ T) x = adj B x ⊔ T := by
  unfold adj
  exact sup_right_comm _ _ _

theorem mem_of_gcd (S : AddSubmonoid ℕ) (s : Set ℕ) (hs : s ⊆ S) {d : ℕ}
    (hd : Nat.setGcd s = d) : ∃ c, ∀ a, c ≤ a → d ∣ a → a ∈ S := by
  obtain ⟨c, hc⟩ := Nat.exists_mem_closure_of_ge s
  refine ⟨c, fun a ha hda => ?_⟩
  exact (AddSubmonoid.closure_le.2 hs) (hc a ha (hd ▸ hda))

theorem setGcd_pair_dvd (a b : ℕ) : Nat.setGcd {a, b} ∣ Nat.gcd a b :=
  Nat.dvd_gcd (Nat.setGcd_dvd_of_mem (Set.mem_insert _ _))
    (Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem _ rfl))

/-- An odd member together with `16` gives all large integers. -/
theorem large_of_odd {S : AddSubmonoid ℕ} (h16 : 16 ∈ S) {e : ℕ} (he : e ∈ S) (ho : Odd e) :
    ∃ c, ∀ a, c ≤ a → a ∈ S := by
  have co : Nat.Coprime 16 e := by
    have : Nat.Coprime (2 ^ 4) e := Nat.Coprime.pow_left 4 (Nat.coprime_two_left.2 ho)
    simpa using this
  have g : Nat.setGcd {16, e} = 1 :=
    Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ setGcd_pair_dvd 16 e)
  obtain ⟨c, hc⟩ := mem_of_gcd S {16, e} (by
    rintro v (rfl | rfl)
    exacts [h16, he]) g
  exact ⟨c, fun a ha => hc a ha (one_dvd _)⟩

/-- Twice an odd member together with `16` gives all large even integers. -/
theorem large_of_two_odd {S : AddSubmonoid ℕ} (h16 : 16 ∈ S) {q : ℕ} (hq : 2 * q ∈ S)
    (ho : Odd q) : ∃ c, ∀ a, c ≤ a → a % 2 = 0 → a ∈ S := by
  have co : Nat.Coprime 8 q := by
    have : Nat.Coprime (2 ^ 3) q := Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 ho)
    simpa using this
  have g : Nat.setGcd {16, 2 * q} = 2 := by
    refine Nat.dvd_antisymm ?_ ?_
    · have e : Nat.gcd (2 * 8) (2 * q) = 2 := by
        rw [Nat.gcd_mul_left, co.gcd_eq_one]
      have d := setGcd_pair_dvd (2 * 8) (2 * q)
      rw [e] at d
      simpa using d
    · apply Nat.dvd_setGcd_iff.2
      rintro v (rfl | rfl)
      · exact ⟨8, rfl⟩
      · exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := mem_of_gcd S {16, 2 * q} (by
    rintro v (rfl | rfl)
    exacts [h16, hq]) g
  exact ⟨c, fun a ha h => hc a ha (Nat.dvd_of_mod_eq_zero h)⟩

section

variable {f τ L i0}
variable (hW : Survives f τ L 100 i0 opening)

include hW in
theorem survives_of_reach {n : ℕ} {i : σ} {S : AddSubmonoid ℕ} (h : Reach f τ L i0 n i S) :
    n ≤ 100 → Survives f τ L (100 - n) i S := by
  induction h with
  | init => exact fun _ => hW
  | @step n i S x _ hx hs ih =>
    intro hn
    have h := ih (by omega)
    rw [show 100 - n = (100 - (n + 1)) + 1 by omega] at h
    exact (h.2 x hx hs).2

theorem av_of_reach {n : ℕ} {i : σ} {B : AddSubmonoid ℕ} (h : Reach f τ L i0 n i B) :
    Av f τ L i0 n i B := by
  intro m
  refine ⟨∅, fun e he => absurd he (Set.notMem_empty _), ?_⟩
  rwa [AddSubmonoid.closure_empty, sup_bot_eq]

include hW

theorem av_isP {n : ℕ} {i : σ} {B : AddSubmonoid ℕ} (hn : n ≤ 100) (h : Av f τ L i0 n i B)
    (hB : ∃ c, ∀ a, c ≤ a → a ∈ B) : IsP B := by
  obtain ⟨c, hc⟩ := hB
  obtain ⟨E, hE, hr⟩ := h c
  have : B ⊔ AddSubmonoid.closure E = B :=
    sup_eq_left.2 (AddSubmonoid.closure_le.2 fun e he => hc e (hE e he).le)
  rw [this] at hr
  exact (survives_of_reach hW hr hn).isP

/-- One round from a history with large extra generators. -/
theorem round_at {n : ℕ} {i : σ} {S : AddSubmonoid ℕ} {x : ℕ} (hn : n < 100)
    (h : Reach f τ L i0 n i S) (hx : L < x) (hs : Safe S x) :
    Safe (adj S x) (f i x) ∧ IsP (adj (adj S x) (f i x)) := by
  have w := survives_of_reach hW h hn.le
  rw [show 100 - n = (100 - (n + 1)) + 1 by omega] at w
  exact ⟨(w.2 x hx hs).1, (w.2 x hx hs).2.isP⟩

/-- The reply is safe and does not absorb the input. -/
theorem av_safe {n : ℕ} {i : σ} {B : AddSubmonoid ℕ} {x : ℕ} (hn : n < 100)
    (h : Av f τ L i0 n i B) (hx : L < x) (hs : Safe B x) :
    Safe (adj B x) (f i x) ∧ x ∉ adj B (f i x) := by
  obtain ⟨E, hE, hr⟩ := h (max x (f i x))
  have sx := safe_sup hE (le_max_left _ _) hs
  obtain ⟨sy, hP⟩ := round_at hW hn hr hx sx
  have sy' : Safe (adj B x) (f i x) := by
    refine ⟨sy.1, fun c => sy.2 ?_⟩
    rw [adj_sup]
    exact AddSubmonoid.mem_sup_left c
  refine ⟨sy', fun c => ?_⟩
  have xmem : x ∈ adj (B ⊔ AddSubmonoid.closure E) (f i x) := by
    rw [adj_sup]
    exact AddSubmonoid.mem_sup_left c
  have e : adj (adj (B ⊔ AddSubmonoid.closure E) x) (f i x)
      = adj (B ⊔ AddSubmonoid.closure E) (f i x) := by
    rw [adj_comm, adj_eq_self xmem]
  rw [e] at hP
  have P0 : IsP (B ⊔ AddSubmonoid.closure E) := (survives_of_reach hW hr hn.le).isP
  exact not_isP_adj P0 ⟨sy.1, fun c' => sy.2 (mem_adj_of_mem c')⟩ hP

omit hW in
/-- The successor is available at the successor position. -/
theorem av_succ {n : ℕ} {i : σ} {B : AddSubmonoid ℕ} {x : ℕ}
    (h : Av f τ L i0 n i B) (hx : L < x) (hs : Safe B x) :
    Av f τ L i0 (n + 1) (τ i x) (adj (adj B x) (f i x)) := by
  intro m
  obtain ⟨E, hE, hr⟩ := h (max m x)
  refine ⟨E, fun e he => lt_of_le_of_lt (le_max_left _ _) (hE e he), ?_⟩
  have st := Reach.step hr hx (safe_sup hE (le_max_right _ _) hs)
  rwa [adj_sup, adj_sup] at st

/-- Only finitely many inputs receive a bounded reply. -/
theorem finite_replies {n : ℕ} {i : σ} {B : AddSubmonoid ℕ} (h16 : 16 ∈ B) (hn : n < 100)
    (h : Av f τ L i0 n i B) (y : ℕ) : {x | L < x ∧ Safe B x ∧ f i x = y}.Finite := by
  have inj : Set.InjOn (fun x : ℕ => (x : ZMod 16)) {x | L < x ∧ Safe B x ∧ f i x = y} := by
    intro x hx x' hx' e
    by_contra ne
    wlog lt : x < x' generalizing x x'
    · exact this hx' hx e.symm (Ne.symm ne) (by omega)
    have h16' : x ≡ x' [MOD 16] := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' lt.le).1 h16'
    have x'mem : x' ∈ adj B x := mem_adj.2 ⟨k • 16, nsmul_mem h16 k, 1, by
      rw [smul_eq_mul, one_mul]; omega⟩
    have xy : x ∉ adj B y := hx.2.2 ▸ (av_safe hW hn h hx.1 hx.2.1).2
    obtain ⟨E, hE, hr⟩ := h (max x' y)
    have le' : x' ≤ max x' y := le_max_left _ _
    have P1 := (round_at hW hn hr hx'.1 (safe_sup hE le' hx'.2.1)).2
    have P2 := (round_at hW hn hr hx.1 (safe_sup hE (lt.le.trans le') hx.2.1)).2
    rw [hx'.2.2] at P1
    rw [hx.2.2] at P2
    have safe : Safe (adj (adj (B ⊔ AddSubmonoid.closure E) x') y) x := by
      refine ⟨hx.2.1.1, fun c => ?_⟩
      rw [adj_sup, adj_sup, mem_sup_large hE (lt.le.trans le'), adj_comm] at c
      exact xy ((mem_sup_large (B := adj B y) (E := {x'}) (m := x) (by simpa using lt)
        le_rfl).1 c)
    refine not_isP_adj P1 safe ?_
    have e' : adj (adj (adj (B ⊔ AddSubmonoid.closure E) x') y) x
        = adj (adj (B ⊔ AddSubmonoid.closure E) x) y := by
      have m' : x' ∈ adj (adj (B ⊔ AddSubmonoid.closure E) x) y := by
        rw [adj_sup, adj_sup]
        exact AddSubmonoid.mem_sup_left (mem_adj_of_mem x'mem)
      rw [adj_comm _ y x, adj_comm _ x' x, adj_comm _ x' y, adj_eq_self m']
    rwa [e']
  refine Set.Finite.of_finite_image (Set.toFinite _) inj

/-- Uniformly over states and rounds, large safe inputs receive large replies and lead to states
which are again available at the same position. -/
theorem cutoff [Finite σ] {B : AddSubmonoid ℕ} (h16 : 16 ∈ B) (m : ℕ) :
    ∃ X, ∀ x, X ≤ x → Safe B x → ∀ n < 100, ∀ i, Av f τ L i0 n i B →
      m < f i x ∧ Av f τ L i0 (n + 1) (τ i x) B := by
  -- a bound witnessing unavailability
  have bad : ∀ p : σ × Fin 101, ∃ b : ℕ,
      (∃ E : Set ℕ, (∀ e ∈ E, b < e) ∧ Reach f τ L i0 p.2 p.1 (B ⊔ AddSubmonoid.closure E)) →
        Av f τ L i0 p.2 p.1 B := by
    intro p
    by_cases h : Av f τ L i0 p.2 p.1 B
    · exact ⟨0, fun _ => h⟩
    · unfold Av at h
      obtain ⟨b, hb⟩ := not_forall.1 h
      exact ⟨b, fun c => absurd c hb⟩
  choose b hb using bad
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  set m' := max m M with hm'
  have fin : (⋃ p : σ × Fin 100, ⋃ y ∈ Set.Iic m',
      {x | Av f τ L i0 p.2 p.1 B ∧ L < x ∧ Safe B x ∧ f p.1 x = y}).Finite := by
    refine Set.finite_iUnion fun p => (Set.finite_Iic _).biUnion fun y _ => ?_
    by_cases h : Av f τ L i0 p.2 p.1 B
    · exact (finite_replies hW h16 p.2.2 h y).subset fun x hx => hx.2
    · exact Set.finite_empty.subset fun x hx => h hx.1
  obtain ⟨X, hX⟩ := fin.bddAbove
  refine ⟨max (max (X + 1) (L + 1)) (m' + 1), fun x hx hs n hn i hav => ?_⟩
  have xL : L < x := by omega
  have big : m' < f i x := by
    by_contra c
    have : x ≤ X := by
      apply hX
      simp only [Set.mem_iUnion]
      exact ⟨(i, ⟨n, hn⟩), f i x, Set.mem_Iic.2 (by omega), hav, xL, hs, rfl⟩
    omega
  refine ⟨lt_of_le_of_lt (le_max_left _ _) big, ?_⟩
  set j := τ i x with hj
  have bM : b (j, ⟨n + 1, by omega⟩) ≤ M := hM ⟨_, rfl⟩
  refine hb (j, ⟨n + 1, by omega⟩) ?_
  set bb := b (j, ⟨n + 1, by omega⟩) with hbb
  obtain ⟨E, hE, hr⟩ := hav (max x bb)
  have st := Reach.step hr xL (safe_sup hE (le_max_left _ _) hs)
  refine ⟨insert x (insert (f i x) E), ?_, ?_⟩
  · have bm : bb ≤ m' := bM.trans (le_max_right _ _)
    rintro e (rfl | rfl | he)
    · omega
    · omega
    · exact lt_of_le_of_lt (le_max_right _ _) (hE e he)
  · have e : adj (adj (B ⊔ AddSubmonoid.closure E) x) (f i x)
        = B ⊔ AddSubmonoid.closure (insert x (insert (f i x) E)) := by
      unfold adj
      rw [Set.insert_eq, Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.closure_union]
      ac_rfl
    rw [e] at st
    exact st

end

end SylverCoinage16
