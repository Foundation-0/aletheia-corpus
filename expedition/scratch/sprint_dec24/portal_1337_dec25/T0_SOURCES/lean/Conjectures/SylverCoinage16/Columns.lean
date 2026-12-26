import Conjectures.SylverCoinage16.Multiples

/-!
# Two rounds at two generators force `⟨2, b⟩` after scaling by the gcd
-/

namespace SylverCoinage16

open Filter Finset

/-- The semigroup `⟨a, b⟩`. -/
abbrev K (a b : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure {a, b}

theorem mem_scaled {g a b w : ℕ} :
    w ∈ AddSubmonoid.closure ({g * a, g * b} : Set ℕ) ↔ ∃ k ∈ K a b, w = g * k := by
  rw [mem_pair]
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨p * a + q * b, mem_pair.2 ⟨p, q, rfl⟩, by rw [h]; ring⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨p, q, e⟩ := mem_pair.1 hk
    exact ⟨p, q, by rw [h, e]; ring⟩

section
variable {a b : ℕ}

theorem rep_unique (hab : Nat.Coprime a b) {p p' m m' : ℤ} (h0 : 0 ≤ p) (h1 : p < a)
    (h0' : 0 ≤ p') (h1' : p' < a) (h : p * b + m * a = p' * b + m' * a) : p = p' ∧ m = m' := by
  have hco : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 hab
  have hd : (a : ℤ) ∣ (p - p') * b := ⟨m' - m, by linear_combination h⟩
  have hd' := hco.dvd_of_dvd_mul_right hd
  have : p - p' = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd' ?_
    rw [abs_lt]; omega
  have hp : p = p' := by omega
  subst hp
  have ha : (a : ℤ) ≠ 0 := by omega
  exact ⟨rfl, mul_right_cancel₀ ha (by linear_combination h)⟩

theorem mem_K_iff (hab : Nat.Coprime a b) {p m : ℤ} {z : ℕ} (h0 : 0 ≤ p) (h1 : p < a)
    (h : (z : ℤ) = p * b + m * a) : z ∈ K a b ↔ 0 ≤ m := by
  have ha : 0 < a := by omega
  rw [K, mem_pair]
  constructor
  · rintro ⟨x, y, e⟩
    have hy := Nat.mod_add_div y a
    have e' : (z : ℤ) = ((y % a : ℕ) : ℤ) * b + ((x : ℤ) + (y / a : ℕ) * b) * a := by
      rw [e]
      conv_lhs => rw [← hy]
      push_cast; ring
    have := rep_unique hab h0 h1 (by positivity) (by exact_mod_cast Nat.mod_lt y ha)
      (h.symm.trans e')
    rw [this.2]; positivity
  · intro hm
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨m, p, by exact_mod_cast (h.trans (add_comm _ _))⟩

/-- `d = i b - j a` in the standard range of gaps. -/
def Rep (a b : ℕ) (d : ℤ) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i < a ∧ 1 ≤ j ∧ j < b ∧ d = i * b - j * a

theorem exists_Rep_pos (hab : Nat.Coprime a b) (ha : 2 ≤ a) {d : ℕ} (hd : d ∉ K a b) :
    ∃ i j, Rep a b d i j := by
  obtain ⟨p, m, h0, h1, h⟩ := exists_rep hab (by omega : 0 < a) (d : ℤ)
  have hm : m < 0 := by
    by_contra c
    exact hd ((mem_K_iff hab h0 h1 h).2 (by omega))
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -m by omega)
  have hm' : m = -(j : ℤ) := by omega
  subst hm'
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd (zero_mem _)
  have hi : i ≠ 0 := by
    rintro rfl
    have : (0 : ℤ) ≤ (j : ℤ) * a := by positivity
    have e : (d : ℤ) = -((j : ℤ) * a) := by rw [h]; push_cast; ring
    omega
  have hia : i < a := by exact_mod_cast h1
  refine ⟨i, j, by omega, hia, by omega, ?_, by rw [h]; ring⟩
  by_contra c
  have h2 : (b : ℤ) * a ≤ (j : ℤ) * a := by
    exact_mod_cast Nat.mul_le_mul_right a (show b ≤ j by omega)
  have h3 : (i : ℤ) * b ≤ (a : ℤ) * b := by
    exact_mod_cast Nat.mul_le_mul_right b (show i ≤ a by omega)
  have h4 : (b : ℤ) * a = a * b := by ring
  have h5 : -(j : ℤ) * a = -((j : ℤ) * a) := by ring
  omega

theorem rep_neg {d : ℤ} {i j : ℕ} (h : Rep a b d i j) : Rep a b (-d) (a - i) (b - j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [h5, Nat.cast_sub h2.le, Nat.cast_sub h4.le]; ring

/-- The gaps of `⟨a, b⟩` which are translates by `d` of elements. -/
theorem card_shift_gaps (hab : Nat.Coprime a b) {d i j : ℕ} (h : Rep a b d i j)
    (G : Finset ℕ) (hG : ∀ z, z ∈ G ↔ z ∉ K a b) [DecidablePred fun z => ∃ k ∈ K a b, z = d + k] :
    (G.filter fun z => ∃ k ∈ K a b, z = d + k).card = (a - i) * j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have : (range (a - i) ×ˢ range j).card = (a - i) * j := by
    rw [card_product, card_range, card_range]
  rw [← this]
  symm
  -- the gap with coordinates `(β, α)`
  have val : ∀ β α, β < a - i → α < j →
      ((d + α * a + β * b : ℕ) : ℤ) = ((i + β : ℕ) : ℤ) * b + (-((j - α : ℕ) : ℤ)) * a := by
    intro β α _ hα
    push_cast [Nat.cast_sub hα.le]
    rw [h5]; ring
  refine card_bij (fun p _ => d + p.2 * a + p.1 * b) ?_ ?_ ?_
  · rintro ⟨β, α⟩ hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_filter, hG]
    refine ⟨fun c => ?_, α * a + β * b, mem_pair.2 ⟨α, β, rfl⟩, by ring⟩
    have := (mem_K_iff hab (by positivity) (by exact_mod_cast (show i + β < a by omega))
      (val β α hp.1 hp.2)).1 c
    have : (0 : ℤ) < ((j - α : ℕ) : ℤ) := by exact_mod_cast (show 0 < j - α by omega)
    omega
  · rintro ⟨β, α⟩ hp ⟨β', α'⟩ hp' e
    rw [mem_product, mem_range, mem_range] at hp hp'
    have e' := congrArg (fun n : ℕ => (n : ℤ)) e
    simp only at e'
    rw [val β α hp.1 hp.2, val β' α' hp'.1 hp'.2] at e'
    obtain ⟨u1, u2⟩ := rep_unique hab (by positivity)
      (by exact_mod_cast (show i + β < a by omega)) (by positivity)
      (by exact_mod_cast (show i + β' < a by omega)) e'
    have : β = β' := by omega
    have : α = α' := by
      have : j - α = j - α' := by omega
      omega
    subst_vars
    rfl
  · intro z hz
    rw [mem_filter, hG] at hz
    obtain ⟨hzK, k, hk, hzk⟩ := hz
    obtain ⟨x, y, e⟩ := mem_pair.1 hk
    have hy := Nat.mod_add_div y a
    set β := y % a with hβ
    set α := x + y / a * b with hα
    have ek : k = α * a + β * b := by
      rw [e]
      conv_lhs => rw [← hy]
      rw [hα]; ring
    have hβa : β < a := Nat.mod_lt y (by omega)
    have ez : (z : ℤ) = ((i + β : ℕ) : ℤ) * b + ((α : ℤ) - j) * a := by
      rw [hzk, ek]; push_cast; rw [h5]; ring
    have hβi : β < a - i := by
      by_contra c
      have ez' : (z : ℤ) = ((i + β - a : ℕ) : ℤ) * b + ((α : ℤ) - j + b) * a := by
        rw [ez, Nat.cast_sub (show a ≤ i + β by omega)]; push_cast; ring
      have := (mem_K_iff hab (by positivity)
        (by exact_mod_cast (show i + β - a < a by omega)) ez').not.1 hzK
      have : (j : ℤ) < b := by exact_mod_cast h4
      have : (0 : ℤ) ≤ α := by positivity
      omega
    have hαj : α < j := by
      have := (mem_K_iff hab (by positivity)
        (by exact_mod_cast (show i + β < a by omega)) ez).not.1 hzK
      omega
    refine ⟨(β, α), by rw [mem_product, mem_range, mem_range]; exact ⟨hβi, hαj⟩, ?_⟩
    simp only
    rw [hzk, ek]; ring

theorem large_mem_K (hab : Nat.Coprime a b) (ha : 2 ≤ a) {z : ℕ} (hz : a * b ≤ z) : z ∈ K a b := by
  by_contra c
  obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := exists_Rep_pos hab ha c
  have e1 : (i : ℤ) * b ≤ (a : ℤ) * b := by
    exact_mod_cast Nat.mul_le_mul_right b h2.le
  have e2 : (a : ℤ) * b ≤ (z : ℤ) := by exact_mod_cast hz
  have e3 : (0 : ℤ) < (j : ℤ) * a := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < j) (by omega : 0 < a)
  omega

end

theorem gg_scaled {g a b : ℕ} (hab : Nat.Coprime a b) :
    gg (AddSubmonoid.closure ({g * a, g * b} : Set ℕ)) = g := by
  apply Nat.dvd_antisymm
  · have h1 : gg (AddSubmonoid.closure ({g * a, g * b} : Set ℕ)) ∣ g * a :=
      gg_dvd (AddSubmonoid.subset_closure (by simp))
    have h2 : gg (AddSubmonoid.closure ({g * a, g * b} : Set ℕ)) ∣ g * b :=
      gg_dvd (AddSubmonoid.subset_closure (by simp))
    have := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_left, hab.gcd_eq_one, mul_one] at this
  · refine Nat.dvd_setGcd_iff.2 fun w hw => ?_
    obtain ⟨k, _, rfl⟩ := mem_scaled.1 hw
    exact Nat.dvd_mul_right _ _

theorem mm_scaled {g a b : ℕ} (hg : 0 < g) (ha : 0 < a) (hab : a < b) :
    mm (AddSubmonoid.closure ({g * a, g * b} : Set ℕ)) = g * a := by
  have h1 : g * a ∈ AddSubmonoid.closure ({g * a, g * b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h0 : 0 < g * a := Nat.mul_pos hg ha
  refine le_antisymm (mm_le h1 h0) ?_
  obtain ⟨hm, hm0⟩ := mm_spec ⟨_, h1, h0⟩
  obtain ⟨x, y, e⟩ := mem_pair.1 hm
  have : g * a ≤ g * b := Nat.mul_le_mul_left _ hab.le
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · omega
    have : g * b ≤ y * (g * b) := Nat.le_mul_of_pos_left _ hy
    omega
  · have : g * a ≤ x * (g * a) := Nat.le_mul_of_pos_left _ hx
    omega

/-- A pairing for `g⟨a, b⟩` with `g` and `a` even and `a < b` forces `a = 2`. -/
theorem columns {g a b : ℕ} (hg : 0 < g) (hge : Even g) (hae : Even a) (ha : 2 ≤ a) (_hlt : a < b)
    (hab : Nat.Coprime a b)
    (P : Pairing (AddSubmonoid.closure ({g * a, g * b} : Set ℕ))) : a = 2 := by
  classical
  by_contra ha2
  have ha4 : 4 ≤ a := by
    obtain ⟨r, hr⟩ := hae
    omega
  set S := AddSubmonoid.closure ({g * a, g * b} : Set ℕ) with hSdef
  have hbo : b % 2 = 1 := by
    by_contra c
    have h2a : 2 ∣ a := even_iff_two_dvd.1 hae
    have := Nat.dvd_gcd h2a (show 2 ∣ b by omega)
    rw [hab.gcd_eq_one] at this
    omega
  have hae' : a % 2 = 0 := Nat.even_iff.1 hae
  have hS : ∃ s ∈ S, 0 < s :=
    ⟨g * a, AddSubmonoid.subset_closure (by simp), Nat.mul_pos hg (by omega)⟩
  have hgg : gg S = g := gg_scaled hab
  obtain ⟨T⟩ := tau_nonempty P hS
  obtain ⟨ht0, htfix⟩ := half_fixed hS T (hgg ▸ hge)
  set q := g / 2 with hq
  have hgq : g = 2 * q := by
    obtain ⟨r, hr⟩ := hge
    omega
  have hq0 : 0 < q := by omega
  have ht : ((gg S / 2 : ℕ) : ZMod (gg S)) = (q : ZMod (gg S)) := by rw [hgg]
  rw [ht] at ht0 htfix
  have castt : ∀ n, ((g * n + q : ℕ) : ZMod (gg S)) = (q : ZMod (gg S)) := by
    intro n
    have : (g : ZMod (gg S)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by rw [hgg])
    rw [Nat.cast_add, Nat.cast_mul, this, zero_mul, zero_add]
  have cast_mod : ∀ y : ℕ, (y : ZMod (gg S)) = (q : ZMod (gg S)) → y = g * (y / g) + q := by
    intro y hy
    rw [ZMod.natCast_eq_natCast_iff, hgg] at hy
    have h1 : y % g = q := by
      rw [hy, Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [← Nat.div_add_mod y g, h1]
  obtain ⟨B, hB⟩ := bounded P hS
  set p : ℕ → ℕ := fun n => P.π (g * n + q) / g with hp
  have facts : ∀ᶠ n : ℕ in atTop, P.Dom (g * n + q) ∧ P.π (g * n + q) = g * p n + q ∧
      p (p n) = n ∧ p n ≤ n + B ∧ n ≤ p n + B := by
    have prog : Tendsto (fun n => g * n + q) atTop atTop :=
      tendsto_atTop_mono (fun n => by
        have : n ≤ g * n := Nat.le_mul_of_pos_left n hg
        show n ≤ g * n + q
        omega) tendsto_id
    filter_upwards [prog.eventually ((large_dom P).and T.ev)] with n hn
    have h0 : ((g * n + q : ℕ) : ZMod (gg S)) ≠ 0 := by rw [castt]; exact ht0
    have hD := hn.1 h0
    have hπ : (P.π (g * n + q) : ZMod (gg S)) = (q : ZMod (gg S)) := by
      rw [hn.2 h0, castt, htfix]
    have e : P.π (g * n + q) = g * p n + q := cast_mod _ hπ
    have inv : P.π (g * p n + q) = g * n + q := by rw [← e, P.invol _ hD]
    have pp : p (p n) = n := by
      show P.π (g * p n + q) / g = n
      rw [inv, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega), add_zero]
    have le1 := hB _ (P.dom _ hD)
    rw [P.invol _ hD] at le1
    have le2 := hB _ hD
    rw [e] at le1 le2
    refine ⟨hD, e, pp, ?_, ?_⟩
    · by_contra c
      have : g * (n + B + 1) ≤ g * p n := Nat.mul_le_mul_left _ (by omega)
      have : B ≤ g * B := Nat.le_mul_of_pos_left B hg
      rw [mul_add, mul_add, mul_one] at *
      omega
    · by_contra c
      have : g * (p n + B + 1) ≤ g * n := Nat.mul_le_mul_left _ (by omega)
      have : B ≤ g * B := Nat.le_mul_of_pos_left B hg
      rw [mul_add, mul_add, mul_one] at *
      omega
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 facts
  -- the translates of `⟨a, b⟩` by a pair form a union of pairs
  set W : ℕ → ℕ → Prop := fun u w => ∃ k ∈ K a b, w = u + k ∨ w = p u + k with hW
  have closed : ∀ᶠ u : ℕ in atTop, ∀ w, N0 ≤ w → N0 ≤ p w → W u w → W u (p w) := by
    filter_upwards [eventually_ge_atTop (N0 + a * b + 8 * B + 8)] with u hu w hw _ hWw
    obtain ⟨hDu, hu1, hu2, hu3, hu4⟩ := hN0 u (by omega)
    obtain ⟨hDw, hw1, _, _, hw4⟩ := hN0 w hw
    by_cases hbig : u + a * b + 2 * B ≤ w
    · refine ⟨p w - u, large_mem_K hab ha (by omega), Or.inl (by omega)⟩
    have hDv : P.Dom (g * p u + q) := hu1 ▸ P.dom _ hDu
    have hwM : g * w + q ∈ adj (adj S (g * u + q)) (P.π (g * u + q)) := by
      rw [hu1]
      obtain ⟨k, hk, h | h⟩ := hWw
      · refine mem_adj2.2 ⟨g * k, mem_scaled.2 ⟨k, hk, rfl⟩, 1, 0, ?_⟩
        rw [h]; ring
      · refine mem_adj2.2 ⟨g * k, mem_scaled.2 ⟨k, hk, rfl⟩, 0, 1, ?_⟩
        rw [h]; ring
    have h := P.whole _ _ hDu hDw hwM
    rw [hw1, hu1] at h
    obtain ⟨s, hs, i, j, hij⟩ := mem_adj2.1 h
    obtain ⟨k, hk, rfl⟩ := mem_scaled.1 hs
    have hpw := (hN0 w hw).2.2.2.1
    have hij1 : i + j < 2 := by
      by_contra c
      have m1 : g * (u - B) ≤ g * u + q := by
        have : g * (u - B) ≤ g * u := Nat.mul_le_mul_left _ (by omega)
        omega
      have m2 : g * (u - B) ≤ g * p u + q := by
        have : g * (u - B) ≤ g * p u := Nat.mul_le_mul_left _ (by omega)
        omega
      have l1 := Nat.mul_le_mul_left i m1
      have l2 := Nat.mul_le_mul_left j m2
      have l3 : 2 * (g * (u - B)) ≤ (i + j) * (g * (u - B)) := Nat.mul_le_mul_right _ (by omega)
      have l4 : (i + j) * (g * (u - B)) = i * (g * (u - B)) + j * (g * (u - B)) := by ring
      have l5 : g * (p w + 1) < g * (2 * (u - B)) := Nat.mul_lt_mul_of_pos_left (by omega) hg
      have l6 : g * (2 * (u - B)) = 2 * (g * (u - B)) := by ring
      have l7 : g * (p w + 1) = g * p w + g := by ring
      omega
    have h0 : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      have : P.π (g * w + q) ∈ S := by
        rw [hw1, hij]; simpa using hs
      exact P.notMem _ (P.dom _ hDw) this
    refine ⟨k, hk, ?_⟩
    rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have : g * p w = g * (u + k) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hg this
    · right
      have : g * p w = g * (p u + k) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hg this
  -- independence of a pair
  have notK : ∀ u, N0 ≤ u → ∀ k ∈ K a b, p u ≠ u + k := by
    intro u hu k hk e
    obtain ⟨hDu, hu1, _⟩ := hN0 u hu
    refine P.indep _ hDu ?_
    rw [hu1, e, show g * (u + k) + q = g * k + (g * u + q) by ring]
    exact (adj S _).add_mem (mem_adj_of_mem (mem_scaled.2 ⟨k, hk, rfl⟩)) (self_mem_adj S _)
  have rep : ∀ u, N0 + B ≤ u → ∃ i j, Rep a b ((p u : ℤ) - u) i j := by
    intro u hu
    obtain ⟨_, _, h2, h3, h4⟩ := hN0 u (by omega)
    have hpu : N0 ≤ p u := by omega
    rcases lt_trichotomy (p u) u with h | h | h
    · have hd : u - p u ∉ K a b := fun c => notK (p u) hpu _ c (by omega)
      obtain ⟨i, j, hr⟩ := exists_Rep_pos hab ha hd
      refine ⟨_, _, (show (p u : ℤ) - u = -((u - p u : ℕ) : ℤ) by omega) ▸ rep_neg hr⟩
    · exact absurd h (by simpa using notK u (by omega) 0 (zero_mem _))
    · have hd : p u - u ∉ K a b := fun c => notK u (by omega) _ c (by omega)
      obtain ⟨i, j, hr⟩ := exists_Rep_pos hab ha hd
      exact ⟨i, j, (show (p u : ℤ) - u = ((p u - u : ℕ) : ℤ) by omega) ▸ hr⟩
  -- the parity of a pair, by counting the complement of the union of its translates
  set G := (range (a * b)).filter (fun z => z ∉ K a b) with hG
  have memG : ∀ z, z ∈ G ↔ z ∉ K a b := by
    intro z
    rw [hG, mem_filter, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra c
    exact h (large_mem_K hab ha (by omega))
  set E := (Ico N0 (N0 + B)).filter (fun n => p n < N0) with hE
  set c := (N0 + E.card + G.card) % 2 with hc
  have parity : ∀ᶠ u : ℕ in atTop, ∀ i j, u < p u → Rep a b ((p u : ℤ) - u) i j →
      u % 2 = (c + i * j) % 2 := by
    filter_upwards [closed, eventually_ge_atTop (N0 + a * b + 2 * B + 1)] with u hcl hu i j hlt' hr
    obtain ⟨_, _, hu2, hu3, _⟩ := hN0 u (by omega)
    set d := p u - u with hd
    have hr' : Rep a b d i j := by
      have : (d : ℤ) = (p u : ℤ) - u := by omega
      rw [this]; exact hr
    set Z := (Ico N0 (u + a * b)).filter (fun w => ¬ W u w) with hZ
    have memZ : ∀ w, w ∈ Z ↔ N0 ≤ w ∧ ¬ W u w := by
      intro w
      rw [hZ, mem_filter, mem_Ico]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      by_contra c'
      exact h.2 ⟨w - u, large_mem_K hab ha (by omega), Or.inl (by omega)⟩
    have Wsplit : ∀ z, W u (u + z) ↔ z ∈ K a b ∨ ∃ k ∈ K a b, z = d + k := by
      intro z
      constructor
      · rintro ⟨k, hk, h | h⟩
        · exact Or.inl ((show z = k by omega) ▸ hk)
        · exact Or.inr ⟨k, hk, by omega⟩
      · rintro (h | ⟨k, hk, h⟩)
        · exact ⟨z, h, Or.inl rfl⟩
        · exact ⟨k, hk, Or.inr (by omega)⟩
    have Zeq : Z = Ico N0 u ∪
        (G \ (G.filter fun z => ∃ k ∈ K a b, z = d + k)).image (u + ·) := by
      ext w
      rw [memZ, mem_union, mem_Ico, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hwu : w < u
        · exact Or.inl ⟨h1, hwu⟩
        refine Or.inr ⟨w - u, ?_, by omega⟩
        have e : w = u + (w - u) := by omega
        rw [e, Wsplit, not_or] at h2
        rw [Finset.mem_sdiff, memG, mem_filter, memG]
        exact ⟨h2.1, fun h => h2.2 h.2⟩
      · rintro (⟨h1, h2⟩ | ⟨z, hz, rfl⟩)
        · refine ⟨h1, ?_⟩
          rintro ⟨k, _, h | h⟩ <;> omega
        · rw [Finset.mem_sdiff, memG, mem_filter, memG] at hz
          refine ⟨by omega, ?_⟩
          rw [Wsplit, not_or]
          exact ⟨hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩
    have cardZ : Z.card + (a - i) * j = (u - N0) + G.card := by
      rw [Zeq, card_union_of_disjoint, Nat.card_Ico,
        card_image_of_injective _ (add_right_injective u),
        ← card_shift_gaps hab hr' G memG, add_assoc,
        card_sdiff_add_card_eq_card (filter_subset _ _)]
      rw [disjoint_left]
      intro w h1 h2
      obtain ⟨z, _, rfl⟩ := mem_image.1 h2
      rw [mem_Ico] at h1
      omega
    have hEZ : E ⊆ Z := by
      intro n hn
      rw [hE, mem_filter, mem_Ico] at hn
      rw [memZ]
      refine ⟨hn.1.1, ?_⟩
      rintro ⟨k, _, h | h⟩ <;> omega
    have even : Even (Z \ E).card := by
      have inv : ∀ w ∈ Z \ E, p w ∈ Z \ E ∧ p w ≠ w ∧ p (p w) = w := by
        intro w hw
        rw [Finset.mem_sdiff, memZ] at hw
        obtain ⟨⟨hw0, hwW⟩, hwE⟩ := hw
        obtain ⟨_, _, hw2, _, hw4⟩ := hN0 w hw0
        have hpw : N0 ≤ p w := by
          by_contra c'
          apply hwE
          rw [hE, mem_filter, mem_Ico]
          exact ⟨⟨hw0, by omega⟩, by omega⟩
        refine ⟨?_, by simpa using notK w hw0 0 (zero_mem _), hw2⟩
        rw [Finset.mem_sdiff, memZ]
        refine ⟨⟨hpw, fun h => hwW ?_⟩, fun h => ?_⟩
        · have := hcl (p w) hpw (by rw [hw2]; exact hw0) h
          rwa [hw2] at this
        · rw [hE, mem_filter] at h
          omega
      exact even_card_of_involution _ p (fun w hw => (inv w hw).1) (fun w hw => (inv w hw).2.1)
        (fun w hw => (inv w hw).2.2)
    have hcard := card_sdiff_add_card_eq_card hEZ
    have hk : ((a - i) * j) % 2 = (i * j) % 2 := by
      have : (a - i) % 2 = i % 2 := by
        have := hr'.2.1
        omega
      rw [Nat.mul_mod, this, ← Nat.mul_mod]
    have e2 := Nat.even_iff.1 even
    omega
  -- in the columns of parity `c` the difference has `i` odd and `j` even
  have orient : ∀ᶠ n : ℕ in atTop, n % 2 = c →
      ∃ i j, Rep a b ((p n : ℤ) - n) i j ∧ i % 2 = 1 ∧ j % 2 = 0 := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (parity.and (eventually_ge_atTop (N0 + B)))
    have hMB : N0 + B ≤ M := (hM M le_rfl).2
    -- the parity of the difference
    have dpar : ∀ (d : ℤ) i j, Rep a b d i j → d % 2 = (i : ℤ) % 2 := by
      intro d i j h
      have eb : (b : ℤ) % 2 = 1 := by omega
      have ea : (a : ℤ) % 2 = 0 := by omega
      rw [h.2.2.2.2, Int.sub_emod, Int.mul_emod, eb, Int.mul_emod (j : ℤ), ea]
      omega
    have mulpar : ∀ i j : ℕ, i % 2 = 0 ∨ j % 2 = 0 → (i * j) % 2 = 0 := by
      intro i j h
      rcases h with h | h <;> simp [Nat.mul_mod, h]
    have mulpar' : ∀ i j : ℕ, i % 2 = 1 → (i * j) % 2 = j % 2 := by
      intro i j h
      simp [Nat.mul_mod, h]
    -- equal parity can only happen in the columns of parity `c`
    have same : ∀ n, M + B ≤ n → p n % 2 = n % 2 → n % 2 = c := by
      intro n hn hpar
      obtain ⟨_, _, h2, h3, h4⟩ := hN0 n (by omega)
      obtain ⟨i, j, hr⟩ := rep n (by omega)
      have hi : i % 2 = 0 := by
        have := dpar _ i j hr
        omega
      have hne := notK n (by omega) 0 (zero_mem _)
      rw [add_zero] at hne
      have hc2 : c < 2 := Nat.mod_lt _ (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · have hr2 : Rep a b ((p (p n) : ℤ) - p n) (a - i) (b - j) := by
          rw [h2, show (n : ℤ) - p n = -((p n : ℤ) - n) by ring]
          exact rep_neg hr
        have := (hM (p n) (by omega)).1 _ _ (by rw [h2]; exact h) hr2
        have := mulpar (a - i) (b - j) (Or.inl (by have := hr.2.1; omega))
        omega
      · have := (hM n (by omega)).1 i j h hr
        have := mulpar i j (Or.inl hi)
        omega
    have fin : ∃ R, ∀ n, R ≤ n → n % 2 = c → p n % 2 ≠ n % 2 := by
      by_contra hcon
      push Not at hcon
      have many : ∀ k : ℕ, ∀ R, ∃ F : Finset ℕ, F.card = k ∧
          ∀ n ∈ F, R ≤ n ∧ n % 2 = c ∧ p n % 2 = n % 2 := by
        intro k
        induction k with
        | zero => exact fun R => ⟨∅, rfl, by simp⟩
        | succ k ih =>
          intro R
          obtain ⟨n, hn, h1, h2⟩ := hcon R
          obtain ⟨F, hF, h⟩ := ih (max R (n + 1))
          refine ⟨insert n F, ?_, ?_⟩
          · rw [card_insert_of_notMem (fun c' => by have := (h n c').1; omega), hF]
          · intro m hm
            rcases mem_insert.1 hm with rfl | hm
            · exact ⟨hn, h1, h2⟩
            · have := h m hm
              exact ⟨by omega, this.2⟩
      obtain ⟨F, hF, h⟩ := many (2 * B + 1) (M + 3 * B)
      have hc2 : c < 2 := Nat.mod_lt _ (by omega)
      set N := M + 3 * B
      set L := F.sup id + 1 with hL
      -- the integers of a given parity in an interval of even length
      have count : ∀ lo len e : ℕ, e < 2 →
          ((Ico lo (lo + 2 * len)).filter fun n => n % 2 = e).card = len := by
        intro lo len e he
        have : ((Ico lo (lo + 2 * len)).filter fun n => n % 2 = e)
            = (range len).image (fun k => lo + 2 * k + (e + lo) % 2) := by
          ext n
          rw [mem_filter, mem_Ico, mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨(n - lo) / 2, mem_range.2 (by omega), by omega⟩
          · rintro ⟨k, hk, rfl⟩
            rw [mem_range] at hk
            omega
        rw [this, card_image_of_injective, card_range]
        intro x y hxy
        simp only at hxy
        omega
      set X := (Ico N (N + 2 * L)).filter fun n => n % 2 = 1 - c with hX
      set Y := (Ico (N - 2 * B) (N - 2 * B + 2 * (L + 2 * B))).filter fun n => n % 2 = c with hY
      have cX : X.card = L := count N L (1 - c) (by omega)
      have cY : Y.card = L + 2 * B := count (N - 2 * B) (L + 2 * B) c hc2
      have FY : F ⊆ Y := by
        intro n hn
        have h1 := h n hn
        have h2 : n ≤ F.sup id := le_sup (f := id) hn
        rw [hY, mem_filter, mem_Ico]
        exact ⟨⟨by omega, by omega⟩, h1.2.1⟩
      have maps : X.image p ⊆ Y \ F := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
        rw [hX, mem_filter, mem_Ico] at hn
        obtain ⟨_, _, h2, h3, h4⟩ := hN0 n (by omega)
        have hodd : p n % 2 ≠ n % 2 := fun e => by
          have := same n (by omega) e
          omega
        rw [Finset.mem_sdiff, hY, mem_filter, mem_Ico]
        refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun hF' => ?_⟩
        have := (h _ hF').2.2
        rw [h2] at this
        exact hodd this.symm
      have inj : (X.image p).card = X.card := by
        refine card_image_of_injOn fun x hx y hy hxy => ?_
        rw [hX, coe_filter] at hx hy
        have h1 := (hN0 x (by have := (mem_Ico.1 hx.1).1; omega)).2.2.1
        have h2 := (hN0 y (by have := (mem_Ico.1 hy.1).1; omega)).2.2.1
        rw [← h1, ← h2, hxy]
      have h1 := card_le_card maps
      have h2 := card_sdiff_add_card_eq_card FY
      omega
    obtain ⟨R, hR⟩ := fin
    filter_upwards [eventually_ge_atTop (R + M + 2 * B)] with n hn hnc
    obtain ⟨_, _, h2, h3, h4⟩ := hN0 n (by omega)
    obtain ⟨i, j, hr⟩ := rep n (by omega)
    have hodd := hR n (by omega) hnc
    have hi : i % 2 = 1 := by
      have := dpar _ i j hr
      omega
    refine ⟨i, j, hr, hi, ?_⟩
    have hne := notK n (by omega) 0 (zero_mem _)
    rw [add_zero] at hne
    have hc2 : c < 2 := Nat.mod_lt _ (by omega)
    rcases lt_or_gt_of_ne hne with h | h
    · have hr2 : Rep a b ((p (p n) : ℤ) - p n) (a - i) (b - j) := by
        rw [h2, show (n : ℤ) - p n = -((p n : ℤ) - n) by ring]
        exact rep_neg hr
      have := (hM (p n) (by omega)).1 _ _ (by rw [h2]; exact h) hr2
      have := mulpar' (a - i) (b - j) (by have := hr.2.1; omega)
      have := hr.2.2.2.1
      omega
    · have := (hM n (by omega)).1 i j h hr
      have := mulpar' i j hi
      omega
  -- the coefficients are eventually constant along each column
  have mono : ∀ᶠ n : ℕ in atTop, n % 2 = c → ∀ i j i' j', Rep a b ((p n : ℤ) - n) i j →
      Rep a b ((p (n + a) : ℤ) - (n + a : ℕ)) i' j' → j' % 2 = 0 → j % 2 = 0 →
      i ≤ i' ∧ j' ≤ j := by
    filter_upwards [closed, eventually_ge_atTop (N0 + a * b + a + B)] with n hcl hn _ i j i' j'
      hr hr' hj' hj
    obtain ⟨_, _, hn2, hn3, hn4⟩ := hN0 n (by omega)
    obtain ⟨_, _, hm2, hm3, hm4⟩ := hN0 (n + a) (by omega)
    have haK : a ∈ K a b := AddSubmonoid.subset_closure (by simp)
    have hbK : b ∈ K a b := AddSubmonoid.subset_closure (by simp)
    obtain ⟨k, hk, h | h⟩ := hcl (n + a) (by omega) (by omega) ⟨a, haK, Or.inl rfl⟩
    · exfalso
      have e : (k : ℤ) = i' * b + (1 - (j' : ℤ)) * a := by
        have h5 := hr'.2.2.2.2
        have h6 : (p (n + a) : ℤ) = n + k := by exact_mod_cast h
        rw [h6] at h5; push_cast at h5
        linear_combination h5
      have := (mem_K_iff hab (by positivity) (by exact_mod_cast hr'.2.1) e).1 hk
      have := hr'.2.2.1
      omega
    · obtain ⟨x, y, e⟩ := mem_pair.1 hk
      have hy := Nat.mod_add_div y a
      set β := y % a with hβ
      set α := x + y / a * b with hα
      have ek : k = α * a + β * b := by
        rw [e]
        conv_lhs => rw [← hy]
        rw [hα]; ring
      have hβa : β < a := Nat.mod_lt y (by omega)
      have e' : (i' : ℤ) * b + (1 - (j' : ℤ)) * a
          = ((i + β : ℕ) : ℤ) * b + ((α : ℤ) - j) * a := by
        have h5 := hr'.2.2.2.2
        have h6 : (p (n + a) : ℤ) = p n + (α * a + β * b) := by
          exact_mod_cast (show p (n + a) = p n + (α * a + β * b) by rw [h, ek])
        have h7 := hr.2.2.2.2
        rw [h6] at h5; push_cast at h5 ⊢
        linear_combination -h5 + h7
      by_cases hc' : i + β < a
      · obtain ⟨u1, u2⟩ := rep_unique hab (by positivity) (by exact_mod_cast hr'.2.1)
          (by positivity) (by exact_mod_cast hc') e'
        have : i' = i + β := by exact_mod_cast u1
        have : (0 : ℤ) ≤ α := by positivity
        omega
      · exfalso
        have e'' : (i' : ℤ) * b + (1 - (j' : ℤ)) * a
            = ((i + β - a : ℕ) : ℤ) * b + ((α : ℤ) - j + b) * a := by
          rw [e', Nat.cast_sub (show a ≤ i + β by omega)]; push_cast; ring
        obtain ⟨_, u2⟩ := rep_unique hab (by positivity) (by exact_mod_cast hr'.2.1)
          (by positivity) (by exact_mod_cast (show i + β - a < a by have := hr.2.1; omega)) e''
        have : (j : ℤ) < b := by exact_mod_cast hr.2.2.2.1
        have : (0 : ℤ) ≤ α := by positivity
        have := hr'.2.2.1
        omega
  have hc2 : c < 2 := Nat.mod_lt _ (by omega)
  have const : ∀ A, A < a → A % 2 = c → ∃ I J, I % 2 = 1 ∧ J % 2 = 0 ∧ 1 ≤ I ∧ I < a ∧
      2 ≤ J ∧ J < b ∧ ∀ᶠ n : ℕ in atTop, n % a = A → (p n : ℤ) = n + (I * b - J * a) := by
    intro A hA hAc
    have colpar : ∀ n, n % a = A → n % 2 = c := by
      intro n hn
      have h2a : 2 ∣ a := even_iff_two_dvd.1 hae
      rw [← hAc, ← hn, Nat.mod_mod_of_dvd n h2a]
    have prog : Tendsto (fun k => A + k * a) atTop atTop :=
      tendsto_atTop_mono (fun k => by
        have : k ≤ k * a := Nat.le_mul_of_pos_right k (by omega)
        show k ≤ A + k * a
        omega) tendsto_id
    have cls : ∀ k, (A + k * a) % a = A := by
      intro k
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hA]
    have ex : ∀ k, ∃ i j : ℕ, (N0 + B ≤ A + k * a → Rep a b ((p (A + k * a) : ℤ) - (A + k * a : ℕ)) i j)
        ∧ ((∃ i' j', Rep a b ((p (A + k * a) : ℤ) - (A + k * a : ℕ)) i' j' ∧ i' % 2 = 1 ∧ j' % 2 = 0) →
            Rep a b ((p (A + k * a) : ℤ) - (A + k * a : ℕ)) i j ∧ i % 2 = 1 ∧ j % 2 = 0) := by
      intro k
      by_cases h : ∃ i' j', Rep a b ((p (A + k * a) : ℤ) - (A + k * a : ℕ)) i' j'
          ∧ i' % 2 = 1 ∧ j' % 2 = 0
      · obtain ⟨i, j, h1, h2⟩ := h
        exact ⟨i, j, fun _ => h1, fun _ => ⟨h1, h2⟩⟩
      · by_cases h' : N0 + B ≤ A + k * a
        · obtain ⟨i, j, h1⟩ := rep _ h'
          exact ⟨i, j, fun _ => h1, fun c' => absurd c' h⟩
        · exact ⟨0, 0, fun c' => absurd c' h', fun c' => absurd c' h⟩
    choose I J _ hIJ using ex
    have good : ∀ᶠ k in atTop, Rep a b ((p (A + k * a) : ℤ) - (A + k * a : ℕ)) (I k) (J k) ∧
        I k % 2 = 1 ∧ J k % 2 = 0 := by
      filter_upwards [prog.eventually orient] with k hk
      exact hIJ k (hk (colpar _ (cls k)))
    have step : ∀ᶠ k in atTop, I k ≤ I (k + 1) ∧ J (k + 1) ≤ J k := by
      filter_upwards [good, (tendsto_add_atTop_nat 1).eventually good, prog.eventually mono]
        with k h1 h2 h3
      have e : A + (k + 1) * a = A + k * a + a := by ring
      rw [e] at h2
      exact h3 (colpar _ (cls k)) _ _ _ _ h1.1 h2.1 h2.2.2 h1.2.2
    obtain ⟨I0, hI0⟩ := eventually_const_of_mono (d := fun k => (I k : ℤ)) (B := a)
      (good.mono fun k h => by exact_mod_cast h.1.2.1.le)
      (step.mono fun k h => by exact_mod_cast h.1)
    obtain ⟨J0, hJ0⟩ := eventually_const_of_mono (d := fun k => -(J k : ℤ)) (B := 0)
      (Eventually.of_forall fun k => by simp)
      (step.mono fun k h => by
        have := h.2
        omega)
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (good.and (hI0.and hJ0))
    obtain ⟨h1, e1, e2⟩ := hk0 k0 le_rfl
    refine ⟨I k0, J k0, h1.2.1, h1.2.2, h1.1.1, h1.1.2.1, ?_, h1.1.2.2.2.1, ?_⟩
    · have := h1.1.2.2.1
      omega
    · filter_upwards [eventually_ge_atTop (A + k0 * a)] with n hn hnA
      have en : n = A + n / a * a := by rw [← hnA, Nat.mod_add_div']
      have hk : k0 ≤ n / a := by
        by_contra c'
        have : (n / a + 1) * a ≤ k0 * a := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        omega
      obtain ⟨h2, f1, f2⟩ := hk0 _ hk
      have i1 : I (n / a) = I k0 := by omega
      have j1 : J (n / a) = J k0 := by omega
      have := h2.1.2.2.2.2
      rw [i1, j1, ← en] at this
      omega
  -- comparing two columns of parity `c`
  have compare : ∀ A C β : ℕ, A < a → A % 2 = c → C < a → C % 2 = c → β < a →
      (A + β * b) % a = C → ∀ I J IC JC : ℕ, I < a → 1 ≤ I → 2 ≤ J → J < b → J % 2 = 0 →
      IC < a → 2 ≤ JC → JC % 2 = 0 →
      (∀ᶠ n : ℕ in atTop, n % a = A → (p n : ℤ) = n + (I * b - J * a)) →
      (∀ᶠ n : ℕ in atTop, n % a = C → (p n : ℤ) = n + (IC * b - JC * a)) →
      β < I ∧ I ≤ β + IC ∧ β + IC < a := by
    intro A C β hA hAc hC hCc hβ hcol I J IC JC hI hI1 hJ hJb hJe hIC hJC hJCe evA evC
    obtain ⟨R1, hR1⟩ := eventually_atTop.1 evA
    obtain ⟨R2, hR2⟩ := eventually_atTop.1 evC
    obtain ⟨R3, hR3⟩ := eventually_atTop.1 closed
    set u := A + (R1 + R2 + R3 + N0 + a * b + 2 * B + J * a + 2 * a) * a with hu
    have hum : R1 + R2 + R3 + N0 + a * b + 2 * B + J * a + 2 * a ≤ u := by
      have := Nat.le_mul_of_pos_right (R1 + R2 + R3 + N0 + a * b + 2 * B + J * a + 2 * a)
        (show 0 < a by omega)
      omega
    have huA : u % a = A := by rw [hu, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hA]
    have hpu : (p u : ℤ) = u + (I * b - J * a) := hR1 u (by omega) huA
    -- membership of the union in coordinates relative to `u`
    set t : ℕ → ℤ := fun x => if x < I then 0 else -(J : ℤ) with ht
    have memW : ∀ (w x : ℕ) (m : ℤ), x < a → (w : ℤ) = u + x * b + m * a →
        (W u w ↔ t x ≤ m) := by
      intro w x m hx hw
      constructor
      · rintro ⟨k, hk, h | h⟩
        · have e : (k : ℤ) = x * b + m * a := by
            have : (w : ℤ) = u + k := by exact_mod_cast h
            omega
          have := (mem_K_iff hab (by positivity) (by exact_mod_cast hx) e).1 hk
          simp only [ht]; split <;> omega
        · have h' : (w : ℤ) = p u + k := by exact_mod_cast h
          by_cases hxI : x < I
          · have e : (k : ℤ) = ((x + a - I : ℕ) : ℤ) * b + (m + J - b) * a := by
              rw [Nat.cast_sub (show I ≤ x + a by omega)]; push_cast
              linear_combination hw - h' - hpu
            have := (mem_K_iff hab (by positivity)
              (by exact_mod_cast (show x + a - I < a by omega)) e).1 hk
            have : (J : ℤ) < b := by exact_mod_cast hJb
            simp only [ht, ite_eq_left hxI]; omega
          · have e : (k : ℤ) = ((x - I : ℕ) : ℤ) * b + (m + J) * a := by
              rw [Nat.cast_sub (show I ≤ x by omega)]
              linear_combination hw - h' - hpu
            have := (mem_K_iff hab (by positivity)
              (by exact_mod_cast (show x - I < a by omega)) e).1 hk
            simp only [ht, ite_eq_right hxI]; omega
      · intro h
        by_cases hm : 0 ≤ m
        · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
          refine ⟨x * b + m' * a, mem_pair.2 ⟨m', x, by ring⟩, Or.inl ?_⟩
          have : (w : ℤ) = ((u + (x * b + m' * a) : ℕ) : ℤ) := by
            push_cast; rw [hw]; ring
          exact_mod_cast this
        · have hxI : ¬ x < I := by
            intro c'
            simp only [ht, ite_eq_left c'] at h
            omega
          simp only [ht, ite_eq_right hxI] at h
          obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + J by omega)
          refine ⟨(x - I) * b + m' * a, mem_pair.2 ⟨m', x - I, by ring⟩, Or.inr ?_⟩
          have : (w : ℤ) = ((p u + ((x - I) * b + m' * a) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub (show I ≤ x by omega)]
            rw [hpu, hw, ← hm']; ring
          exact_mod_cast this
    -- the least element of the union in the column of `C`
    have htx : -(J : ℤ) ≤ t β ∧ t β ≤ 0 := by
      simp only [ht]; split <;> omega
    have hJa : (J : ℤ) * a + a ≤ u := by
      exact_mod_cast (show J * a + a ≤ u by omega)
    have htm : -((J : ℤ) * a) ≤ t β * a := by
      have := mul_le_mul_of_nonneg_right htx.1 (show (0 : ℤ) ≤ a by positivity)
      rwa [neg_mul] at this
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ u + β * b + t β * a by
      have : (0 : ℤ) ≤ (β : ℤ) * b := by positivity
      omega)
    have hw' : (w : ℤ) = u + β * b + t β * a := hw.symm
    have hwlow : u ≤ w + J * a := by
      have : (0 : ℤ) ≤ (β : ℤ) * b := by positivity
      have : (u : ℤ) ≤ w + J * a := by omega
      exact_mod_cast this
    have hwC : w % a = C := by
      have h1 : (w : ℤ) % a = (((A + β * b : ℕ)) : ℤ) % a := by
        have e : (w : ℤ) = ((A + β * b : ℕ) : ℤ) +
            (a : ℤ) * ((R1 + R2 + R3 + N0 + a * b + 2 * B + J * a + 2 * a : ℕ) + t β) := by
          rw [hw', hu]; push_cast; ring
        rw [e, Int.add_mul_emod_self_left]
      rw [← hcol]
      exact_mod_cast h1
    have haw : a ≤ w := by omega
    have hwa : (((w - a : ℕ)) : ℤ) = u + β * b + (t β - 1) * a := by
      rw [Nat.cast_sub haw, hw']; ring
    have hwa' : (w - a) % a = C := by rw [← Nat.mod_eq_sub_mod haw]; exact hwC
    have hwW : W u w := (memW w β (t β) hβ hw').2 le_rfl
    have hwaW : ¬ W u (w - a) := fun c' => by
      have := (memW _ β _ hβ hwa).1 c'
      omega
    have hpw : (p w : ℤ) = w + (IC * b - JC * a) := hR2 w (by omega) hwC
    have hpwa : (p (w - a) : ℤ) = (w - a : ℕ) + (IC * b - JC * a) := hR2 _ (by omega) hwa'
    have hwN : N0 + 2 * B + a * b ≤ w - a := by omega
    have hcl := hR3 u (by omega)
    have f1 := hN0 w (by omega)
    have f2 := hN0 (w - a) (by omega)
    have h1 : W u (p w) := hcl w (by omega) (by omega) hwW
    have h2 : ¬ W u (p (w - a)) := fun c' => by
      have := hcl (p (w - a)) (by omega) (by rw [f2.2.2.1]; omega) c'
      rw [f2.2.2.1] at this
      exact hwaW this
    have finish : ∀ y : ℕ, y < a → ∀ m : ℤ, (p w : ℤ) = u + y * b + m * a → m = t y := by
      intro y hy m hm
      have e2 : (p (w - a) : ℤ) = u + y * b + (m - 1) * a := by
        rw [hpwa, Nat.cast_sub haw]
        linear_combination hm - hpw
      have g1 := (memW _ y m hy hm).1 h1
      have g2 := (memW _ y (m - 1) hy e2).not.1 h2
      omega
    have hJCa : (JC : ℤ) % 2 = 0 := by omega
    by_cases hsum : β + IC < a
    · have := finish (β + IC) hsum (t β - JC) (by rw [hpw, hw']; push_cast; ring)
      have hbI : β < I ∧ I ≤ β + IC := by
        simp only [ht] at this
        split at this <;> split at this <;> omega
      exact ⟨hbI.1, hbI.2, hsum⟩
    · exfalso
      have := finish (β + IC - a) (by omega) (t β - JC + b) (by
        rw [hpw, hw', Nat.cast_sub (show a ≤ β + IC by omega)]; push_cast; ring)
      have hJb' : (J : ℤ) < b := by exact_mod_cast hJb
      have hbo' : (b : ℤ) % 2 = 1 := by omega
      have hJe' : (J : ℤ) % 2 = 0 := by omega
      simp only [ht] at this
      split at this <;> split at this <;> omega
  -- conclusion
  have find : ∀ A β : ℕ, β % 2 = 0 → A % 2 = c →
      (A + β * b) % a < a ∧ ((A + β * b) % a) % 2 = c := by
    intro A β hβ hAc
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 hae), Nat.add_mod, Nat.mul_mod, hβ]
    omega
  have hca : c < a := by omega
  have hcc : c % 2 = c := Nat.mod_eq_of_lt hc2
  obtain ⟨I, J, hIo, hJe, hI1, hIa, hJ2, hJb, hev⟩ := const c hca hcc
  -- every column of parity `c` has `i ≥ 3`
  obtain ⟨h1, h2⟩ := find c (a - 2) (by omega) hcc
  obtain ⟨IC, JC, hICo, hJCe, hIC1, hICa, hJC2, hJCb, hevC⟩ := const _ h1 h2
  have big : 3 ≤ IC := by
    obtain ⟨h3, h4⟩ := find ((c + (a - 2) * b) % a) 2 rfl h2
    obtain ⟨I2, J2, _, hJ2e, _, hI2a, hJ22, _, hev2⟩ := const _ h3 h4
    have := compare _ _ 2 h1 h2 h3 h4 (by omega) rfl IC JC I2 J2 hICa hIC1 hJC2 hJCb hJCe hI2a
      hJ22 hJ2e hevC hev2
    omega
  have := compare c _ (a - 2) hca hcc h1 h2 (by omega) rfl I J IC JC hIa hI1 hJ2 hJb hJe hICa
    hJC2 hJCe hev hevC
  omega

end SylverCoinage16
