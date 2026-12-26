import Conjectures.SylverCoinage16.Fixed

/-!
# Partners in a moved residue differ by a single translation
-/

namespace SylverCoinage16

open Filter Finset

variable {S : AddSubmonoid ℕ}

/-- On a moved residue the pairing is eventually one translation. -/
theorem translation (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (T : Tau P)
    (r : ZMod (gg S)) (hr : r ≠ 0) (hne : T.τ r ≠ r) :
    ∃ c : ℤ, ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → (P.π x : ℤ) = x + c := by
  classical
  have := neZero_mm hS
  have := neZero_gg hS
  have hm0 := (mm_spec hS).2
  set r' := T.τ r with hr'
  have r'0 : r' ≠ 0 := (T.inv r hr).1
  have rr : T.τ r' = r := (T.inv r hr).2
  have r'ne : T.τ r' ≠ r' := by rw [rr]; exact hne.symm
  have D : ∀ i : ZMod (mm S), ∃ c : ℤ, φ hS i ≠ 0 → T.τ (φ hS i) ≠ φ hS i →
      ∀ᶠ x : ℕ in atTop, (x : ZMod (mm S)) = i → (P.π x : ℤ) = x + c := by
    intro i
    by_cases h : φ hS i ≠ 0 ∧ T.τ (φ hS i) ≠ φ hS i
    · obtain ⟨c, hc⟩ := delta_class P hS T i h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose d hd using D
  -- the least element of `S` in a residue class modulo `m` above zero
  set a : ZMod (mm S) → ℕ := fun c => sInf {s : ℕ | s ∈ S ∧ (s : ZMod (mm S)) = c} with ha
  have aspec : ∀ c, φ hS c = 0 → a c ∈ S ∧ (a c : ZMod (mm S)) = c := by
    intro c hc
    have hg : gg S ∣ c.val := by
      rw [← ZMod.natCast_eq_zero_iff, ← φ_natCast hS, ZMod.natCast_zmod_val]
      exact hc
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (mem_of_large S)
    have : {s : ℕ | s ∈ S ∧ (s : ZMod (mm S)) = c}.Nonempty := by
      refine ⟨c.val + mm S * Y, hY _ ?_ ?_, ?_⟩
      · have : Y ≤ mm S * Y := Nat.le_mul_of_pos_left _ hm0
        omega
      · exact Nat.dvd_add hg (dvd_mul_of_dvd_left (gg_dvd_mm hS) _)
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val]
    exact Nat.sInf_mem this
  have ale : ∀ s ∈ S, ∀ c : ZMod (mm S), (s : ZMod (mm S)) = c → a c ≤ s :=
    fun s hs c h => Nat.sInf_le ⟨hs, h⟩
  set H := (Finset.univ : Finset (ZMod (mm S))).sup a with hH
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((one_copy P hS H).and ((large_dom P).and T.ev))
  have dev : ∀ᶠ x : ℕ in atTop, ∀ i : ZMod (mm S), φ hS i ≠ 0 → T.τ (φ hS i) ≠ φ hS i →
      (x : ZMod (mm S)) = i → (P.π x : ℤ) = x + d i := by
    rw [eventually_all]
    intro i
    by_cases h : φ hS i ≠ 0 ∧ T.τ (φ hS i) ≠ φ hS i
    · filter_upwards [hd i h.1 h.2] with x hx _ _ using hx
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨Y, hY⟩ := eventually_atTop.1 dev
  obtain ⟨B, hB⟩ := bounded P hS
  have prog : ∀ (i : ZMod (mm S)) (N : ℕ), ∃ x, N ≤ x ∧ (x : ZMod (mm S)) = i := by
    intro i N
    refine ⟨i.val + N * mm S, ?_, class_of hS i N⟩
    have := le_prog hS i.val N
    omega
  set σ : ZMod (mm S) → ZMod (mm S) := fun i => i + (d i : ZMod (mm S)) with hσ
  -- the maps between the classes above a residue and its partner
  have step : ∀ u : ZMod (gg S), u ≠ 0 → T.τ u ≠ u → ∀ i ∈ lifts hS u,
      σ i ∈ lifts hS (T.τ u) ∧ σ (σ i) = i ∧ d (σ i) = -d i := by
    intro u u0 um i hi
    rw [mem_lifts] at hi
    obtain ⟨x, hx, cx⟩ := prog i (X + Y + B)
    have xg : (x : ZMod (gg S)) = u := by rw [← φ_natCast hS, cx, hi]
    have x0 : (x : ZMod (gg S)) ≠ 0 := by rw [xg]; exact u0
    have hD := (hX x (by omega)).2.1 x0
    have e1 := hY x (by omega) i (by rw [hi]; exact u0) (by rw [hi]; exact um) cx
    have cπ : (P.π x : ZMod (mm S)) = σ i := by
      have := congrArg (fun k : ℤ => (k : ZMod (mm S))) e1
      simp only [Int.cast_natCast, Int.cast_add] at this
      rw [this, cx]
    have gπ : (P.π x : ZMod (gg S)) = T.τ u := by rw [(hX x (by omega)).2.2 x0, xg]
    have mem : φ hS (σ i) = T.τ u := by rw [← cπ, φ_natCast, gπ]
    have inv := P.invol x hD
    have big : X + Y ≤ P.π x := by
      have := hB _ (P.dom x hD)
      rw [inv] at this
      omega
    have e2 := hY (P.π x) (by omega) (σ i) (by rw [mem]; exact (T.inv u u0).1)
      (by rw [mem, (T.inv u u0).2]; exact um.symm) cπ
    rw [inv] at e2
    have dd : d (σ i) = -d i := by omega
    refine ⟨(mem_lifts hS).2 mem, ?_, dd⟩
    show σ i + (d (σ i) : ZMod (mm S)) = i
    rw [dd, Int.cast_neg]
    show i + (d i : ZMod (mm S)) + -(d i : ZMod (mm S)) = i
    ring
  -- the one-copy inequality
  have ineq : ∀ u : ZMod (gg S), u ≠ 0 → T.τ u ≠ u → ∀ i ∈ lifts hS u, ∀ j ∈ lifts hS u,
      (a (σ j - σ i) : ℤ) ≤ a (j - i) + d j - d i := by
    intro u u0 um i hi j hj
    rw [mem_lifts] at hi hj
    have c0 : φ hS (j - i) = 0 := by rw [map_sub, hi, hj, sub_self]
    obtain ⟨hS1, hS2⟩ := aspec _ c0
    have hle : a (j - i) ≤ H := le_sup (f := a) (mem_univ _)
    obtain ⟨x, hx, cx⟩ := prog i (X + Y)
    have xg : (x : ZMod (gg S)) = u := by rw [← φ_natCast hS, cx, hi]
    have x0 : (x : ZMod (gg S)) ≠ 0 := by rw [xg]; exact u0
    set y := x + a (j - i) with hy
    have cy : (y : ZMod (mm S)) = j := by rw [hy, Nat.cast_add, cx, hS2]; ring
    have yg : (y : ZMod (gg S)) = u := by rw [← φ_natCast hS, cy, hj]
    have y0 : (y : ZMod (gg S)) ≠ 0 := by rw [yg]; exact u0
    have e1 := hY x (by omega) i (by rw [hi]; exact u0) (by rw [hi]; exact um) cx
    have e2 := hY y (by omega) j (by rw [hj]; exact u0) (by rw [hj]; exact um) cy
    rcases (hX x (by omega)).1 (notMem_of_cast x0) _ hS1 hle with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · refine absurd ?_ um
      have h1 : (P.π y : ZMod (gg S)) = T.τ u := by rw [(hX y (by omega)).2.2 y0, yg]
      rw [← h1, hy, e, Nat.cast_add, cast_of_mem hs, add_zero, xg]
    · have cs : (s : ZMod (mm S)) = σ j - σ i := by
        have h1 := congrArg (fun k : ℤ => (k : ZMod (mm S))) e1
        have h2 := congrArg (fun k : ℤ => (k : ZMod (mm S))) e2
        have h3 := congrArg (fun k : ℕ => (k : ZMod (mm S))) e
        simp only [Int.cast_natCast, Int.cast_add] at h1 h2
        simp only [Nat.cast_add, ← hy] at h3
        rw [cx] at h1
        rw [cy] at h2
        show (s : ZMod (mm S)) = (j + (d j : ZMod (mm S))) - (i + (d i : ZMod (mm S)))
        rw [← h1, ← h2, h3]; ring
      have := ale s hs _ cs
      have : (s : ℤ) = a (j - i) + d j - d i := by
        rw [← hy] at e
        have : (y : ℤ) = x + a (j - i) := by rw [hy]; push_cast; ring
        have : (P.π y : ℤ) = P.π x + s := by exact_mod_cast e
        omega
      omega
  -- summing over the classes
  have r'0' := r'0
  have const : ∀ i ∈ lifts hS r, ((lifts hS r).card : ℤ) * d i = ∑ j ∈ lifts hS r, d j := by
    intro i hi
    have eq : ∀ j ∈ lifts hS r, (a (σ j - σ i) : ℤ) = a (j - i) + (d j - d i) := by
      intro j hj
      have h1 := ineq r hr hne i hi j hj
      have si := step r hr hne i hi
      have sj := step r hr hne j hj
      have h2 := ineq r' r'0 r'ne (σ i) si.1 (σ j) sj.1
      rw [si.2.1, sj.2.1, si.2.2, sj.2.2] at h2
      omega
    have s1 : ∑ j ∈ lifts hS r, a (σ j - σ i) = ∑ k ∈ lifts hS r', a (k - σ i) := by
      refine sum_nbij' σ σ (fun j hj => (step r hr hne j hj).1) (fun k hk => ?_)
        (fun j hj => (step r hr hne j hj).2.1) (fun k hk => (step r' r'0 r'ne k hk).2.1)
        (fun _ _ => rfl)
      have := (step r' r'0 r'ne k hk).1
      rwa [rr] at this
    have shift : ∀ (u : ZMod (gg S)) (b : ZMod (mm S)), b ∈ lifts hS u →
        ∑ k ∈ lifts hS u, a (k - b) = ∑ c ∈ lifts hS 0, a c := by
      intro u b hb
      rw [mem_lifts] at hb
      refine sum_nbij' (· - b) (· + b) (fun k hk => ?_) (fun c hc => ?_)
        (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
      · rw [mem_lifts] at hk ⊢
        rw [map_sub, hk, hb, sub_self]
      · rw [mem_lifts] at hc ⊢
        rw [map_add, hc, hb, zero_add]
    have s2 := s1.trans ((shift r' (σ i) (step r hr hne i hi).1).trans (shift r i hi).symm)
    have s3 : ∑ j ∈ lifts hS r, (a (σ j - σ i) : ℤ) = ∑ j ∈ lifts hS r, (a (j - i) : ℤ) := by
      exact_mod_cast s2
    rw [sum_congr rfl eq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at s3
    omega
  have card0 : 0 < (lifts hS r).card := by
    have h := card_lifts hS r
    rcases Nat.eq_zero_or_pos (lifts hS r).card with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  obtain ⟨i0, hi0⟩ := card_pos.1 card0
  refine ⟨d i0, ?_⟩
  filter_upwards [dev] with x hx cx
  have mem : (x : ZMod (mm S)) ∈ lifts hS r := by rw [mem_lifts, φ_natCast, cx]
  have e := hx (x : ZMod (mm S)) (by rw [φ_natCast, cx]; exact hr)
    (by rw [φ_natCast, cx]; exact hne) rfl
  have : d (x : ZMod (mm S)) = d i0 := by
    have h1 := const _ mem
    have h2 := const _ hi0
    exact mul_left_cancel₀ (by exact_mod_cast card0.ne') (h1.trans h2.symm)
  rw [e, this]

end SylverCoinage16
