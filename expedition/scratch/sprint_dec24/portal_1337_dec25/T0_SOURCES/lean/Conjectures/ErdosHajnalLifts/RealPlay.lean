import Conjectures.ErdosHajnalLifts.RealAdd
import Conjectures.ErdosHajnalLifts.GameWin

/-!
# Real play: realizing the abstract game
-/

namespace EHLifts

open Classical

variable {V0 : Type} {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- The real tuple `T` on the coordinates `V` realizes the abstract position `p`. -/
def Rz (G : ∀ n, SimpleGraph (Vt V0 n)) (V : Finset ℕ) (T : Tup V0 ℕ) (p : Pos) : Prop :=
  p.V = V ∧ ∀ u ∈ V, ∀ v ∈ V, (p.red u v ↔ (Ad G T u v ∧ Fx G T u v)) ∧
    (p.blue u v ↔ (Ad G T u v ∧ ¬ Fx G T u v))

theorem Fx.symm' {T : Tup V0 ℕ} {u v : ℕ} (h : Fx G T u v) : Fx G T v u :=
  FixedPair.symm G h

theorem Ad.symm' {T : Tup V0 ℕ} {u v : ℕ} (h : Ad G T u v) : Ad G T v u :=
  by unfold Ad at h ⊢; exact h.symm

theorem Ad.irrefl {T : Tup V0 ℕ} {u : ℕ} : ¬ Ad G T u u := (G T.1).loopless.irrefl _

/-- Erasing all non-red pairs inside `S` realizes `erase`. -/
theorem erase_real (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} {T : Tup V0 ℕ} {p : Pos}
    (hs : Stbl G V T) (hi : Set.InjOn T.2 V) (hz : Rz G V T p) (S : Finset ℕ) (hSV : S ⊆ V) :
    ∃ T1 : Tup V0 ℕ, Desc T T1 ∧ Stbl G V T1 ∧ Set.InjOn T1.2 V ∧ Rz G V T1 (p.erase S) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Ad G T1 u v → Fx G T1 u v := by
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun e => ¬ (Ad G T e.1 e.2 ∧ Fx G T e.1 e.2))
  have hP : ∀ e ∈ P, e.1 ∈ V ∧ e.2 ∈ V ∧ ¬ (Ad G T e.1 e.2 ∧ Fx G T e.1 e.2) := by
    intro e he
    simp only [P, Finset.mem_filter, Finset.mem_product] at he
    exact ⟨hSV he.1.1, hSV he.1.2, he.2⟩
  obtain ⟨T1, hd, hP1⟩ := erase_set hG P hs hi hP
  have hs1 : Stbl G V T1 := hs.desc hd
  have hi1 : Set.InjOn T1.2 V := Desc.injOn hd hi
  have memP : ∀ u ∈ S, ∀ v ∈ S, (u, v) ∈ P ↔ ¬ (Ad G T u v ∧ Fx G T u v) := by
    intro u hu v hv
    simp [P, hu, hv]
  have notP : ∀ u v, (u ∉ S ∨ v ∉ S) → ¬ ((u, v) ∈ P ∨ (v, u) ∈ P) := by
    intro u v h hm
    simp only [P, Finset.mem_filter, Finset.mem_product] at hm
    rcases hm with hm | hm
    · rcases h with h | h
      · exact h hm.1.1
      · exact h hm.1.2
    · rcases h with h | h
      · exact h hm.1.2
      · exact h hm.1.1
  -- red pairs are unchanged
  have hred : ∀ u ∈ V, ∀ v ∈ V, (Ad G T1 u v ∧ Fx G T1 u v) ↔ (Ad G T u v ∧ Fx G T u v) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      exact ⟨fun h => absurd h.1 Ad.irrefl, fun h => absurd h.1 Ad.irrefl⟩
    constructor
    · intro h
      by_contra hn
      exact not_red_desc hG hs hi hd hu hv huv hn h
    · intro h
      have h1 : ¬ ((u, v) ∈ P ∨ (v, u) ∈ P) := by
        intro hm
        rcases hm with hm | hm
        · simp only [P, Finset.mem_filter] at hm
          exact hm.2 h
        · simp only [P, Finset.mem_filter] at hm
          exact hm.2 ⟨h.1.symm', h.2.symm'⟩
      have hA : Ad G T1 u v := ((hP1 u hu v hv huv).2 h1).mpr h.1
      exact ⟨hA, FixedPair.mono G hd h.2⟩
  refine ⟨T1, hd, hs1, hi1, ⟨hz.1, ?_⟩, ?_⟩
  · intro u hu v hv
    have hzr := hz.2 u hu v hv
    refine ⟨?_, ?_⟩
    · exact (hzr.1).trans (hred u hu v hv).symm
    · show (p.blue u v ∧ ¬ (u ∈ S ∧ v ∈ S)) ↔ _
      by_cases huv : u = v
      · subst huv
        exact ⟨fun h => absurd (hzr.2.mp h.1).1 Ad.irrefl, fun h => absurd h.1 Ad.irrefl⟩
      by_cases hboth : u ∈ S ∧ v ∈ S
      · constructor
        · intro h; exact absurd hboth h.2
        · rintro ⟨hA, hnf⟩
          by_cases hr : Ad G T u v ∧ Fx G T u v
          · exact absurd ((hred u hu v hv).mpr hr).2 hnf
          · have hm := (memP u hboth.1 v hboth.2).mpr hr
            exact absurd hA ((hP1 u hu v hv huv).1 (Or.inl hm))
      · have hn := notP u v (by
          by_contra hc
          exact hboth ⟨by_contra fun h => hc (Or.inl h), by_contra fun h => hc (Or.inr h)⟩)
        have hAd := (hP1 u hu v hv huv).2 hn
        have hFx := fixed_iff hG hs hi hd hu hv huv hAd
        constructor
        · intro h
          have := hzr.2.mp h.1
          exact ⟨hAd.mpr this.1, fun hf => this.2 (hFx.mp hf)⟩
        · rintro ⟨hA, hnf⟩
          exact ⟨hzr.2.mpr ⟨hAd.mp hA, fun hf => hnf (hFx.mpr hf)⟩, hboth⟩
  · intro u hu v hv huv hA
    have hSVu := hSV hu
    have hSVv := hSV hv
    by_contra hnf
    have hr : ¬ (Ad G T u v ∧ Fx G T u v) := fun h => hnf ((hred u hSVu v hSVv).mpr h).2
    exact (hP1 u hSVu v hSVv huv).1 (Or.inl ((memP u hu v hv).mpr hr)) hA

/-- The real tuple realizes the abstract move. -/
theorem rz_move {V : Finset ℕ} {T1 T3 : Tup V0 ℕ} {p : Pos} {S : Finset ℕ} {x : ℕ}
    (a : ℕ → Bool) (c : ℕ) (hx : x ∉ V) (hz1 : Rz G V T1 (p.erase S))
    (hold : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (Ad G T3 u v ↔ Ad G T1 u v) ∧ (Fx G T3 u v ↔ Fx G T1 u v))
    (hnew : ∀ v ∈ V, (Ad G T3 x v ↔ v ∉ S)) (ha : ∀ v, a v = decide (Fx G T3 x v)) :
    Rz G (insert x V) T3 (p.move S x a c) := by
  have hxv : ∀ v ∈ V, ((p.move S x a c).red x v ↔ (Ad G T3 x v ∧ Fx G T3 x v)) ∧
      ((p.move S x a c).blue x v ↔ (Ad G T3 x v ∧ ¬ Fx G T3 x v)) := by
    intro v hv
    have hxe : x ∉ (p.erase S).V := by rw [hz1.1]; exact hx
    have hvx : v ≠ x := fun e => hx (e ▸ hv)
    constructor
    · show (p.erase S).red x v ∨ (x = x ∧ v ∈ (p.erase S).V ∧ v ∉ S ∧ a v = true) ∨
        (v = x ∧ x ∈ (p.erase S).V ∧ x ∉ S ∧ a x = true) ↔ _
      rw [hnew v hv, ha v, hz1.1]
      constructor
      · rintro (h | ⟨_, _, h2, h3⟩ | ⟨h, _⟩)
        · exact absurd ((p.erase S).red_V _ _ h).1 hxe
        · exact ⟨h2, by simpa using h3⟩
        · exact absurd h hvx
      · rintro ⟨h1, h2⟩
        exact Or.inr (Or.inl ⟨rfl, hv, h1, by simpa using h2⟩)
    · show (p.erase S).blue x v ∨ (x = x ∧ v ∈ (p.erase S).V ∧ v ∉ S ∧ a v = false) ∨
        (v = x ∧ x ∈ (p.erase S).V ∧ x ∉ S ∧ a x = false) ↔ _
      rw [hnew v hv, ha v, hz1.1]
      constructor
      · rintro (h | ⟨_, _, h2, h3⟩ | ⟨h, _⟩)
        · exact absurd ((p.erase S).blue_V _ _ h).1 hxe
        · exact ⟨h2, by simpa using h3⟩
        · exact absurd h hvx
      · rintro ⟨h1, h2⟩
        exact Or.inr (Or.inl ⟨rfl, hv, h1, by simpa using h2⟩)
  refine ⟨by show insert x (p.erase S).V = _; rw [hz1.1], ?_⟩
  intro u hu v hv
  rcases Finset.mem_insert.mp hu with hux | hu <;> rcases Finset.mem_insert.mp hv with hvx | hv
  · rw [hux, hvx]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        rcases h with h | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact absurd ((p.erase S).red_V _ _ h).1 (by rw [hz1.1]; exact hx)
        · exact absurd (by rw [hz1.1] at h2; exact h2) hx
        · exact absurd (by rw [hz1.1] at h2; exact h2) hx
      · intro h; exact absurd h.1 Ad.irrefl
    · constructor
      · intro h
        rcases h with h | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact absurd ((p.erase S).blue_V _ _ h).1 (by rw [hz1.1]; exact hx)
        · exact absurd (by rw [hz1.1] at h2; exact h2) hx
        · exact absurd (by rw [hz1.1] at h2; exact h2) hx
      · intro h; exact absurd h.1 Ad.irrefl
  · rw [hux]; exact hxv v hv
  · rw [hvx]
    have h := hxv u hu
    refine ⟨?_, ?_⟩
    · exact ⟨fun hh => ((h.1.mp ((p.move S x a c).red_symm _ _ hh))).imp Ad.symm' Fx.symm',
        fun hh => (p.move S x a c).red_symm _ _ (h.1.mpr ⟨hh.1.symm', hh.2.symm'⟩)⟩
    · exact ⟨fun hh => ((h.2.mp ((p.move S x a c).blue_symm _ _ hh))).imp Ad.symm'
        (fun hn hf => hn (Fx.symm' hf)),
        fun hh => (p.move S x a c).blue_symm _ _ (h.2.mpr ⟨hh.1.symm', fun hf => hh.2 (Fx.symm' hf)⟩)⟩
  · have hxu : u ≠ x := fun e => hx (e ▸ hu)
    have hxv' : v ≠ x := fun e => hx (e ▸ hv)
    have hold' := hz1.2 u hu v hv
    by_cases huv : u = v
    · subst huv
      refine ⟨⟨?_, fun h => absurd h.1 Ad.irrefl⟩, ⟨?_, fun h => absurd h.1 Ad.irrefl⟩⟩
      · intro h
        rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (hold'.1.mp h).1 Ad.irrefl
        · exact absurd h hxu
        · exact absurd h hxu
      · intro h
        rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (hold'.2.mp h).1 Ad.irrefl
        · exact absurd h hxu
        · exact absurd h hxu
    · have ho := hold u hu v hv huv
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
          · have := hold'.1.mp h
            exact ⟨ho.1.mpr this.1, ho.2.mpr this.2⟩
          · exact absurd h hxu
          · exact absurd h hxv'
        · intro h
          exact Or.inl (hold'.1.mpr ⟨ho.1.mp h.1, ho.2.mp h.2⟩)
      · constructor
        · intro h
          rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
          · have := hold'.2.mp h
            exact ⟨ho.1.mpr this.1, fun hf => this.2 (ho.2.mp hf)⟩
          · exact absurd h hxu
          · exact absurd h hxv'
        · intro h
          exact Or.inl (hold'.2.mpr ⟨ho.1.mp h.1, fun hf => h.2 (ho.2.mpr hf)⟩)

end EHLifts
