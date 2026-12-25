import Conjectures.ErdosHajnalLifts.GameSub

/-!
# Prefixes: red induced copies of a part of `H`
-/

namespace EHLifts

open Pos

variable {W : Type} [DecidableEq W]

/-- `φ` embeds the vertices of `s` as a red induced copy of `H[s]` in `q`. -/
def PrefixOK (H : SimpleGraph W) (s : Finset W) (φ : W → ℕ) (q : Pos) : Prop :=
  (∀ a ∈ s, φ a ∈ q.V) ∧ Set.InjOn φ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
    (H.Adj a b → q.red (φ a) (φ b)) ∧ (¬ H.Adj a b → ¬ q.red (φ a) (φ b) ∧ ¬ q.blue (φ a) (φ b))

theorem move_red_old (q : Pos) (St : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ) (hx : x ∉ q.V)
    {u v : ℕ} (hu : u ∈ q.V) (hv : v ∈ q.V) : (q.move St x a c).red u v ↔ q.red u v := by
  show q.red u v ∨ (u = x ∧ _) ∨ (v = x ∧ _) ↔ _
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd (h ▸ hu) hx
    · exact absurd (h ▸ hv) hx
  · exact Or.inl

theorem move_blue_old (q : Pos) (St : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ) (hx : x ∉ q.V)
    {u v : ℕ} (hu : u ∈ q.V) (hv : v ∈ q.V) : (q.move St x a c).blue u v → q.blue u v := by
  show (q.blue u v ∧ _) ∨ (u = x ∧ _) ∨ (v = x ∧ _) → _
  rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
  · exact h.1
  · exact absurd (h ▸ hu) hx
  · exact absurd (h ▸ hv) hx

omit [DecidableEq W] in
theorem prefix_keep {H : SimpleGraph W} {s : Finset W} {φ : W → ℕ} {q : Pos}
    (hq : PrefixOK H s φ q) (St : Finset ℕ) (x : ℕ) (hx : x ∉ q.V) (a : ℕ → Bool) (c : ℕ) :
    PrefixOK H s φ (q.move St x a c) := by
  obtain ⟨h1, h2, h3⟩ := hq
  refine ⟨fun b hb => ?_, h2, fun b hb b' hb' hbb => ?_⟩
  · show φ b ∈ insert x q.V
    exact Finset.mem_insert_of_mem (h1 b hb)
  · have := h3 b hb b' hb' hbb
    refine ⟨fun h => ?_, fun h => ⟨fun hr => ?_, fun hb2 => ?_⟩⟩
    · exact (move_red_old q St x a c hx (h1 b hb) (h1 b' hb')).mpr (this.1 h)
    · exact (this.2 h).1 ((move_red_old q St x a c hx (h1 b hb) (h1 b' hb')).mp hr)
    · exact (this.2 h).2 (move_blue_old q St x a c hx (h1 b hb) (h1 b' hb') hb2)

theorem prefix_extend {H : SimpleGraph W} {s : Finset W} {φ : W → ℕ} {q : Pos}
    (hq : PrefixOK H s φ q) (h : W) (hh : h ∉ s) (St : Finset ℕ) (x : ℕ) (hx : x ∉ q.V)
    (a : ℕ → Bool) (c : ℕ)
    (hY : ∀ b ∈ s, ¬ H.Adj h b → φ b ∈ St)
    (hX : ∀ b ∈ s, H.Adj h b → φ b ∉ St ∧ a (φ b) = true) :
    PrefixOK H (insert h s) (Function.update φ h x) (q.move St x a c) := by
  have hk := prefix_keep hq St x hx a c
  obtain ⟨k1, k2, k3⟩ := hk
  obtain ⟨h1, _, _⟩ := hq
  have hne : ∀ b ∈ s, b ≠ h := fun b hb hbh => hh (hbh ▸ hb)
  have hup : ∀ b ∈ s, Function.update φ h x b = φ b := fun b hb =>
    Function.update_of_ne (hne b hb) _ _
  -- the new vertex against an old one
  have hnew : ∀ b ∈ s, (H.Adj h b → (q.move St x a c).red x (φ b)) ∧
      (¬ H.Adj h b → ¬ (q.move St x a c).red x (φ b) ∧ ¬ (q.move St x a c).blue x (φ b)) := by
    intro b hb
    have hbV := h1 b hb
    have hxb : φ b ≠ x := fun e => hx (e ▸ hbV)
    refine ⟨fun hadj => ?_, fun hadj => ⟨?_, ?_⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, hbV, (hX b hb hadj).1, (hX b hb hadj).2⟩)
    · rintro (hr | ⟨_, _, hn, _⟩ | ⟨hh', _⟩)
      · exact hx (q.red_V _ _ hr).1
      · exact hn (hY b hb hadj)
      · exact hxb hh'
    · rintro (⟨hr, _⟩ | ⟨_, _, hn, _⟩ | ⟨hh', _⟩)
      · exact hx (q.blue_V _ _ hr).1
      · exact hn (hY b hb hadj)
      · exact hxb hh'
  have hψh : Function.update φ h x h = x := Function.update_self _ _ _
  refine ⟨fun b hb => ?_, fun b hb b' hb' hbb => ?_, fun b hb b' hb' hbb => ?_⟩
  · rcases Finset.mem_insert.mp hb with hbh | hb
    · rw [hbh, hψh]
      exact Finset.mem_insert_self _ _
    · rw [hup b hb]; exact k1 b hb
  · rw [Finset.mem_coe, Finset.mem_insert] at hb hb'
    rcases hb with hbh | hb <;> rcases hb' with hbh' | hb'
    · rw [hbh, hbh']
    · rw [hbh, hψh, hup b' hb'] at hbb
      exact absurd hbb.symm (fun e => hx (e ▸ h1 b' hb'))
    · rw [hbh', hψh, hup b hb] at hbb
      exact absurd hbb (fun e => hx (e ▸ h1 b hb))
    · rw [hup b hb, hup b' hb'] at hbb
      exact k2 hb hb' hbb
  · rcases Finset.mem_insert.mp hb with hbh | hb <;> rcases Finset.mem_insert.mp hb' with hbh' | hb'
    · exact absurd (hbh.trans hbh'.symm) hbb
    · rw [hbh, hψh, hup b' hb']
      exact hnew b' hb'
    · rw [hbh', hψh, hup b hb]
      have := hnew b hb
      refine ⟨fun hadj => ?_, fun hadj => ⟨fun hr => ?_, fun hb2 => ?_⟩⟩
      · exact (q.move St x a c).red_symm _ _ (this.1 hadj.symm)
      · exact (this.2 (fun e => hadj e.symm)).1 ((q.move St x a c).red_symm _ _ hr)
      · exact (this.2 (fun e => hadj e.symm)).2 ((q.move St x a c).blue_symm _ _ hb2)
    · rw [hup b hb, hup b' hb']
      exact k3 b hb b' hb' hbb

end EHLifts
