import Revised.Extras.Payoff

/-! Fixed tagged alphabets in a transitive ZF + DC model. The first
alphabet is the designated player's, with no size restriction. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

theorem fixed_alphabets (m : ModelsZF D) (dc : DC D) (hc : C ∈ D) (alive : C.Nonempty)
    (hb : B ∈ CountableIn D B) (ne : B.Nonempty) (ha : A ∈ D) (b : Seat) :
    let X := arena C B
    let P := payoff D X A b (tagged 0 C) (tagged 1 B)
    IsPayoff D X P ∧ FirstIllegal D X P b (tagged 0 C) (tagged 1 B) ∧
    (∀ x : Play (Letter X), playZ x ∈ D →
      (∀ i, Legal b (tagged 0 C) (tagged 1 B) i (x i).val) → (playZ x ∈ P ↔ playZ x ∈ A)) ∧
    (Weak.Can D X P b →
      ∃ s : Strategy (Letter X), strategyZ s ∈ D ∧ (∀ l, (s l).val ∈ tagged 0 C) ∧
        (∀ x, playZ x ∈ D → Follows b s x → Companion.Outcome b P (playZ x)) ∧
        ∀ x, playZ x ∈ D → Follows b s x →
          (∀ i, turn i ≠ b → (x i).val ∈ tagged 1 B) → Companion.Outcome b A (playZ x)) := by
  have k := (countable_parts hb).1
  refine ⟨payoff_mem m (arena_mem m hc k) (tag_mem m hc 0) (tag_mem m k 1) ha b,
    first_illegal m,fun _ h l => payoff_legal m h l,?_⟩
  intro win
  obtain ⟨s,hs,t,w⟩ := tagged_winner m dc hc alive hb ne (first_illegal m) win
  refine ⟨s,hs,t,w,?_⟩
  intro x h f l
  have e : ∀ i, Legal b (tagged 0 C) (tagged 1 B) i (x i).val := by
    intro i
    exact ⟨fun q => by rw [f i q]; exact t _,l i⟩
  have hit := payoff_legal (A := A) m h e
  have v := w x h f
  cases b with
  | first => exact hit.mp v
  | second => exact (not_congr hit).mp v

theorem countable (m : ModelsZF D) (dc : DC D) (h : X ∈ CountableIn D X)
    (a : Weak.Can D X A b) : Companion.Wins D X A b := by
  obtain ⟨s,hs,p⟩ := win_against m dc (countable_parts h).1 h a
  exact ⟨s,hs,fun x t f => p x t f (fun i _ => (x i).property)⟩

theorem ad (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Boundary.AD D := by
  have h := omega_small m (X := omegaZ) (fun _ t => t)
  intro S s
  exact (ta _ m.omega_mem ⟨_,natZ_in_omega 0⟩ S s).imp (countable m dc h) (countable m dc h)

/- Independent checks of the transcript quantifiers and the two
different legal alphabets, including the internal strategy graph. -/
example (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (h : B ∈ CountableIn D X) (w : Program D X) (b : Seat) :
    ∃ t : Strategy (Letter X), strategyZ t ∈ D ∧
      ∀ x, playZ x ∈ D → Follows b t x → (∀ i, turn i ≠ b → (x i).val ∈ B) →
        ∃ r : Play (Letter w.state), playZ r ∈ D ∧ r 0 = w.start ∧ ∀ n,
          (turn n = b → pair (r (n+1)).val (x n).val ∈ w.ask (prefixAt x n) (r n)) ∧
          (turn n ≠ b → r (n+1) = r n) :=
  eliminate m dc hx h w b

example {w : Program D X} (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (p : FirstIllegal D X A b C B) (w₀ : w.Wins b A)
    {x : Play (Letter X)} {r : Play (Letter w.state)} {n : ℕ}
    (h : Through w b x r n) (l : ∀ i < n, Legal b C B i (x i).val)
    (t : turn n = b) (q : pair (r (n+1)).val (x n).val ∈ w.ask (prefixAt x n) (r n)) :
    (x n).val ∈ C :=
  allowed_legal m dc hx p w₀ h l t q

example (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (h : B ∈ CountableIn D X) (u : B.Nonempty) (c : C ∈ D)
    (sub : C ⊆ X) (v : C.Nonempty)
    (p : FirstIllegal D X A b C B) (a : Weak.Can D X A b) :
    ∃ t : Strategy (Letter X), strategyZ t ∈ D ∧
      (∀ l, (t l).val ∈ C) ∧
        ∀ x, playZ x ∈ D → Follows b t x → Companion.Outcome b A (playZ x) :=
  ordinary m dc hx h u c sub v p a

example (m : ModelsZF D) (dc : DC D) (hc : C ∈ D) (c : C.Nonempty)
    (h : B ∈ CountableIn D B) (u : B.Nonempty)
    (p : FirstIllegal D (arena C B) A b (tagged 0 C) (tagged 1 B))
    (a : Weak.Can D (arena C B) A b) :
    ∃ t : Strategy (Letter (arena C B)), strategyZ t ∈ D ∧
      (∀ l, (t l).val ∈ tagged 0 C) ∧
      ∀ x, playZ x ∈ D → Follows b t x → Companion.Outcome b A (playZ x) :=
  tagged_winner m dc hc c h u p a

example (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∀ S, IsPayoff D omegaZ S →
      Companion.Wins D omegaZ S .first ∨ Companion.Wins D omegaZ S .second :=
  ad m dc ta

end
end UniversalDet.Revised.Extras
