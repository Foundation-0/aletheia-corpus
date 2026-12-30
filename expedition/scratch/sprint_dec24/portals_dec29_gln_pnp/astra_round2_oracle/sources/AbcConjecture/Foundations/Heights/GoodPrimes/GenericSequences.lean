module

public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.LimitSpace.Defs

@[expose] public section

open Filter Topology

namespace AbcFoundations.Heights
namespace Regime
variable {R : Regime} {Q Q' : (ℕ → ℕ) → Prop}

def Generic (R : Regime) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.most, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace Generic

theorem mono (h : R.Generic Q) (imp : ∀ P, Q P → Q' P) : R.Generic Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem and (h : R.Generic Q) (h' : R.Generic Q') : R.Generic fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem of_forall (h : ∀ P, Q P) : R.Generic Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem imp {p : Prop} (h : p → R.Generic Q) : R.Generic fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact of_forall fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.Generic (Q t)) :
    R.Generic fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact of_forall fun _ => isEmptyElim
  obtain ⟨item, onto⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, most, sub⟩ := R.most_diag (fun m => A (item m)) fun m => hA _
  refine ⟨_, most, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := onto t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem ball {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.Generic (Q t)) :
    R.Generic fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem exists_good (h : R.Generic Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.win i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.most ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, win, most, sub⟩ := R.most_diag (fun _ => A) fun _ => hA
  refine ⟨𝒢, win, most, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end Generic

theorem generic_of_mostPrimes {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.mostP, q p) : R.Generic fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.eventually_mostPrimes₂.1 h).and R.most_mem_window, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendsto_J.eventually_ge_atTop 1] with i hi hJ
  have prime : (P i).Prime := (R.prime_and_bounds_of_mem_window hi.2 hJ).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem generic_eventually_mem_window : R.Generic fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i := ⟨_, R.most_mem_window, fun _ h => h⟩

theorem admissible_of_eventually_mem_window {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) : (LimitPlaceIndex.fin P).IsAdmissiblePlace R := by
  have hJ := tendsto_J (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, hJ] with i hi hJ using (R.prime_and_bounds_of_mem_window hi hJ).1.two_le
  · filter_upwards [h, hJ] with i hi hJ
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [LimitPlaceIndex.u, cst, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.prime_and_bounds_of_mem_window hi hJ).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem generic_admissible_prime_place : R.Generic fun P => (LimitPlaceIndex.fin P).IsAdmissiblePlace R := generic_eventually_mem_window.mono fun _ => admissible_of_eventually_mem_window

end Regime
end AbcFoundations.Heights
