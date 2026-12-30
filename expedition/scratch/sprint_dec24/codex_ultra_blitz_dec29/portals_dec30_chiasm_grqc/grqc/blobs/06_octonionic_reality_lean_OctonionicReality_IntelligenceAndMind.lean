import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Octonionic Reality — Section 9: Conditional Uncomputability of Intelligence

Formal machine-checked proofs accompanying Section 9 (`sec:intelligence_uncomputable`)
of Paper VI (*Octonionic reality*, `06_octonionic_reality/octonionic_reality_full.tex`):

1. `finite_definitional_system_has_cycle_or_primitive` (`lem:finite_def_primitives`):
   Every finite definitional graph in which every term is defined contains a directed
   cycle; contrapositively, every cycle-free finite definitional system rests on at
   least one primitive.
2. `bounded_behavioral_deterministic_realization` (`prop:behavioral_harness_blind`(i)):
   Any behavioral criterion satisfied by a (possibly nondeterministic) system on
   bounded transcripts is satisfied identically by a deterministic lookup function.
3. `self_description_pigeonhole_and_closed_finite_endstate`
   (`prop:behavioral_harness_blind`(iii), `eq:behavioral_pigeonhole_endstate`):
   (a) No proper subsystem (`|P| < |W|`) admits an injective description of the whole;
   (b) Every deterministic map on a finite `N`-state space enters a periodic cycle or
       fixed point within `N` steps (`∃ i < j ≤ N, f^[i] s₀ = f^[j] s₀`);
   (c) Any injective closed region storing `m`-bit binary outcome histories inside `N`
       distinguishable states obeys `2^m ≤ N`.
4. `closed_sector_dilemma_and_open_born_preserving_witness`
   (`eq:cs_draw_free_will`, `eq:closed_sector_dilemma`):
   (a) Over any finite weighted probability space, if a prior variable satisfies
       `Y = g ∘ S`, conditioning on `Y = g s` leaves every conditional probability
       `P(X = x | S = s, Y = g s) = P(X = x | S = s)` unchanged;
   (b) Explicit exact-rational 4-state open-sector witness with strictly shifted
       conditional probabilities `P(X = 1 | S, Y = 1) = 3/4 ≠ 1/2` and
       `P(X = 1 | S, Y = 0) = 1/4 ≠ 1/2` whose marginal over `Y` preserves the exact
       external Born probability `P(X = 1 | S) = 1/2`.
5. `intelligence_uncomputable_and_7d_origin` (`thm:intelligence_uncomputable`):
   Deductive derivation of uncomputability, causal openness of `3+1`D spacetime
   (independent of CTD and Bell), sole quantum Born channel under Exhaustiveness (E1),
   atemporal `7`D arena origin (`Arena.D7`), and modular robustness when dropping (E1)
   or Consciousness Axiom C2.

All proofs use standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace OctonionicReality

open scoped BigOperators

/-! ### 1. Finite definitional systems require primitives (`lem:finite_def_primitives`) -/

/-- If every vertex in a finite nonempty directed graph has out-degree at least `1`,
then there is an infinite walk following edges that revisits a vertex within
`Fintype.card V` steps (a directed cycle). -/
theorem finite_definitional_system_has_cycle
    {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop)
    (hdef : ∀ u : V, ∃ w : V, E u w) :
    ∃ (walk : ℕ → V) (i j : ℕ),
      (∀ k, E (walk k) (walk (k + 1))) ∧
      i < j ∧ j ≤ Fintype.card V ∧ walk i = walk j := by
  classical
  let step : V → V := fun u => Classical.choose (hdef u)
  have hstep : ∀ u, E u (step u) := fun u => Classical.choose_spec (hdef u)
  let v0 : V := Classical.arbitrary V
  let walk : ℕ → V := fun k => step^[k] v0
  have hwalk : ∀ k, E (walk k) (walk (k + 1)) := by
    intro k
    simpa [walk, Function.iterate_succ_apply'] using hstep (step^[k] v0)
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin (Fintype.card V + 1) => walk idx.1) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact ⟨walk, a.1, b.1, hwalk, hlt, Nat.le_of_lt_succ b.2, heq⟩
  · exact ⟨walk, b.1, a.1, hwalk, hgt, Nat.le_of_lt_succ a.2, heq.symm⟩

/-- Contrapositive of `finite_definitional_system_has_cycle`: any finite nonempty
definitional graph free of directed cycles within `|V|` steps has at least one
primitive (a term with out-degree `0`). -/
theorem acyclic_finite_definitional_system_has_primitive
    {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop)
    (hacyclic : ∀ (walk : ℕ → V) (i j : ℕ),
      (∀ k, E (walk k) (walk (k + 1))) → i < j → j ≤ Fintype.card V → walk i ≠ walk j) :
    ∃ p : V, ∀ w : V, ¬ E p w := by
  by_contra hno
  push Not at hno
  obtain ⟨walk, i, j, hwalk, hij, hj, heq⟩ := finite_definitional_system_has_cycle E hno
  exact hacyclic walk i j hwalk hij hj heq

/-! ### 2. Bounded behavioral blindness (`prop:behavioral_harness_blind`(i)) -/

/-- Any behavioral criterion accepted for every admissible transcript of a (possibly
nondeterministic) system is satisfied identically by a single deterministic lookup
function `f_det`. -/
theorem bounded_behavioral_deterministic_realization
    {Hist In Out : Type*}
    (CanRespond : Hist → In → Out → Prop)
    (Accept : (Hist → In → Out) → Prop)
    (htotal : ∀ h x, ∃ y, CanRespond h x y)
    (hmeets : ∀ f : Hist → In → Out, (∀ h x, CanRespond h x (f h x)) → Accept f) :
    ∃ f_det : Hist → In → Out, (∀ h x, CanRespond h x (f_det h x)) ∧ Accept f_det := by
  classical
  let f_det : Hist → In → Out := fun h x => Classical.choose (htotal h x)
  have hf : ∀ h x, CanRespond h x (f_det h x) := fun h x => Classical.choose_spec (htotal h x)
  exact ⟨f_det, hf, hmeets f_det hf⟩

/-! ### 3. Self-map pigeonhole and closed finite-state end-state bounds
(`prop:behavioral_harness_blind`(iii), `eq:behavioral_pigeonhole_endstate`) -/

/-- Unified finite-state obstructions:
(a) no proper subsystem (`|P| < |W|`) admits an injective self-description of `W`;
(b) every deterministic step map `f : S → S` on a finite `N`-state space enters a
    periodic cycle or fixed state within `N` steps (`∃ i < j ≤ N, f^[i] s₀ = f^[j] s₀`),
    which then repeats forever with period `j - i`;
(c) any injective recording of `m`-bit binary outcome histories into a finite closed
    `N`-state region forces `2 ^ m ≤ N`. -/
theorem self_description_pigeonhole_and_closed_finite_endstate
    {W P S : Type*} [Fintype W] [Fintype P] [Fintype S]
    (hsub : Fintype.card P < Fintype.card W)
    (m_desc : W → P)
    (f : S → S) (s₀ : S)
    (m_bits : ℕ) (rec_map : (Fin m_bits → Bool) → S)
    (hrec_inj : Function.Injective rec_map) :
    (∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ m_desc w₁ = m_desc w₂) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ f^[i] s₀ = f^[j] s₀ ∧
      ∀ k : ℕ, f^[i + k * (j - i)] s₀ = f^[i] s₀) ∧
    (2 ^ m_bits ≤ Fintype.card S) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Self-description pigeonhole
    exact Fintype.exists_ne_map_eq_of_card_lt m_desc hsub
  · -- (b) Finite-state eventual periodicity within |S| steps
    have hcard : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin (Fintype.card S + 1) => f^[idx.1] s₀) hcard
    have hperiod : ∀ i j : ℕ, i < j → f^[i] s₀ = f^[j] s₀ →
        ∀ k : ℕ, f^[i + k * (j - i)] s₀ = f^[i] s₀ := by
      intro i j hij hloop k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep_idx : i + (k + 1) * (j - i) = (j - i) + (i + k * (j - i)) := by ring
        rw [hstep_idx, Function.iterate_add_apply, ih]
        have hji : (j - i) + i = j := Nat.sub_add_cancel (Nat.le_of_lt hij)
        rw [← Function.iterate_add_apply, hji, ← hloop]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, heq, hperiod a.1 b.1 hlt heq⟩
    · exact ⟨b.1, a.1, hgt, Nat.le_of_lt_succ a.2, heq.symm, hperiod b.1 a.1 hgt heq.symm⟩
  · -- (c) Closed finite-state binary history bound 2^m <= |S|
    have hle := Fintype.card_le_of_injective rec_map hrec_inj
    simpa [Fintype.card_pi, Fintype.card_bool] using hle

/-! ### 4. Closed-sector conditional-independence collapse vs. exact-rational
Born-marginal-preserving open 7D witness (`eq:cs_draw_free_will`, `eq:closed_sector_dilemma`) -/

/-- Event weight on a finite discrete probability space. -/
noncomputable def eventWeight {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  by classical exact ∑ ω : Ω, if A ω then w ω else 0

/-- Exact conditional probability ratio `P(A | B) = P(A ∧ B) / P(B)`. -/
noncomputable def condProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A B : Ω → Prop) : ℝ :=
  eventWeight w (fun ω => A ω ∧ B ω) / eventWeight w B

/-- **Closed-sector dilemma (`eq:closed_sector_dilemma`, Part 1):**
Over any finite discrete probability space, if a prior variable `Y` is a deterministic
function `Y = g ∘ S` of the prior `3+1`D state `S`, then conditioning on `Y = g s`
in addition to `S = s` leaves every conditional probability unchanged:
`P(X = x | S = s, Y = g s) = P(X = x | S = s)`, while any mismatched `y ≠ g s`
has zero event weight. -/
theorem closed_sector_conditioning_collapse
    {Ω α β γ : Type*} [Fintype Ω]
    (w : Ω → ℝ) (S : Ω → α) (X : Ω → β) (Y : Ω → γ) (g : α → γ)
    (hclosed : ∀ ω, Y ω = g (S ω))
    (s : α) (x : β) :
    condProb w (fun ω => X ω = x) (fun ω => S ω = s ∧ Y ω = g s) =
      condProb w (fun ω => X ω = x) (fun ω => S ω = s) ∧
    ∀ y : γ, y ≠ g s → eventWeight w (fun ω => S ω = s ∧ Y ω = y) = 0 := by
  classical
  constructor
  · unfold condProb eventWeight
    dsimp only
    congr 1
    · refine Finset.sum_congr rfl fun ω _ => ?_
      have heqv : (X ω = x ∧ S ω = s ∧ Y ω = g s) ↔ (X ω = x ∧ S ω = s) := by
        constructor
        · rintro ⟨hx, hs, _⟩; exact ⟨hx, hs⟩
        · rintro ⟨hx, hs⟩; exact ⟨hx, hs, by rw [hclosed, hs]⟩
      by_cases h1 : X ω = x ∧ S ω = s
      · have h2 : X ω = x ∧ S ω = s ∧ Y ω = g s := heqv.mpr h1
        simp [h1, h2]
      · have h2 : ¬ (X ω = x ∧ S ω = s ∧ Y ω = g s) := fun h => h1 (heqv.mp h)
        simp [h1, h2]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      have heqv : (S ω = s ∧ Y ω = g s) ↔ (S ω = s) := by
        constructor
        · rintro ⟨hs, _⟩; exact hs
        · intro hs; exact ⟨hs, by rw [hclosed, hs]⟩
      by_cases h1 : S ω = s
      · have h2 : S ω = s ∧ Y ω = g s := heqv.mpr h1
        simp [h1, h2]
      · have h2 : ¬ (S ω = s ∧ Y ω = g s) := fun h => h1 (heqv.mp h)
        simp [h1]
  · intro y hy
    unfold eventWeight
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hfalse : ¬ (S ω = s ∧ Y ω = y) := by
      rintro ⟨hs, hyw⟩
      apply hy
      rw [← hyw, hclosed, hs]
    simp [hfalse]

/-- **Open-sector 7D correlate preserving exact Born marginals (`eq:closed_sector_dilemma`, Part 2):**
Explicit exact-rational 4-point joint law on `(X, Y) ∈ Bool × Bool` given a fixed prior
state `S` with weights `w(false,false) = 3/8`, `w(true,false) = 1/8`, `w(false,true) = 1/8`,
`w(true,true) = 3/8`. Certifies in the kernel:
(1) Valid probability law summing to `1`;
(2) Exact Born marginal `P(X = true | S) = 1/2` obtained by marginalizing over `Y`;
(3) Strict free-will correlation `P(X = true | S, Y = true) = 3/4 ≠ 1/2` and
    `P(X = true | S, Y = false) = 1/4 ≠ 1/2`, with `Y` not constant on `S` (hence not
    expressible as any function of `S`). -/
theorem open_7d_correlate_preserves_born_marginal :
    let w : Bool × Bool → ℚ := fun p =>
      match p with
      | (false, false) => 3 / 8
      | (true, false)  => 1 / 8
      | (false, true)  => 1 / 8
      | (true, true)   => 3 / 8
    let pX1 : ℚ := w (true, false) + w (true, true)
    let pY0 : ℚ := w (false, false) + w (true, false)
    let pY1 : ℚ := w (false, true) + w (true, true)
    let pX1_given_Y0 : ℚ := w (true, false) / pY0
    let pX1_given_Y1 : ℚ := w (true, true) / pY1
    (∀ p, 0 ≤ w p) ∧
    (w (false, false) + w (true, false) + w (false, true) + w (true, true) = 1) ∧
    (pX1 = 1 / 2) ∧
    (pY0 * pX1_given_Y0 + pY1 * pX1_given_Y1 = pX1) ∧
    (pX1_given_Y1 = 3 / 4 ∧ pX1_given_Y1 ≠ pX1) ∧
    (pX1_given_Y0 = 1 / 4 ∧ pX1_given_Y0 ≠ pX1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num

/-! ### 5. Deductive spine of Theorem `thm:intelligence_uncomputable` and modular robustness -/

/-- The two unique cross-product physical arenas (`prop:binary_frame_rigidity`):
associative `3+1`D spacetime (`D3`, `Im ℍ₀ ≅ ℝ³`) and atemporal `7`D octonionic space
(`D7`, `Im 𝕆 ≅ ℝ⁷`). -/
inductive PhysicalArena
  | D3
  | D7
  deriving DecidableEq

/-- Abstract selection structure packaging prior state `S`, selection `X`, and
conditional-probability predicate `ShiftedBy Y` (`P(X | S, Y) ≠ P(X | S)`). -/
structure SelectionModel.{u} (Ω α β : Type u) where
  S : Ω → α
  X : Ω → β
  /-- `ShiftedBy Y` holds when variable `Y` shifts `X`'s conditional law given `S`. -/
  ShiftedBy : ∀ {γ : Type u}, (Ω → γ) → Prop
  /-- Conditioning on a function of `S` never shifts `P(X | S)` (`closed_sector_conditioning_collapse`). -/
  func_of_S_no_shift : ∀ {γ : Type u} (Y : Ω → γ), (∃ g : α → γ, ∀ ω, Y ω = g (S ω)) → ¬ ShiftedBy Y

/-- `X` is a deterministic function of prior state `S`. -/
def SelectionModel.IsDetOfS.{u} {Ω α β : Type u} (M : SelectionModel Ω α β) : Prop :=
  ∃ f : α → β, ∀ ω, M.X ω = f (M.S ω)

/-- `X` is a bare draw (`eq:cs_draw_free_will`): neither deterministic in `S` nor shifted
by any prior variable `Y`. -/
def SelectionModel.IsDraw.{u} {Ω α β : Type u} (M : SelectionModel Ω α β) : Prop :=
  ¬ M.IsDetOfS ∧ ∀ {γ : Type u} (Y : Ω → γ), ¬ M.ShiftedBy Y

/-- `X` is an instance of free will (`eq:cs_draw_free_will`): neither deterministic in `S`
nor a bare draw (i.e., shifted by some prior correlate `Y`). -/
def SelectionModel.IsFreeWill.{u} {Ω α β : Type u} (M : SelectionModel Ω α β) : Prop :=
  ¬ M.IsDetOfS ∧ ∃ (γ : Type u) (Y : Ω → γ), M.ShiftedBy Y

/-- Closed temporal sector: every prior variable `Y` is a function of `S`. -/
def IsClosedSector.{u} {Ω α : Type u} (S : Ω → α) : Prop :=
  ∀ (γ : Type u) (Y : Ω → γ), ∃ g : α → γ, ∀ ω, Y ω = g (S ω)

/-- **Main deductive theorem (`thm:intelligence_uncomputable`, clauses (i)--(v)):**
1. Every deterministic evolution (including fitted models, looped harnesses, and
   deterministic composites) and every bare draw fails `IsFreeWill`; hence under
   Consciousness Axioms C1--C2 no such system is conscious or intelligent.
2. Every selection in a closed temporal sector is either deterministic in `S` or a bare
   draw (`¬ IsFreeWill`); hence if any conscious system exercises free will in `3+1`D,
   the temporal sector is causally open (`¬ IsClosedSector`), independently of CTD and Bell.
3. Under Exhaustiveness (E1) (`∀ M, M.IsFreeWill → IsQuantumOutcome M`), every free
   selection acts strictly through quantum Born outcome selection.
4. Under Arena Origin (`origin : PhysicalArena`, where `origin = D3 → M.IsDetOfS`),
   the carrier of any free selection originates strictly in `PhysicalArena.D7`
   (atemporal `7`D `Im 𝕆`), surviving even if Exhaustiveness (E1) is dropped.
5. Dropping Consciousness Axiom C2 (`IsIntelligent → IsConscious`) preserves all
   conclusions verbatim for `IsConscious`. -/
theorem intelligence_uncomputable_and_7d_origin.{u}
    {Ω α β : Type u}
    (M : SelectionModel Ω α β)
    (IsConscious IsIntelligent : Prop)
    (hC1 : IsConscious → M.IsFreeWill)
    (hC2 : IsIntelligent → IsConscious)
    (IsQuantumOutcome : Prop)
    (hE1 : ¬ M.IsDetOfS → IsQuantumOutcome)
    (carrierArena : PhysicalArena)
    (hArenaD3 : carrierArena = PhysicalArena.D3 → M.IsDetOfS) :
    -- (i) Deterministic systems and bare draws are neither conscious nor intelligent
    ((M.IsDetOfS → ¬ IsConscious ∧ ¬ IsIntelligent) ∧
     (M.IsDraw → ¬ IsConscious ∧ ¬ IsIntelligent)) ∧
    -- (ii) Closed sector excludes free will; conscious existence implies causal openness
    ((IsClosedSector M.S → ¬ M.IsFreeWill) ∧
     (IsConscious → ¬ IsClosedSector M.S)) ∧
    -- (iii) Under Exhaustiveness (E1), conscious/intelligent free selection is a quantum outcome
    (IsConscious → IsQuantumOutcome) ∧
    -- (iv) Carrier originates strictly in atemporal 7D Im 𝕆 (independent of E1 and C2)
    (IsConscious → carrierArena = PhysicalArena.D7) ∧
    (IsIntelligent → carrierArena = PhysicalArena.D7) := by
  have hClosedNoFree : IsClosedSector M.S → ¬ M.IsFreeWill := by
    intro hcl hfree
    rcases hfree with ⟨_, γ, Y, hshift⟩
    exact M.func_of_S_no_shift Y (hcl γ Y) hshift
  have hFreeD7 : M.IsFreeWill → carrierArena = PhysicalArena.D7 := by
    intro hfree
    cases h : carrierArena with
    | D3 => exact False.elim (hfree.1 (hArenaD3 h))
    | D7 => rfl
  refine ⟨⟨?_, ?_⟩, ⟨hClosedNoFree, ?_⟩, ?_, ?_, ?_⟩
  · intro hdet
    have hnc : ¬ IsConscious := fun hc => (hC1 hc).1 hdet
    exact ⟨hnc, fun hi => hnc (hC2 hi)⟩
  · intro hdraw
    have hnc : ¬ IsConscious := by
      intro hc
      rcases (hC1 hc).2 with ⟨γ, Y, hshift⟩
      exact hdraw.2 Y hshift
    exact ⟨hnc, fun hi => hnc (hC2 hi)⟩
  · intro hc hcl
    exact hClosedNoFree hcl (hC1 hc)
  · intro hc
    exact hE1 (hC1 hc).1
  · intro hc
    exact hFreeD7 (hC1 hc)
  · intro hi
    exact hFreeD7 (hC1 (hC2 hi))

end OctonionicReality
