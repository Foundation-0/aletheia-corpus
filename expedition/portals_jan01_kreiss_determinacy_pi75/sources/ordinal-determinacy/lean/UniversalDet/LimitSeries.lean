import UniversalDet.LimitBase

/-!
# The external stage sequence and the induction interface

The sequence is constructed even for a formula whose successor operation
has no closure properties. The induction principle then requires exactly
the missing successor proof at each time. Its premises do not include a
restoration at the time being treated.

The small-approximation test only needs to hold on subsets from D t.
A larger restoration world is unnecessary as an object in the sequence.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

def series (K : Z) (φ : Rule) (a : Ord) : Z :=
  Ordinal.limitRecOn (motive := fun _ => Z) a K
    (fun _ M => M.sep fun x => Holds M φ (fun _ => x))
    (fun t _ prev => K.sep fun x => ∀ i, ∀ hi : i < t, x ∈ prev i hi)

variable {Ω : Cardinal.{0}} {K : Z} {D : Ord → Z} {a t : Ord} {φ : Rule}

theorem series_zero : series K φ 0 = K := by
  rw [series,Ordinal.limitRecOn_zero]

theorem series_step (t : Ord) (x : Z) :
    x ∈ series K φ (t+1) ↔ x ∈ series K φ t ∧ Holds (series K φ t) φ (fun _ => x) := by
  rw [series,Ordinal.limitRecOn_add_one,mem_sep]
  rfl

theorem series_limit (lim : IsSuccLimit t) (x : Z) :
    x ∈ series K φ t ↔ ∀ i < t, x ∈ series K φ i := by
  rw [series,Ordinal.limitRecOn_limit _ _ _ _ lim,mem_sep]
  change (x ∈ K ∧ ∀ i < t, x ∈ series K φ i) ↔ _
  exact and_iff_right_of_imp fun h => (series_zero (K := K) (φ := φ)) ▸ h 0 lim.pos

theorem series_build (K : Z) (φ : Rule) (a : Ord) : Build (series K φ) φ a :=
  ⟨fun i _ => series_step i, fun _ _ lim => series_limit lim⟩

/-- A separate restoration for each successor suffices here. -/
def Success (Ω : Cardinal.{0}) (D : Ord → Z) (t : Ord) : Prop :=
  Stage Ω (D (t+1)) ∧ ∃ d < Ω.ord, Approx.Property (D t) (D (t+1)) d

theorem success_of_ambient (s : Stage Ω (D (t+1))) {W : Z} (sub : D t ⊆ W)
    {d : Ord} (hd : d < Ω.ord) (p : Approx.Property W (D (t+1)) d) :
    Success Ω D t :=
  ⟨s,d,hd,fun A hA => p A (sub hA)⟩

def bound (Ω : Cardinal.{0}) (D : Ord → Z) (t : Ord) : Ord := by
  classical
  exact if h : Success Ω D t then h.2.choose else 0

theorem bound_spec (h : Success Ω D t) : bound Ω D t < Ω.ord ∧
    Approx.Property (D t) (D (t+1)) (bound Ω D t) := by
  rw [bound,dite_eq_left h]
  exact h.2.choose_spec

/-- Inductive data at a time a, before the successor argument at a. -/
structure Ready (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord) : Prop where
  stage : ∀ b ≤ a, Stage Ω (D b)
  earlier : ∀ t < a, Success Ω D t

theorem Ready.segment (h : Ready Ω D a) (s : Build D φ a) :
    Segment (D 0) D (bound Ω D) a where
  start := rfl
  descend := fun _ _ i j => s.descend i j
  model := fun b hb => (h.stage b hb).model
  limit := s.limit
  earlier := by
    intro t ht
    have u := h.earlier t ht
    have spec := bound_spec u
    exact ⟨fun β hb => u.1.model.rank_mem (u.1.ords _ (hb.trans spec.1)),
      D t,fun _ hx => hx,spec.2⟩

/-- The bookkeeping induction. Instantiation still needs the actual
successor theorem for a fixed rule φ, including its approximation bound. -/
theorem induction (hΩ : Ω.IsInaccessible)
    (build : ∀ i < Ω.ord, Build D φ i) (base : Stage Ω (D 0))
    (step : ∀ i < Ω.ord, Ready Ω D i → Success Ω D i) :
    ∀ i < Ω.ord, Ready Ω D i := by
  intro i hi
  induction i using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun _ h => (le_bot_iff.mp h).symm ▸ base,
      fun _ h => False.elim (not_lt_of_ge bot_le h)⟩
  | add_one i ih =>
    have hi' := (lt_succ i).trans hi
    have prior := ih hi'
    have now := step i hi' prior
    constructor
    · intro j hj
      rcases hj.eq_or_lt with rfl | lt
      · exact now.1
      · exact prior.stage _ (lt_succ_iff.mp lt)
    · intro j hj
      rcases (lt_succ_iff.mp hj).eq_or_lt with rfl | lt
      · exact now
      · exact prior.earlier _ lt
  | limit i lim ih =>
    have prior (j : Ord) (hj : j < i) := ih j hj (hj.trans hi)
    have stages (j : Ord) (hj : j < i) := (prior j hj).stage j le_rfl
    constructor
    · intro j hj
      rcases hj.eq_or_lt with rfl | lt
      · exact (build _ hi).limit_stage hΩ hi lim stages
      · exact stages j lt
    · exact fun j hj => step j (hj.trans hi) (prior j hj)

theorem series_ready (hΩ : Ω.IsInaccessible) (φ : Rule)
    (step : ∀ i < Ω.ord, Ready Ω (series (vonNeumann Ω.ord) φ) i →
      Success Ω (series (vonNeumann Ω.ord) φ) i) :
    ∀ i < Ω.ord, Ready Ω (series (vonNeumann Ω.ord) φ) i :=
  induction hΩ (fun i _ => series_build _ φ i) (series_zero.symm ▸ base_stage hΩ) step

end
end UniversalDet.Limit
