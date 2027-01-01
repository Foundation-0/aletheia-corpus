import HarnessLisp.WidthProduct
import HarnessLisp.WidthVisits
import HarnessLisp.WidthGeneration

/-! A sharp interface bound and its limitations. The comparison class
    does not assume the stateful completeness axiom of the preprint. -/
namespace HarnessLisp.Width
open Unmarked Recovery RichTree RichTree.X

variable {M : System} {k : Nat}

/-- A trace supplies a single generator. No nonempty value sort can
    be generated from zero values using the call relation alone. -/
theorem rank_one (h : Feasible M k) :
    (∃ a : M.X, Generates M (fun _ : Fin 1 => a)) ∧
    ∀ n (seed : Fin n → M.X), Generates M seed → 1 ≤ n := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.seed, c.generates⟩, fun _ _ g => g.positive ⟨c.seed⟩⟩

/-- The image of one value determines the images of every program,
    argument, return value and snapshot. This does not assert that
    an arbitrary proposed image extends to a homomorphism. -/
theorem generator : ∃ a : T.X, Generates T (fun _ : Fin 1 => a) ∧
    ∀ (N : System) (f g : Hom T N), f.code a = g.code a → f = g := by
  obtain ⟨a, h⟩ := (rank_one upper).1
  exact ⟨a, h, fun _ _ _ e => h.hom_ext (fun _ => e)⟩

/-- The lower bound uses only partial universality on readable data. -/
theorem bound (u : Universal M) (h : Feasible M k) : 3 ≤ k :=
  lower (obstruction u).1 (obstruction u).2 (resumable h)

/-- The reference attains the bound even among machines that are only
    required to be universal on readable data. -/
theorem least : Candidate T ∧ Minimum T 3 ∧
    ∀ M : System, Universal M → ∀ k, Feasible M k → 3 ≤ k :=
  ⟨reference, ⟨upper, fun _ h => bound reference.1 h⟩, fun _ u _ h => bound u h⟩

/-- A synchronous product attains the same minimum in a different
    isomorphism class. -/
theorem tie : Candidate Product.D ∧ Minimum Product.D 3 ∧ ¬ Nonempty (Iso Product.D T) :=
  ⟨product, ⟨product_upper, fun _ h => bound product.1 h⟩, Product.different⟩

/-- Even if visits are restricted to successes and scheduling is
    unrestricted between observations, the reference still needs three. -/
theorem relaxed : Visits T 3 ∧ ∀ k, Visits T k → 3 ≤ k := by
  refine ⟨visits upper, fun _ v => visits_lower ⟨nil, cell nil nil, ?_⟩
    ⟨keep, seq keep keep, ?_, fun _ _ => Use.keep,
      fun _ _ => Use.seq (p := keep) (q := keep) Use.keep Use.keep⟩ v⟩
  · intro h
    cases h
  · change keep ≠ seq keep keep
    decide

/-- Only the following corollaries need the earlier categoricity result. -/
theorem complete_minimum (h : UniversalHarness.Complete M) : Minimum M 3 := by
  obtain ⟨e⟩ := UniversalIso.necessity h
  exact (minimum_iff e).mpr least.2.1

theorem equal_cost {C : Type} (cost : System → C)
    (inv : ∀ {A B : System}, Iso A B → cost A = cost B)
    (h : UniversalHarness.Complete M) : cost M = cost T := by
  obtain ⟨e⟩ := UniversalIso.necessity h
  exact inv e

end HarnessLisp.Width
