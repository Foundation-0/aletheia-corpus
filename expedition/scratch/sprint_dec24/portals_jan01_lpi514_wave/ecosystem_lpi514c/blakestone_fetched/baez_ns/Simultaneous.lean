import OAI.Analysis.FixedPoint.Cubical.Schauder
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two steps in the argument for simultaneous first events

The hypotheses of the radial bound are scalar estimates. The last result
includes the compact-map fixed point argument on a closed convex set
and all the clipping conditions. The PDE assertions furnishing those
hypotheses are proved in the written argument.
-/

noncomputable section
open Filter Topology Set
namespace Simultaneous

/-- The annuli may become arbitrarily thin. The price doubles at each
step, while the coefficient of the next unknown is a quarter. Only a bound
on this one time interval is required for the error at the last radius. -/
theorem radial_estimate (F : ℕ → ℝ) (A B U : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (bound : ∀ j, F j ≤ U)
    (step : ∀ j, F j ≤ A + B * 2^j + F (j+1)/4) :
    F 0 ≤ 4*A/3 + 2*B := by
  have it (n : ℕ) : ∀ j : ℕ, F j ≤ 4*A/3 + 2*B*2^j + (1/4 : ℝ)^n * U := by
    induction n with
    | zero =>
      intro j
      rw [pow_zero, one_mul]
      have : 0 ≤ 2*B*2^j := by positivity
      linarith [bound j]
    | succ n ih =>
      intro j
      have h := ih (j+1)
      rw [pow_succ] at h ⊢
      linarith only [h, step j]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_const U
  have goal := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := F 0))
    (hlim.const_add (4*A/3 + 2*B)) (Eventually.of_forall fun n => by
      simpa only [pow_zero, mul_one] using it n 0)
  simpa only [zero_mul, add_zero] using goal

/-- No constant used to close the small-exterior estimate can grow with
the index of the time interval. -/
theorem every_interval (E : ℕ → ℝ) (ε A B L : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (budget : L * (4*A/3 + 2*B) ≤ ε)
    (step : ∀ n, (∀ k < n, E k ≤ ε) →
        ∃ (F : ℕ → ℝ) (U : ℝ), E n ≤ L * F 0 ∧
          (∀ j, F j ≤ U) ∧ (∀ j, F j ≤ A + B * 2^j + F (j+1)/4)) :
    ∀ n, E n ≤ ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨F, U, h, hu, hs⟩ := step n ih
    exact h.trans ((mul_le_mul_of_nonneg_left
      (radial_estimate F A B U ha hb hu hs) hl).trans budget)

section CompactMap
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Extend the compact convex theorem to a continuous self-map with
relatively compact image on a closed convex subset of a Banach space. -/
theorem compact_map {D : Set Z} (hne : D.Nonempty) (hcl : IsClosed D) (hcv : Convex ℝ D)
    (F : D → D) (hcont : Continuous F)
    (hpre : TotallyBounded (range fun x => (F x).val)) :
    ∃ x, F x = x := by
  let S := range fun x => (F x).val
  let K := closure (convexHull ℝ S)
  have sub : K ⊆ D := closure_minimal
    (convexHull_min (range_subset_iff.mpr fun x => (F x).property) hcv) hcl
  have image (x : D) : (F x).val ∈ K :=
    subset_closure (subset_convexHull ℝ S (mem_range_self x))
  have hK : IsCompact K := hpre.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hcK : Convex ℝ K := (convex_convexHull ℝ S).closure
  obtain ⟨x₀, hx₀⟩ := hne
  have hnK : K.Nonempty := ⟨_, image ⟨x₀, hx₀⟩⟩
  let inc : K → D := fun x => ⟨x.val, sub x.property⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  let f : K → K := fun x => ⟨(F (inc x)).val, image (inc x)⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (hcont.comp hi)).subtype_mk _
  obtain ⟨x, h⟩ := OAI.Analysis.FixedPoint.Cubical.schauder_fixed_point hnK hcK hK hf
  exact ⟨inc x, Subtype.ext (congrArg (fun z : K => z.val) h)⟩

private theorem clip_zero {l u x d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (left : x = l → d < 0) (right : x = u → 0 < d)
    (fixed : min u (max l (x - d)) = x) : d = 0 := by
  rcases lt_trichotomy d 0 with h | h | h
  · have hx : x < u := lt_of_le_of_ne hu (fun e => (not_lt.mpr h.le) (right e))
    have key : x < min u (max l (x - d)) :=
      lt_min hx (lt_of_lt_of_le (by linarith : x < x - d) (le_max_right _ _))
    exact (ne_of_lt key fixed.symm).elim
  · exact h
  · have hx : l < x := lt_of_le_of_ne hl (fun e => (not_lt.mpr h.le) (left e.symm))
    have key : min u (max l (x - d)) < x :=
      lt_of_le_of_lt (min_le_right _ _) (max_lt hx (by linarith))
    exact (ne_of_lt key fixed).elim

variable {ι : Type*} [Fintype ι]

/-- Solve all finite target equations and the auxiliary path equation
at once. There is no uniqueness or continuous selection hypothesis for
fixed points of the auxiliary problem at individual parameters. -/
theorem joint_target (a b : ι → ℝ) (hab : a ≤ b)
    (P : Set Z) (hp : P.Nonempty) (hc : IsClosed P) (hv : Convex ℝ P)
    (error : ↥(Icc a b ×ˢ P) → ι → ℝ) (output : ↥(Icc a b ×ˢ P) → Z)
    (he : Continuous error) (ho : Continuous output)
    (small : ∀ x, output x ∈ P) (pre : TotallyBounded (range output))
    (left : ∀ x i, x.val.1 i = a i → error x i < 0)
    (right : ∀ x i, x.val.1 i = b i → 0 < error x i) :
    ∃ x, output x = x.val.2 ∧ ∀ i, error x i = 0 := by
  let D := Icc a b ×ˢ P
  let g (x : D) (i : ι) := min (b i) (max (a i) (x.val.1 i - error x i))
  have hg : Continuous g := by
    refine continuous_pi (fun i => ?_)
    have hxi : Continuous (fun x : D => x.val.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    exact continuous_const.min (continuous_const.max
      (hxi.sub ((continuous_apply i).comp he)))
  have hi (x : D) : g x ∈ Icc a b :=
    ⟨fun i => le_min (hab i) (le_max_left _ _), fun _ => min_le_left _ _⟩
  let F : D → D := fun x => ⟨(g x, output x), hi x, small x⟩
  have hF : Continuous F := (hg.prodMk ho).subtype_mk _
  have hsub : (range fun x => (F x).val) ⊆ Icc a b ×ˢ closure (range output) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨hi x, subset_closure (mem_range_self x)⟩
  have hpre : TotallyBounded (range fun x => (F x).val) :=
    ((isCompact_Icc (a := a) (b := b)).prod
      (pre.closure.isCompact_of_isClosed isClosed_closure)).totallyBounded.subset hsub
  obtain ⟨x, hx⟩ := compact_map ((nonempty_Icc.mpr hab).prod hp) (isClosed_Icc.prod hc)
    ((convex_Icc a b).prod hv) F hF hpre
  refine ⟨x, congrArg (fun z : D => z.val.2) hx, fun i =>
    clip_zero (x.property.1.1 i) (x.property.1.2 i) (left x i) (right x i) ?_⟩
  exact congrArg (fun z : D => z.val.1 i) hx

end CompactMap

#print axioms radial_estimate
#print axioms every_interval
#print axioms compact_map
#print axioms joint_target
end Simultaneous
end
