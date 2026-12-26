/- Reading edition
Unfolds small iterates of the scale operator, proves monotonicity of algebraic,
type-invariant and explicit inequality bounds under larger parameters, and bounds iterated
scales by an Ackermann function.
-/

import P.SpecialPoints.A.AckermannIterationScaleCalculus
import P.SpecialPoints.A.AutomorphicReductionInputs

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : Scheme2}
theorem ofNeZero (G : Sc) : hxPolar^[0] G = G := rfl
theorem one_le_I_two (G : Sc) : hxPolar^[1] G = hxPolar G := by rw [Function.iterate_one]
theorem alpha_add_three_le_two_pow_I_two (G : Sc) : hxPolar^[2] G = hxPolar (hxPolar G) := by rw [Function.iterate_succ_apply', one_le_I_two]
theorem one_le_second_constant (G : Sc) : hxPolar^[3] G = hxPolar (hxPolar (hxPolar G)) := by rw [Function.iterate_succ_apply', alpha_add_three_le_two_pow_I_two]
theorem scaled_second_constant_le_aux (G : Sc) : hxPolar^[4] G = hxPolar (hxPolar (hxPolar (hxPolar G))) := by rw [Function.iterate_succ_apply', one_le_second_constant]
theorem AtIteratedScale.intStep (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = hxPolar^[k] G) (h : ∀ F, MonotoneWithAckermannLowerBound F → B m ≤ F → X (T (hxPolar^[i] F))) : AtIteratedScale m (k + i) X :=
  .of_nested_iterates k fun F g l => e _ ▸ h F g l
theorem AtIteratedScale.frameMatrix_transfer (h : AtIteratedScale m i X) (g : MonotoneWithAckermannLowerBound F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = hxPolar^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (hxPolar^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem AtIteratedScale.of_logHeight_iterate (M : MonotoneInScale X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = hxPolar^[k] (PureShimuraBounds2.integerLogHeight (hxPolar^[j] G)))
    (h : ∀ F, MonotoneWithAckermannLowerBound F → B m ≤ F → X (T (hxPolar^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : AtIteratedScale (m + 1) k X :=
  .integerLogHeight M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem AtIteratedScale.of_logHeight_iterate_bound (h : ∀ F G, MonotoneWithAckermannLowerBound F → B m ≤ F → (∀ R, PureShimuraBounds2.integerLogHeight (hxPolar (hxPolar^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : AtIteratedScale (m + 1) 0 X := fun G _ l =>
  h _ G (ground_base_scale a) le_rfl (by have := (self_iterated_base_le_five_ack a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → MonotoneWithAckermannLowerBound F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (ground_base_scale a) le_rfl

theorem flagWeightsSatisfy_mono4 {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : flagWeightsSatisfy a z) (l : a ≤ b) : flagWeightsSatisfy b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem type_invariant_mono {K α : Type} [Field K] {T : thetaChar K} [FiniteCoords K α] {a b : ℕ} {P : T.W → α → Prop} (h : isTypeInvariant T a P) (l : a ≤ b) : isTypeInvariant T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => flagWeightsSatisfy_mono4 (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => flagWeightsSatisfy_mono4 (q.2 μ) l⟩
theorem isBoundedDatum_mono {D : Datum2} {a b : ℕ} (h : isBoundedDatum D a) (l : a ≤ b) : isBoundedDatum D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => flagWeightsSatisfy_mono4 (h.2.2 j) l⟩
theorem explicit_inequalities_mono (h : ExplicitInequalities2 F S) (l : ∀ R, ScaleAtLeast65536 R → F R ≤ G R) : ExplicitInequalities2 G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, flagWeightsSatisfy_mono4 n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => type_invariant_mono (h.inducedMap D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def HasBoundedEqualityExpansion (S : Scheme2) : Prop := ExplicitInequalities2 hFirstFamily S ∧ ∀ D, SourceSlot (S.C D)
theorem exists_admissibleThetaChoice_isometry (h : AtIteratedScale m i existsAdmissibleThetaChoice) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : existsAdmissibleThetaChoice hFirstFamily :=
  (h _ (ground_base_scale a.1) le_rfl).imp fun _ n => explicit_inequalities_mono n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem of_groundRelation (n : HasBoundedEqualityExpansion S) : AtIteratedScale 13 0 fun F => ExplicitInequalities2 F S := fun _ _ l => explicit_inequalities_mono n.1 fun R _ => (ack_le_base_scale 13 R).trans (l R)
theorem scaled_pair_bound_of_family_equation : AtIteratedScale 13 0 StrongGrowth := fun _ g l => ⟨g, fun R => (ack_le_base_scale 13 R).trans (l R)⟩
theorem iterate_le_ack_eighteen (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : ScaleAtLeast65536 R) :
    hxPolar^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end PureShimuraBounds2.J
