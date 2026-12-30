module

public import AbcConjecture.Foundations.Tiling.TensorNetworkSteps

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ActiveEntry
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem val_le_of_subst (ψ : NodeObjectPoint P B G) {S : Fam B Z' W' V X'} {T : Fam B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : Fam B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.Res U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [tableImage_subst (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have hstep : U.Step T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun hall => hz (funext fun b => ?_)
      rw [← hall b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y hstep hU)

variable (D : CapData B)

abbrev Hold : Type := {a : D.A // D.capOf a = none} ⊕ D.J

def holderNode : Hold D → B := Sum.elim (fun a => D.node a) D.pairNode

abbrev Par (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def hpar : Hold D → Par D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (Lb Dm : Type) (Dc : D.J → Type)

@[reducible] def objLegs (X : V → Type) : Par D V → Type :=
  legs (legs X (legs (fun _ => Lb) (legs Dc fun _ => Dm))) fun j => Lb × Dc j × Dm

def obj (T : Fam B Z W V X) : Fam B (Z × Lb) W (Par D V) (objLegs D Lb Dm Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.capOf a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.pairNode j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def ends : D.J ⊕ D.J → Bool → Par D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def legParty : V ⊕ Hold D → Par D V := Sum.elim (fun v => .inl (.inl v)) (hpar D)

variable [Fintype Lb] [Nonempty Lb] [Fintype Dm] [Nonempty Dm] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance instFintypeObjLegs (p : Par D V) : Fintype (objLegs D Lb Dm Dc X p) :=
  inferInstanceAs (Fintype (legs (legs X (legs (fun _ => Lb) (legs Dc fun _ => Dm))) (fun j => Lb × Dc j × Dm) p))

open Classical in
def prodObj (T : Fam B Z W V X) : Fam B ((Z × Lb) × Unit) (W × Unit) (Par D V) fun _ =>
    (∀ p, legs X (fun _ : Hold D => Lb) p) × ∀ e, legs Dc (fun _ : D.J => Dm) e :=
  ((T.withList (holderNode D) fun _ => (univ : Finset Lb)).push (legParty D)).kr
    (Fam.ofTen B (wireSystem (ends D) (legs Dc fun _ => Dm)))

def reads : ∀ p : Par D V, (∀ p, legs X (fun _ : Hold D => Lb) p) × (∀ e, legs Dc (fun _ : D.J => Dm) e) →
    objLegs D Lb Dm Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.capOf a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary Lb
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem prodObj_eq (T : Fam B Z W V X) (z w x) : prodObj D Lb Dm Dc T z w x =
    obj D Lb Dm Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => reads D Lb Dm Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.capOf a = none), reads D Lb Dm Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (legParty D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [prodObj, Fam.kr, AbcFoundations.kr, Fam.push, AbcFoundations.push, Fam.withList, Fam.ofTen, wireSystem, obj, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem withList_ne_zero {A : Type} {T : Fam B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.withList node (fun _ => (univ : Finset Lb)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : Lb := Classical.arbitrary Lb
  let x' : ∀ p, legs X (fun _ : A => Lb) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [Fam.withList, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem push_ne_zero' {V' : Type} [Fintype V'] [DecidableEq V'] {T : Fam B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => push_ne_zero hw f (congrFun (congrFun h z) w)

theorem kronecker_ofTen_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.kr (Fam.ofTen B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => kronecker_ne_zero₂ hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem nonempty_pairLegs : ∀ e, Nonempty (legs Dc (fun _ : D.J => Dm) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty Dm)

open Classical in
theorem wireSystem_ends_ne_zero : wireSystem (ends D (V := V)) (legs Dc fun _ => Dm) ≠ 0 := fun h => by
  have := nonempty_pairLegs D Dm Dc
  simpa [wireSystem] using congrFun h fun _ _ => Classical.arbitrary _

theorem prodObj_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) : prodObj D Lb Dm Dc T ≠ 0 := by
  classical
  exact kronecker_ofTen_ne_zero (push_ne_zero' (withList_ne_zero Lb h0 _) _) (wireSystem_ends_ne_zero D Dm Dc)

theorem obj_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) : obj D Lb Dm Dc T ≠ 0 := fun h =>
  prodObj_ne_zero D Lb Dm Dc h0 (by
    funext z w x
    rw [prodObj_eq, h]
    rfl)

theorem le_val_obj (hG : 0 < G) (ψ : NodeObjectPoint P B G) {F : PFun P} (hF : ψ.Extends F id id) {T : Fam B Z W V X}
    (h0 : T ≠ 0) (π : Par D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // holderNode D h = b} => π (hpar D h)) * Real.log (Fintype.card Lb) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card Dm)) ≤
      ψ.val (obj D Lb Dm Dc T) π := by
  classical
  have := nonempty_pairLegs D Dm Dc
  refine le_trans (le_of_eq ?_) (val_le_of_subst ψ (Equiv.prodUnique _ Unit) Prod.fst (reads D Lb Dm Dc)
    (prodObj_eq D Lb Dm Dc T) (prodObj_ne_zero D Lb Dm Dc h0) π)
  have hw : Fam.ofTen B (wireSystem (ends D (V := V)) (legs Dc fun _ => Dm)) ≠ 0 := fun h =>
    wireSystem_ends_ne_zero D Dm Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ legParty D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (hpar D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (wireSystem (ends D (V := V)) (legs Dc fun _ => Dm)) π
  rw [Function.id_comp, F.wireSystem, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [prodObj, ψ.mul π (push_ne_zero' (withList_ne_zero Lb h0 _) _) hw, ψ.push _ _ (withList_ne_zero Lb h0 _), hπ,
    ψ.val_withList hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end AbcFoundations.Tiling.ActiveEntry
