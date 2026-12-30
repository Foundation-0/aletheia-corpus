module

public import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.Balance
public import AbcConjecture.Foundations.Preliminaries.Convex.Farkas
public import AbcConjecture.Foundations.Places.Groups
public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.InvariantDegree
open Arith

variable {A : Arith}

abbrev unit (a : Iso A) : Iso A →₀ ℤ := Finsupp.single a 1

inductive IsRow (A : Arith) : (Iso A →₀ ℤ) → ℝ → Prop
  | neg (t : Iso A) : IsRow A (-unit t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.steps) :
      IsRow A (unit (cls U (word_step hU))) (-Real.binEntropy (FiniteLengthSystem.lg U))
  | add (a b : Iso A) : IsRow A (unit (a + b) - (unit a + unit b)) 0
  | sub (a b : Iso A) : IsRow A (unit a + unit b - unit (a + b)) 0
  | img {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.Word S) : IsRow A (unit (cls (img g S) (word_map _ h)) - unit (cls S h))
        (A.tau g S - FiniteLengthSystem.lg S * Real.log (supNorm g) - sumLogRowSupport g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.Word S) :
      IsRow A (unit (cls (flat S) (word_comap _ h)) + unit (cls (sharp S) (word_map _ h)) - unit (cls S h))
        (A.tau (fstProjMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem act_mem_steps (g : GG Name) {U : A.M.Sub Unit} (hU : U ∈ A.steps) : (A.act.hom g).app Unit U ∈ A.steps := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.act_F g x a hx⟩

def move (g : GG Name) : (Iso A →₀ ℤ) →+ (Iso A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_unit (g : GG Name) (a : Iso A) : move g (unit a) = unit (g • a) := Finsupp.mapDomain_single

theorem IsRow.move (g : GG Name) {c : Iso A →₀ ℤ} {γ : ℝ} (h : IsRow A c γ) : IsRow A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_unit] using IsRow.neg (g • t)
  | step hU => simpa only [move_unit, smul_cls, A.act_length] using IsRow.step (act_mem_steps g hU)
  | add a b => simpa only [map_sub, map_add, move_unit, Iso.smul_add] using IsRow.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move_unit, Iso.smul_add] using IsRow.sub (g • a) (g • b)
  | img hg h =>
    simpa only [map_sub, move_unit, smul_cls, PP.Hom.app_map, tau_act, A.act_length] using IsRow.img hg (word_act g h)
  | cut h =>
    simpa only [map_sub, map_add, move_unit, smul_cls, PP.Hom.app_map, PP.Hom.app_comap, tau_act]
      using IsRow.cut (word_act g h)

def Row (A : Arith) : Type 1 := {r : (Iso A →₀ ℤ) × ℝ // IsRow A r.1 r.2}

instance : SMul (GG Name) (Row A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one (c : Iso A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : GG Name) (c : Iso A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (GG Name) (Row A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toGr : (Iso A →₀ ℤ) →+ WordGrothendieckGroup A := (Finsupp.linearCombination ℤ gr).toAddMonoidHom

theorem toGr_unit (a : Iso A) : toGr (unit a) = gr a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem IsRow.made {c : Iso A →₀ ℤ} {γ : ℝ} (h : IsRow A c γ) : Made (toGr c) γ := by
  cases h with
  | neg t => simpa only [map_neg, toGr_unit] using Made.neg t
  | step hU => simpa only [toGr_unit] using Made.fresh (.step hU)
  | add a b => simpa only [map_sub, map_add, toGr_unit, sub_self] using Made.zero
  | sub a b => simpa only [map_sub, map_add, toGr_unit, sub_self] using Made.zero
  | img hg h => simpa only [map_sub, toGr_unit] using Made.op (.img hg h)
  | cut h => simpa only [map_sub, map_add, toGr_unit] using Made.op (.cut h)

def coeffs (r : Row A) : Iso A →₀ ℤ := r.1.1

theorem comb_add (n n' : Row A →₀ ℕ) : Farkas.comb coeffs (n + n') = Farkas.comb coeffs n + Farkas.comb coeffs n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem comb_single (r : Row A) (k : ℕ) : Farkas.comb coeffs (Finsupp.single r k) = k • coeffs r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem made_comb (n : Row A →₀ ℕ) : Made (toGr (Farkas.comb coeffs n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [Farkas.comb] using Made.zero
  | add n n' h h' =>
    rw [comb_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [comb_single, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.made.nsmul k

def IsComb (c : Iso A →₀ ℤ) : Prop := ∃ n, Farkas.comb coeffs n = c

theorem IsRow.isComb {c : Iso A →₀ ℤ} {γ : ℝ} (h : IsRow A c γ) : IsComb c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (comb_single _ _).trans (one_smul _ _)⟩

theorem IsComb.add {c c' : Iso A →₀ ℤ} (h : IsComb c) (h' : IsComb c') : IsComb (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', comb_add n n'⟩

theorem isComb_unit (a : Iso A) : IsComb (unit a) := by
  induction a using Iso.ind with | _ ι S h
  refine word_induction (P := fun ι _ S => ∀ h : A.Word S, IsComb (unit (cls S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (IsRow.step hU).isComb
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (IsRow.add (cls S h) (cls S' h')).isComb.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [cls_perm e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (IsRow.img hg h).isComb.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (IsRow.cut h).isComb.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (IsRow.neg (cls (sharp S) (word_map _ h))).isComb
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (IsRow.neg (cls (flat S) (word_comap _ h))).isComb
      rwa [add_neg_cancel_comm] at h₁

theorem exists_solution (A : Arith) : ∃ f : Iso A → ℝ, (∀ (g : GG Name) a, f (g • a) = f a) ∧
    ∃ φ : (Iso A →₀ ℤ) →+ ℝ, (∀ a, φ (unit a) = f a) ∧ ∀ c γ, IsRow A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := Farkas.exists_invariant_solution (G := GG Name) GG.finite_closure
    (coeffs (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => Made.nonpos (A := A) (by simpa only [hn, map_zero] using made_comb n))
    isComb_unit (fun b => (IsRow.neg b).isComb)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, coeffs] using hf ⟨(c, γ), h⟩

end AbcFoundations.InvariantDegree
