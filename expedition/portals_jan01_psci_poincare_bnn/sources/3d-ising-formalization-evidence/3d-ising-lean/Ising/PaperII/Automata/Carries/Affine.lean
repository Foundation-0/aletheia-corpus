import Ising.PaperII.Automata.TransitionSystems.StateSys

/-!
# Affine integer forms and affine relations

Stage AM, part 1: `manuscript/cubic_ising_ams.tex`, Definition `mod:def-affine-relation`
(tex 2591-2603).

* `cubAM_AffForm d` is an affine integer form `c + ∑_i a_i x_i` in `x ∈ ℕ^d` with fixed integer
  coefficients, and `cubAM_formEval L x ∈ ℤ` its value.
* `cubAM_AffRel d` is an affine relation: a finite Boolean combination (complement, intersection,
  union) of the atomic conditions `c + ∑ a_i x_i = 0`, `c + ∑ a_i x_i ≥ 0` and
  `c + ∑ a_i x_i ≡ 0 (mod m)` with a fixed positive integer `m`. Its truth value at `x` is
  `cubAM_Holds φ x` (decidable, instance `cubAM_decHolds`).

Operations used later (the proof of Corollary `mod:cor-affine-arguments`):
* forms: constants, coordinates, sums, integer multiples (`cubAM_formConst`, `cubAM_formCoord`,
  `cubAM_formAdd`, `cubAM_formSmul`), and substitution of variables along a map of index sets
  (`cubAM_formComap π L`, the form `z ↦ L(z ∘ π)`);
* relations: substitution of variables (`cubAM_relComap`), the true relation
  (`cubAM_relTrue`) and finite conjunctions (`cubAM_relAll`).
-/

set_option autoImplicit false

namespace Ising3D

/-- An affine integer form `c + ∑_i a_i x_i` in `x = (x_1, …, x_d) ∈ ℕ^d` with fixed integer
coefficients (paper, Definition `mod:def-affine-relation`, tex 2593-2595). -/
structure cubAM_AffForm (d : ℕ) where
  /-- The constant term `c`. -/
  const : ℤ
  /-- The coefficients `a_i`. -/
  coef : Fin d → ℤ

/-- The value `c + ∑_i a_i x_i ∈ ℤ` of an affine integer form at `x ∈ ℕ^d`. -/
def cubAM_formEval {d : ℕ} (L : cubAM_AffForm d) (x : Fin d → ℕ) : ℤ :=
  L.const + ∑ i, L.coef i * (x i : ℤ)

/-- An affine relation on `ℕ^d` (paper, Definition `mod:def-affine-relation`, tex 2591-2603): a
finite Boolean combination of the conditions `c + ∑ a_i x_i = 0`, `c + ∑ a_i x_i ≥ 0` and
`c + ∑ a_i x_i ≡ 0 (mod m)` with a fixed positive integer `m`. -/
inductive cubAM_AffRel (d : ℕ) : Type
  /-- The atomic condition `c + ∑ a_i x_i = 0`. -/
  | eqZero (L : cubAM_AffForm d) : cubAM_AffRel d
  /-- The atomic condition `c + ∑ a_i x_i ≥ 0`. -/
  | nonneg (L : cubAM_AffForm d) : cubAM_AffRel d
  /-- The atomic condition `c + ∑ a_i x_i ≡ 0 (mod m)` for a fixed positive integer `m`. -/
  | modZero (L : cubAM_AffForm d) (m : ℕ) (hm : 0 < m) : cubAM_AffRel d
  /-- The complement of a relation. -/
  | compl (φ : cubAM_AffRel d) : cubAM_AffRel d
  /-- The intersection of two relations. -/
  | inter (φ ψ : cubAM_AffRel d) : cubAM_AffRel d
  /-- The union of two relations. -/
  | union (φ ψ : cubAM_AffRel d) : cubAM_AffRel d

/-- The truth value of an affine relation at `x ∈ ℕ^d`: the atoms are read in `ℤ`, and
complements, intersections and unions are the Boolean operations on truth values (paper,
tex 2602-2603). -/
def cubAM_Holds {d : ℕ} : cubAM_AffRel d → (Fin d → ℕ) → Prop
  | .eqZero L, x => cubAM_formEval L x = 0
  | .nonneg L, x => 0 ≤ cubAM_formEval L x
  | .modZero L m _, x => (m : ℤ) ∣ cubAM_formEval L x
  | .compl φ, x => ¬ cubAM_Holds φ x
  | .inter φ ψ, x => cubAM_Holds φ x ∧ cubAM_Holds ψ x
  | .union φ ψ, x => cubAM_Holds φ x ∨ cubAM_Holds ψ x

/-- The truth value of an affine relation is decidable. -/
instance cubAM_decHolds {d : ℕ} : (φ : cubAM_AffRel d) → DecidablePred (cubAM_Holds φ)
  | .eqZero L => fun x ↦ inferInstanceAs (Decidable (cubAM_formEval L x = 0))
  | .nonneg L => fun x ↦ inferInstanceAs (Decidable (0 ≤ cubAM_formEval L x))
  | .modZero L m _ => fun x ↦ inferInstanceAs (Decidable ((m : ℤ) ∣ cubAM_formEval L x))
  | .compl φ => fun x ↦
      letI := cubAM_decHolds φ
      inferInstanceAs (Decidable (¬ cubAM_Holds φ x))
  | .inter φ ψ => fun x ↦
      letI := cubAM_decHolds φ
      letI := cubAM_decHolds ψ
      inferInstanceAs (Decidable (cubAM_Holds φ x ∧ cubAM_Holds ψ x))
  | .union φ ψ => fun x ↦
      letI := cubAM_decHolds φ
      letI := cubAM_decHolds ψ
      inferInstanceAs (Decidable (cubAM_Holds φ x ∨ cubAM_Holds ψ x))

/-! ### Operations on forms -/

/-- The constant form `c`. -/
def cubAM_formConst {d : ℕ} (c : ℤ) : cubAM_AffForm d :=
  ⟨c, 0⟩

/-- The coordinate form `x_j`. -/
def cubAM_formCoord {d : ℕ} (j : Fin d) : cubAM_AffForm d :=
  ⟨0, Pi.single j 1⟩

/-- The sum of two affine forms. -/
def cubAM_formAdd {d : ℕ} (L₁ L₂ : cubAM_AffForm d) : cubAM_AffForm d :=
  ⟨L₁.const + L₂.const, L₁.coef + L₂.coef⟩

/-- An integer multiple `k L` of an affine form. -/
def cubAM_formSmul {d : ℕ} (k : ℤ) (L : cubAM_AffForm d) : cubAM_AffForm d :=
  ⟨k * L.const, k • L.coef⟩

/-- Substitution of variables along `π : Fin d → Fin d'`: the form `z ↦ L(z ∘ π)` on `ℕ^{d'}`,
with coefficients `a'_j = ∑_{π i = j} a_i`. -/
def cubAM_formComap {d d' : ℕ} (π : Fin d → Fin d') (L : cubAM_AffForm d) : cubAM_AffForm d' :=
  ⟨L.const, fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ π i = j), L.coef i⟩

/-- The value of a constant form. -/
@[simp] theorem cubAM_formEval_const {d : ℕ} (c : ℤ) (x : Fin d → ℕ) :
    cubAM_formEval (cubAM_formConst c) x = c := by
  simp [cubAM_formEval, cubAM_formConst]

/-- The value of a coordinate form. -/
@[simp] theorem cubAM_formEval_coord {d : ℕ} (j : Fin d) (x : Fin d → ℕ) :
    cubAM_formEval (cubAM_formCoord j) x = x j := by
  simp [cubAM_formEval, cubAM_formCoord, Pi.single_apply]

/-- The value of a sum of forms is the sum of the values. -/
@[simp] theorem cubAM_formEval_add {d : ℕ} (L₁ L₂ : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_formEval (cubAM_formAdd L₁ L₂) x = cubAM_formEval L₁ x + cubAM_formEval L₂ x := by
  simp only [cubAM_formEval, cubAM_formAdd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The value of an integer multiple of a form. -/
@[simp] theorem cubAM_formEval_smul {d : ℕ} (k : ℤ) (L : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_formEval (cubAM_formSmul k L) x = k * cubAM_formEval L x := by
  simp only [cubAM_formEval, cubAM_formSmul, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

/-- Substitution of variables: `(L ∘ π)(z) = L(z ∘ π)`. -/
@[simp] theorem cubAM_formEval_comap {d d' : ℕ} (π : Fin d → Fin d') (L : cubAM_AffForm d)
    (z : Fin d' → ℕ) :
    cubAM_formEval (cubAM_formComap π L) z = cubAM_formEval L (fun i ↦ z (π i)) := by
  simp only [cubAM_formEval, cubAM_formComap, Finset.sum_mul]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ π (fun i ↦ L.coef i * (z (π i) : ℤ))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.1 hi).2]

/-! ### Operations on relations -/

/-- Substitution of variables in an affine relation along `π : Fin d → Fin d'`: the relation
`z ↦ φ(z ∘ π)` on `ℕ^{d'}`. -/
def cubAM_relComap {d d' : ℕ} (π : Fin d → Fin d') : cubAM_AffRel d → cubAM_AffRel d'
  | .eqZero L => .eqZero (cubAM_formComap π L)
  | .nonneg L => .nonneg (cubAM_formComap π L)
  | .modZero L m hm => .modZero (cubAM_formComap π L) m hm
  | .compl φ => .compl (cubAM_relComap π φ)
  | .inter φ ψ => .inter (cubAM_relComap π φ) (cubAM_relComap π ψ)
  | .union φ ψ => .union (cubAM_relComap π φ) (cubAM_relComap π ψ)

/-- Substitution of variables in a relation: `(φ ∘ π)(z) ↔ φ(z ∘ π)`. -/
@[simp] theorem cubAM_holds_relComap {d d' : ℕ} (π : Fin d → Fin d') (φ : cubAM_AffRel d)
    (z : Fin d' → ℕ) :
    cubAM_Holds (cubAM_relComap π φ) z ↔ cubAM_Holds φ (fun i ↦ z (π i)) := by
  induction φ with
  | eqZero L => simp [cubAM_relComap, cubAM_Holds]
  | nonneg L => simp [cubAM_relComap, cubAM_Holds]
  | modZero L m hm => simp [cubAM_relComap, cubAM_Holds]
  | compl φ ih => simp [cubAM_relComap, cubAM_Holds, ih]
  | inter φ ψ ih₁ ih₂ => simp [cubAM_relComap, cubAM_Holds, ih₁, ih₂]
  | union φ ψ ih₁ ih₂ => simp [cubAM_relComap, cubAM_Holds, ih₁, ih₂]

/-- The relation that always holds, `0 ≥ 0`. -/
def cubAM_relTrue (d : ℕ) : cubAM_AffRel d :=
  .nonneg (cubAM_formConst 0)

/-- The true relation holds everywhere. -/
@[simp] theorem cubAM_holds_relTrue {d : ℕ} (x : Fin d → ℕ) : cubAM_Holds (cubAM_relTrue d) x := by
  simp [cubAM_relTrue, cubAM_Holds]

/-- The conjunction `φ_0 ∧ ⋯ ∧ φ_{K-1}` of finitely many affine relations (the true relation for
`K = 0`). -/
def cubAM_relAll {d : ℕ} : {K : ℕ} → (Fin K → cubAM_AffRel d) → cubAM_AffRel d
  | 0, _ => cubAM_relTrue d
  | _ + 1, φ => .inter (φ 0) (cubAM_relAll fun t ↦ φ t.succ)

/-- A finite conjunction holds exactly when every conjunct holds. -/
@[simp] theorem cubAM_holds_relAll {d K : ℕ} (φ : Fin K → cubAM_AffRel d) (x : Fin d → ℕ) :
    cubAM_Holds (cubAM_relAll φ) x ↔ ∀ t, cubAM_Holds (φ t) x := by
  induction K with
  | zero => simp [cubAM_relAll]
  | succ K ih =>
    simp only [cubAM_relAll, cubAM_Holds, ih, Fin.forall_fin_succ]

end Ising3D
