module

public import AbcConjecture.Foundations.WittJets.LengthDimension.ModuleAction.GradingAction

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
open FiniteLengthSystem PP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c : ℕ}
  {w : Window M j c} {s : B → ℕ} {C : Conj w s} {r : ℝ} {Z : Sheet C.𝕄 r} {a : GAct Z.N j}

namespace IsInduced
variable (ha : IsInduced C Z a)
include ha

theorem coeff_mem {d : B → ℕ} {y : Z.N.toPP.W} (hy : (fun _ : Unit => y) ∈ (a.G.sub {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.sub {h | degOf I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [mem_sub, a.G.projection_singleton] at hy
  rw [← fixed, ha.grd, actEnd_dg_apply_eq_proj_fiber]
  exact proj_mem_sub _ _ _

theorem near₁ {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.sub {d} ≤ Z.lift (w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.sub_mono ?_ (ha.coeff_mem hy I)
  rintro h rfl - β
  exact ⟨(le_degOf I h β).1, (le_degOf I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem near₂ {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.sub H) ≤
    a.G.sub {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine mem_sub_of_kill a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | degOf I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(le_degOf I h β).1, (le_degOf I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.grd, actEnd_dg_apply_eq_proj_fiber, ← (mem_sub w.G).1 ((Z.mem_lift _ y).1 hy I), proj_proj_eq_proj_inter, empty, proj_empty₂, map_zero]
  rfl

theorem move (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (d : B → ℕ) : (a.G.sub {d}).mapEnd (pv a.T ε) ≤
    Z.lift ((w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.sub_mono ?_ (ha.coeff_mem hy I)
    rintro h rfl - β
    exact (le_degOf I h β).1
  have values : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p),
      (fun _ : Unit => evalBoxPolynomial ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((pv a.T ε).1 (y ())) I)) ∈
        (w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [evx_comp_defEnd, ha.val]
    refine apply_mem_sub w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (evx_mem_of_forall_mem low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.cocycleProjectionEqZero ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, coeff_mem_sub w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end IsInduced

end AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
