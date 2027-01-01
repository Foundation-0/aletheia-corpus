import V3Reflection.Bound
namespace V3Main
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
open UniversalDet.Stronger.Cone UniversalDet.Boundary.Machine
open UniversalDet.Boundary hiding Computes
open UniversalDet.Measure V3Reflection

/-- The entire sequence belongs to the model. -/
structure Increasing (M F : Z) : Prop where
  mem : F ∈ M
  func : IsFunc W₀ (reals M) F
  step : ∀ (n : ℕ) x y, pair (natZ n) x ∈ F → pair (natZ (n+1)) y ∈ F → Computes y x

def Degrees (M A : Z) :=
  ∀ x ∈ reals M, ∀ y ∈ reals M, Computes x y → Computes y x → (x ∈ A ↔ y ∈ A)

def past (M F : Z) := (reals M).sep fun z =>
    ∃ n ∈ W₀, ∃ y ∈ reals M, pair n y ∈ F ∧ Computes y z

namespace Increasing
theorem term (h : Increasing M F) (n : ℕ) : ∃ x, pair (natZ n) x ∈ F := by
  obtain ⟨x,b,_⟩ := h.func.2 _ (natZ_in_omega n)
  exact ⟨_,b⟩

theorem real (h : Increasing M F) (p : pair i x ∈ F) : x ∈ reals M :=
  (pair_mem_prod.mp (h.func.1 p)).2

theorem later (h : Increasing M F) {j : ℕ} (l : n ≤ j) (a : pair (natZ n) x ∈ F)
    (b : pair (natZ j) y ∈ F) : Computes y x := by
  induction j,l using Nat.le_induction generalizing y with
  | base => exact isFunc_unique h.func a b ▸ Computes.refl (h.real a)
  | succ i _ ih =>
    obtain ⟨z,g⟩ := h.term i
    exact (h.step i _ _ g b).trans (ih g)

theorem past_mem (h : Increasing M F) (m : ModelsZF M) : past M F ∈ M := by
  let v := ![W₀,numTable M,reals M,F]
  let P := fun M (v : Option (Fin 4) → Z) =>
    ∃ n ∈ v (some 0), ∃ y ∈ v (some 2), pair n y ∈ v (some 3) ∧
      Reduction M (v (some 0)) (v (some 1)) y (v none)
  have c : Expressible P := by
    unfold P
    apply Expressible.bounded
    apply Expressible.bounded
    exact Expressible.conj (by firstOrder) (reduction_code _ _ _ _)
  have d := c.sep m (real_ideal m).mem v (by
    intro i; fin_cases i; exact m.omega_mem; exact Boundary.table_mem m
    exact (real_ideal m).mem; exact h.mem)
  have e : past M F = (reals M).sep (fun x => P M (bindVar x v)) := by
    ext z
    rw [past,mem_sep,mem_sep]
    apply and_congr_right
    intro i
    exact ⟨fun ⟨_,a,_,b,c,t⟩ => ⟨_,a,_,b,c,(reduced m b i).mpr t⟩,
      fun ⟨_,a,_,b,c,t⟩ => ⟨_,a,_,b,c,(reduced m b i).mp t⟩⟩
  exact e.symm ▸ d

theorem includes (h : Increasing M F) (a : pair i x ∈ F) : x ∈ past M F :=
  mem_sep.mpr ⟨h.real a,i,(pair_mem_prod.mp (h.func.1 a)).1,_,h.real a,a,Computes.refl (h.real a)⟩

theorem ideal (h : Increasing M F) (m : ModelsZF M) : Ideal M (past M F) := by
  obtain ⟨x,p⟩ := h.term 0
  refine ⟨h.past_mem m,sep_subset,⟨_,h.includes p⟩,?_,?_⟩
  · intro y z hy d
    obtain ⟨r,_,a,_,b,c,t⟩ := mem_sep.mp hy
    exact mem_sep.mpr ⟨(real_ideal m).down r d,_,a,_,b,c,t.trans d⟩
  intro y z hy hz
  obtain ⟨_,_,a,_,_,c,t⟩ := mem_sep.mp hy
  obtain ⟨_,_,b,_,_,e,f⟩ := mem_sep.mp hz
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  obtain ⟨j,rfl⟩ := omegaZ_cases b
  obtain ⟨w,u⟩ := h.term (max i j)
  exact ⟨_,h.includes u,(h.later (le_max_left _ _) c u).trans t,
    (h.later (le_max_right _ _) e u).trans f⟩
end Increasing

theorem verdict (e : Ideal M I) (d : Settled I A) (a : Degrees M A) :
    ∃ p ∈ I, ∃ i : Seat, ∀ y ∈ I, Computes y p → Companion.Outcome i A y := by
  obtain ⟨i,p,b,w⟩ := d
  refine ⟨_,b,i,?_⟩
  intro y j h
  obtain ⟨u,_,rfl⟩ := as_play (e.sub j)
  obtain ⟨z,f,t,v,l⟩ := Ideal.diagonal i h
  have k := w z (t.symm ▸ j) f
  have eq := a _ (e.sub j) _ (e.sub (e.down j v)) v l
  cases i with
  | first => exact eq.mpr k
  | second => exact fun x => k (eq.mp x)

def Eventual (M t : Z) :=
  ∀ F, Increasing M F → ∀ x, pair (natZ 0) x ∈ F → Computes x t →
    ∀ A, IsPayoff M W₀ A → OD M A → Degrees M A →
    ∃ n : ℕ, ∀ j : ℕ, n ≤ j → ∀ x y, pair (natZ n) x ∈ F → pair (natZ j) y ∈ F →
       (x ∈ A ↔ y ∈ A)

theorem eventual (m : ModelsZF M)
    (e : ∀ I, Ideal M I → t ∈ I → WinningIdeal M I) : Eventual M t := by
  intro F h x b s A a d v
  have r := h.ideal m
  obtain ⟨p,u,i,w⟩ := verdict r (e _ r (r.down (h.includes b) s) _ a d) v
  obtain ⟨_,_,j,_,_,g,k⟩ := mem_sep.mp u
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  refine ⟨n,?_⟩
  intro l z x y a b
  have cx := w _ (h.includes a) ((h.later le_rfl g a).trans k)
  have cy := w _ (h.includes b) ((h.later z g b).trans k)
  cases i
  · exact iff_of_true cx cy
  exact iff_of_false cx cy

theorem ideal_theorem (m : ModelsZFC M) (g : DeterminedOD M W₀) :
    ∃ t ∈ reals M, (∀ I, Ideal M I → t ∈ I → WinningIdeal M I ∧
      ∃ α β : UniversalDet.Ord, α.toZFSet ∈ M ∧ Ω₀ ≤ α ∧ Arithmetic.EqualSize M α.toZFSet I ∧
      Next M α β ∧ Lists M β.toZFSet (traceFamily M I)) ∧ Eventual M t := by
  obtain ⟨t,b,d⟩ := ideal_bound m g
  exact ⟨_,b,d,eventual m.1 (fun _ i h => (d _ i h).1)⟩

end
end V3Main
