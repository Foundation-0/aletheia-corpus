import Comparison.Quasi
import UniversalDet.LimitOmega
import UniversalDet.WeakTape
import UniversalDet.WeakChoiceRun
import UniversalDet.ClubEnumerate
import UniversalDet.CompanionMoves

/-! Following a set relation on finite histories inside the model. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Iteration Companion

theorem internal_pairs {n : ℕ} {P : Binary (Fin n)} (m : ModelsZF D)
    (ha : A ∈ D) (p : Definable P) {v : Fin n → Z} (hv : InModel D v) :
    filterPairs A (P D v) ∈ D := by
  obtain ⟨φ,k⟩ := p (fun i => some (some (some i))) (some none) none
  apply m.filter ha _ _ hv φ
  intro x a y b z c
  exact k D m.trans _ _ (((hv.cons (m.trans _ ha c)).cons a).cons b)

theorem history_cut (x : Play (Letter X)) (n : ℕ) :
    takeBelow (natZ n) (playZ x) = posZ (prefixAt x n) := by
  have h : natZ n ⊆ omegaZ :=
    fun _ k => (isOrdinal_toZFSet Ordinal.omega0).mem_trans k (natZ_in_omega n)
  apply Match.agree (take_function (play_isFunc x) h) (Match.history x n)
    (isFunc_iff.mp (play_isFunc x)).2.1 (by unfold takeBelow filterPairs; exact sep_subset)
  intro z hz
  obtain ⟨i,_,rfl⟩ := (Match.history_mem _ _ _).mp hz
  exact (seqZ_apply _ _ _).mpr rfl

theorem extend_play (ne : X.Nonempty) (l : List (Letter X)) :
    ∃ y : Play (Letter X), prefixAt y l.length = l := by
  obtain ⟨z,hz⟩ := ne
  refine ⟨fun n => if h : n < l.length then l[n] else ⟨z,hz⟩,?_⟩
  apply List.ext_getElem
  · simp [prefixAt]
  · intro n _ h
    simp [prefixAt]

theorem follow {R : Z} (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (ne : X.Nonempty) (hr : R ∈ D)
    (tot : ∀ y : Play (Letter X), ∀ n, ∃ z ∈ X, pair (posZ (prefixAt y n)) z ∈ R) :
    ∃ y : Play (Letter X), playZ y ∈ D ∧
      ∀ n, pair (posZ (prefixAt y n)) (y n).val ∈ R := by
  have step : ∀ i ∈ omegaZ, ∀ f ∈ D, IsFunc i X f → ∃ z ∈ X, pair f z ∈ R := by
    intro i hi f _ e
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨l,_,rfl⟩ := posZ_onto e
    obtain ⟨y,k⟩ := extend_play ne l
    rw [← k]
    exact tot y _
  obtain ⟨f,hf,fn,e⟩ := Limit.Runs.omega_dc m dc X hx R hr step
  obtain ⟨y,rfl⟩ := isFunc_iff_play.mp fn
  refine ⟨y,hf,fun n => ?_⟩
  rw [← history_cut]
  exact e _ (natZ_in_omega n) _ ((seqZ_apply _ _ _).mpr rfl)

theorem attempt {R : Z} (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (ne : X.Nonempty) (hr : R ∈ D) :
    ∃ y : Play (Letter X), playZ y ∈ D ∧ ∀ n,
      (∃ z ∈ X, pair (posZ (prefixAt y n)) z ∈ R) →
        pair (posZ (prefixAt y n)) (y n).val ∈ R := by
  let P := fun (_ : Z) (v : Fin 2 → Z) p z =>
    (∃ t ∈ v 0, pair p t ∈ v 1) → pair p z ∈ v 1
  have c : Definable P := by intro β g x y; unfold P; firstOrder
  have v : InModel D ![X,R] := by intro i; fin_cases i; exact hx; exact hr
  have pr := internal_pairs m (m.product (positions_in m hx) hx) (@c) v
  obtain ⟨y,hy,k⟩ := follow m dc hx ne pr (by
    intro y n
    by_cases h : ∃ z ∈ X, pair (posZ (prefixAt y n)) z ∈ R
    · obtain ⟨z,hz,t⟩ := h
      exact ⟨_,hz,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m hx _,hz⟩,fun _ => t⟩⟩
    · obtain ⟨z,hz⟩ := ne
      exact ⟨_,hz,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m hx _,hz⟩,fun k => (h k).elim⟩⟩)
  exact ⟨y,hy,fun n => (pair_filterPairs.mp (k n)).2⟩

end
end UniversalDet.TA
