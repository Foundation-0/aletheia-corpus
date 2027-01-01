import V3Reflection.Forcing
import Continuum.BranchTheorem
import Continuum.OwnAvoids
namespace V3Reflection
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
local notation "T₀" => Fixed M x

open CanonicalContinuum.Branches CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves
open UniversalDet.ClubGame
local notation "Λ₀" => κ.toZFSet
local notation "Δ₀" => δ.toZFSet
local notation "T₂" => natZ 2

theorem own_score (m : ModelsZF M) (x : Play (Letter K)) (a : playZ x ∈ M) :
    playZ x ∈ OwnMoves.payoff M K X ↔
      (∃ n, turn n = .second ∧ ¬ Obstruction.Good x n ∧
        ∀ j < n, Obstruction.Good x j) ∨
      (Increasing x ∧ playZ (fun n => x (2*n)) ∈ X) := by
  rw [OwnMoves.payoff,mem_sep,and_iff_right (word.mpr ⟨a,play_isFunc x⟩)]
  unfold Scores
  apply or_congr
  · constructor
    · rintro ⟨i,h,t,r,g⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases h
      exact ⟨_,(right_iff m _).mp t,fun v => r ((sound_iff _).mpr v),
        fun j l => (sound_iff _).mp (g _ (natZ_lt.mpr l))⟩
    rintro ⟨n,t,r,g⟩
    refine ⟨_,natZ_in_omega n,(right_iff m n).mpr t,fun v => r ((sound_iff _).mp v),?_⟩
    intro i h
    obtain ⟨j,l,rfl⟩ := natZ_cases h
    exact (sound_iff _).mpr (g _ l)
  rw [legal_iff]
  exact and_congr Iff.rfl ⟨fun ⟨_,h,q⟩ => (part_iff m).mp q ▸ h,
    fun h => ⟨_,h,(part_iff m).mpr rfl⟩⟩

theorem finite_meet {x y : Play (Letter K)} (d : Branches.Apart x y) :
    Set.Finite (Set.range (fun n => (x n).val) ∩ Set.range (fun n => (y n).val)) := by
  obtain ⟨n,h⟩ := d
  apply (Set.finite_range (fun i : Fin (n+1) => (x i.val).val)).subset
  rintro _ ⟨⟨i,rfl⟩,⟨j,e⟩⟩
  have l : i ≤ n := le_of_not_gt (fun t => h _ t j (Subtype.ext e.symm))
  exact ⟨⟨i,Nat.lt_succ_of_le l⟩,rfl⟩

def support (R : Z) := omegaZ.sep fun i => pair i (natZ 1) ∈ R

theorem support_mem (m : ModelsZF M) (v : R ∈ M) : support R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  exact e.sep m m.omega_mem ![natZ 1,R] (by intro j;fin_cases j;exact natZ_mem m _;exact v)

theorem binary_in (m : ModelsZF M) (q : IsFunc W₀ T₂ R) (a : support R ∈ M) : R ∈ M := by
  let F := filterPairs (prod W₀ T₂) fun i x =>
    (i ∈ support R ∧ x = natZ 1) ∨ (i ∉ support R ∧ x = natZ 0)
  have k : F ∈ M := by
    let w := fun j : Fin 3 => some (some (some j))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 3) → Z) =>
      (v (some none) ∈ v (w 0) ∧ v none = v (w 1)) ∨
      (v (some none) ∉ v (w 0) ∧ v none = v (w 2))
    have e : Expressible P := by unfold P; firstOrder
    have d : InModel M ![support R,natZ 1,natZ 0] := by
      intro i;fin_cases i;exact a;exact natZ_mem m _;exact natZ_mem m _
    exact Long.filter_in m (m.product m.omega_mem (natZ_mem m 2)) e d (fun _ _ _ => Iff.rfl)
  have t (i x) (b : i ∈ W₀) (p : pair i x ∈ R) : i ∈ support R ↔ x = natZ 1 :=
    ⟨fun v => isFunc_unique q p (mem_sep.mp v).2,fun e => mem_sep.mpr ⟨b,e ▸ p⟩⟩
  suffices R = F by rwa [this]
  ext z
  constructor
  · intro h
    obtain ⟨i,b,x,v,rfl⟩ := mem_prod.mp (q.1 h)
    apply pair_filterPairs.mpr
    refine ⟨q.1 h,?_⟩
    rw [t _ _ b h]
    obtain ⟨j,l,rfl⟩ := natZ_cases v
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [natZ_inj]
  intro h
  obtain ⟨i,b,x,_,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
  rcases (pair_filterPairs.mp h).2 with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact (mem_sep.mp p).2
  obtain ⟨y,c,r⟩ := (isFunc_iff.mp q).2.2 _ b
  obtain ⟨j,l,rfl⟩ := natZ_cases c
  have u : j ≠ 1 := fun e => p ((t _ _ b r).mpr (natZ_inj.mpr e))
  rwa [show j = 0 by omega] at r

/-- The literal Cantor-space statement, with the same family for all
    containing transitive models and the same club for all reals. -/
theorem perfect (m : ModelsZFC M) (k : Λ₀ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (w : WinnerIn M Λ₀ (OwnMoves.payoff M Λ₀ X)) :
    Wins M Λ₀ (OwnMoves.payoff M Λ₀ X) .first ∧
    ∃ E, Omega.Club M κ E ∧ ∀ δ : UniversalDet.Ord, δ < κ → δ.toZFSet ∈ E →
      Omega.CofOmega M δ → ∀ R ∈ sequences M T₂, ∃ G Y f,
        Branches.Copy M Λ₀ G Y f ∧ AtLevel Λ₀ δ.toZFSet X (support R) Y ∧
        Compact M Λ₀ Y ∧ Perfect M Λ₀ Y ∧
        (∀ u v : Play (Letter Λ₀), playZ u ∈ Y → playZ v ∈ Y → u ≠ v →
          Set.Finite (Set.range (fun n => (u n).val) ∩ Set.range (fun n => (v n).val))) ∧
        ∀ N, ModelsZF N → ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x ∈ N → y ∈ N → R ∈ N := by
  obtain ⟨E,c,s⟩ := perfect_family m k l r x a w
  refine ⟨w.resolve_right (no_second m k l r a),_,c,?_⟩
  intro δ h i z R b
  obtain ⟨u,q⟩ := word.mp b
  obtain ⟨G,Y,f,y,d,t,v⟩ := s δ h i z _ (support_mem m.1 u) sep_subset
  exact ⟨_,_,_,y,d,t,v,fun _ _ j b e => finite_meet (d.apart _ _ j b e),
    fun N n _ h _ j z g l => binary_in n q (d.decode N n _ h _ j z g l)⟩

theorem avoid (m : ModelsZFC M) (u : UniversalOD M) (k : Λ₀ ∈ M)
    (l : Order.IsSuccLimit κ) (r : ¬ Omega.CofOmega M κ) :
    ∃ C, Omega.Club M κ C ∧ ∀ X ∈ HOD M, X ⊆ C → Set.Finite (X : Set Z) :=
  OwnMoves.avoids m u k l r

end
end V3Reflection
