import V3Reflection.Agreement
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

open V3Main
open UniversalDet.Boundary (num num_eq numTable)

theorem tape_old (m : ModelsZF M) {p : Stream} (h : tape M (playZ p) ∈ M) :
    playZ p ∈ M := by
  have o := m.omega_mem
  have tab := Boundary.table_mem m
  have z := m.empty
  let P := fun (q : Z) => ∃ a ∈ W₀, ∃ b ∈ W₀,
    q = pair a b ∧ num M a b ∉ tape M (playZ p)
  have e : playZ p = (prod W₀ W₀).sep P := by
    have d (a b : ℕ) :
        num M (natZ a) (natZ b) ∉ tape M (playZ p) ↔ pair (natZ a) (natZ b) ∈ playZ p := by
      rw [num_eq m,at_nat,← Stronger.Cone.val_spec (p a),natZ_inj,← tape_zero m]
      unfold Boundary.bit
      split <;> simp_all
    ext q
    rw [mem_sep]
    constructor
    · intro u
      obtain ⟨i,rfl⟩ := mem_range.mp u
      refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,(p i).property⟩,_,natZ_in_omega i,
        _,(p i).property,rfl,?_⟩
      rw [← Stronger.Cone.val_spec (p i),d]
      exact (at_nat _ _).mpr (Stronger.Cone.val_spec _).symm
    rintro ⟨_,a,u,b,v,rfl,w⟩
    obtain ⟨a,rfl⟩ := omegaZ_cases u
    obtain ⟨b,rfl⟩ := omegaZ_cases v
    exact (d a b).mp w
  rw [e]
  apply Boundary.Rel.sep m (m.product o o)
  unfold P Boundary.num
  uniform

theorem same_tape (m : ModelsZF M) (v : ModelsZF V) : tape M x = tape V x := by
  unfold tape Boundary.num
  rw [table_same m v]

theorem reals_agree (m : ModelsZF M) (l : L ∈ M) (g : Agrees M W₀ L) :
    reals (Fixed M L) = reals (HOD M) := by
  have h := Parameters.hod_zf m
  have f := fixedZF m l
  have e {T D : Z} (t : ModelsZF T) (d : ModelsZF D)
      (p : ∀ A ⊆ W₀, A ∈ T → A ∈ D) : reals T ⊆ reals D := by
    intro z i
    obtain ⟨z,j,rfl⟩ := as_play i
    have v := p (tape T (playZ z)) sep_subset (tape_mem t j)
    rw [same_tape t d] at v
    exact (play_mem _).mpr (tape_old d v)
  exact ZFSet.ext fun _ => ⟨fun j => e f h (fun A s => (g A s).mp) j,
    fun j => e h f (fun A s => (g A s).mpr) j⟩

def AlphabetResults (M L : Z) :=
  DeterminedFrom M L L ∧ DeterminedFrom M L W₀ ∧
  Cone M (fun x => Good (localWorld M L x) ∧
    ∀ A ∈ pool M L (observed M L x), IsPayoff (localWorld M L x) W₀ A ∧
      WinnerIn (localWorld M L x) W₀ A) ∧
  Agreement M L ∧ reals (Fixed M L) = reals (HOD M)

/-- All three assertions on a single internally witnessed club, plus
    the even-track enhancement and ambient bound for every given word. -/
theorem letters (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) :
    Club M ν.toZFSet (AlphabetResults M) ∧
    ∀ z ∈ sequences M ν.toZFSet, Enhanced M ν.toZFSet z ∧
      ∀ α, Next M Ω₀ α → Lists M α.toZFSet (rows M z) := by
  have s := Ordinal.toZFSet_subset_toZFSet_iff.mpr o
  have a := alphabet_determination m.1 k o g
  have b := simultaneous_agreement m k o g
  have d := one_ordinal m k o g m.1.omega_mem (isOrdinal_toZFSet _)
    (Lists.idle m.1 m.1.omega_mem)
  refine ⟨(a.meet (b.meet d m k s) m k s).mono ?_,
    fun _ h => ⟨enhance m k o g h, fun _ n => ambient_bound m k o g h n⟩⟩
  intro L i q
  exact ⟨q.1.1,q.1.2,relative_cone m.1 i.mem q.1.2,q.2.1,reals_agree m.1 i.mem q.2.2⟩

end
end V3Reflection
