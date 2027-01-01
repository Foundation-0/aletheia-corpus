import V3Reflection.Sizes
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

open CanonicalContinuum.Arithmetic

def LocalArithmetic (T : Z) := ∃ α β : UniversalDet.Ord, Next T Ω₀ α ∧ Next T α β ∧
    EqualSize T α.toZFSet (space T W₀) ∧ EqualSize T β.toZFSet (space T α.toZFSet)

def Good (T : Z) := ModelsZFC T ∧ LocalArithmetic T ∧ DeterminedOD T W₀

local notation "V₀" => localWorld M L x
local notation "Z₀" => observed M L x

theorem local_equalities (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (h : FamilyWins M L Z₀) (d : FamilyWins M L (lower M x))
    (n : Next V₀ Ω₀ α) (p : Next V₀ α β) :
    EqualSize V₀ α.toZFSet (space V₀ W₀) ∧ EqualSize V₀ β.toZFSet (space V₀ α.toZFSet) := by
  have t := local_zfc m l (word.mp i).1
  have w := t.1.omega_mem
  have a := in_observed m l i
  rw [lower_same m t.1 i a] at d
  have c := counting m l i (lower_ideal t.1 a) ((lower_iff t.1 a).mpr (Computes.refl a))
    w le_rfl (lower_size t a) n d
  exact ⟨c,counting m l i (real_ideal t.1) a n.mem (n.above t.1 w).le
    (real_size t n c) p h⟩

theorem relative_cone (m : ModelsZF M) (l : L ∈ M) (h : DeterminedFrom M L W₀) :
    Cone M (fun x => Good (localWorld M L x) ∧
      ∀ A ∈ pool M L (observed M L x), IsPayoff (localWorld M L x) W₀ A ∧
        WinnerIn (localWorld M L x) W₀ A) := by
  obtain ⟨p,v,q⟩ := one_cone m l h
  refine ⟨_,v,?_⟩
  intro x j e
  obtain ⟨a,b⟩ := q x j e
  obtain ⟨k,d⟩ := observed_reflects m l j a
  have t := local_zfc m l (word.mp j).1
  obtain ⟨α,n⟩ := next_exists t.1 t.1.omega_mem
  obtain ⟨β,p⟩ := next_exists t.1 n.mem
  exact ⟨⟨t,⟨_,_,n,p,local_equalities m l j a b n p⟩,d⟩,k⟩

theorem empty_world (m : ModelsZF M) (i : x ∈ M) : localWorld M ∅ x = Fixed M x := by
  have o : Def M (Params {x}) ∅ := parameter m.empty (.inl (by simp))
  exact ZFSet.ext fun _ =>
    ⟨fun a => mono m (Referee.pair_def m o (own i)) a,fun a => mono m (right_def m m.empty i) a⟩

theorem empty_pool (m : ModelsZF M) (i : Y ∈ M) : pool M ∅ Y = family M Y := by
  ext A
  rw [pool_iff,family_iff]
  have o : Def M (Params {Y}) ∅ := parameter m.empty (.inl (by simp))
  exact and_congr Iff.rfl ⟨fun a => substitute a (Referee.pair_def m o (own i)),
    fun a => substitute a (right_def m m.empty i)⟩

/-- §§22.7 and 22.8(i) on one and the same Baire-space Turing cone. -/
theorem integer_cone (m : ModelsZF M) (h : DeterminedOD M W₀) :
    Cone M (fun x => Reflects M x ∧ Good (Fixed M x)) := by
  obtain ⟨p,v,q⟩ := relative_cone m m.empty (determined_empty m h)
  refine ⟨_,v,?_⟩
  intro x j e
  obtain ⟨a,b⟩ := q x j e
  have z : observed M ∅ x = rows M x := congrArg (sequences · W₀) (empty_world m (word.mp j).1)
  rw [empty_world m (word.mp j).1] at a b
  rw [z,empty_pool m (Parameters.sub (rows_mem m (word.mp j).1))] at b
  exact ⟨b,a⟩

end
end V3Reflection
