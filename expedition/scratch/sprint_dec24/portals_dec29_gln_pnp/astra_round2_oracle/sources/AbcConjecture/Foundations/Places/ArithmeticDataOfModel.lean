module

public import AbcConjecture.Foundations.Places.Alphabets
public import AbcConjecture.Foundations.Places.Folner
public import AbcConjecture.Foundations.Places.RunBound
public import AbcConjecture.Foundations.Places.Reduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem Bars.exists_continuous_join {M : FiniteLengthSystem.{0} ℚ} {T : Closed} (b : Bars M T) (hm : M.mass = 1) :
    ∃ joinMap : M.F → T.X, Continuous joinMap ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.pw (-β) (b.bar (y.step β))) (joinMap y).pt.1 :=
  T.exists_continuous_nuTilde (𝔏 := M.Sub Unit) hm b.bar (fun S => (b.pure S).1) fun S => (b.pure S).2

def Bars.place {M : FiniteLengthSystem.{0} ℚ} {T : Closed} (b : Bars M T) (hm : M.mass = 1) : Place (M.Sub Unit) where
  T := T
  mass_one := hm
  bar := b.bar
  pure S := (b.pure S).1
  rk_bar S := (b.pure S).2
  B := Set.univ
  cconv := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨Chain.o, trivial⟩⟩
  joinMap := (b.exists_continuous_join hm).choose
  nuTilde_mem _ := trivial
  nuTilde_continuous := (b.exists_continuous_join hm).choose_spec.1
  nuTilde_isLUB := (b.exists_continuous_join hm).choose_spec.2

theorem Full.exists_arith (Z : Full) : Nonempty Arith := by
  have D : ∀ ℓ : Nat.Primes, Z.Local ℓ := fun ℓ => (Z.exists_local ℓ.2).some
  have r : ∀ P : Nat.Primes, Reduction Z.partitionPartyModelAtZero (D P).bars (Kbar P) :=
    fun P => ((D P).exists_reduction P).some
  exact ⟨{
    toLeveledPartitionPartyModel := Z.partitionPartyModelAtZero
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).bars.place Z.rep.mass
    B_univ := fun _ => rfl
    ell := fun ℓ => (D ℓ).atPrime ℓ.2
    bar := fun ℓ => (D ℓ).bars.bar
    bar_unit := fun _ _ => rfl
    bar_pure := fun ℓ => (D ℓ).bars.pure
    bar_oplus := fun ℓ => (D ℓ).bars.oplus
    bar_comap := fun ℓ => (D ℓ).bars.comap
    bar_map := fun ℓ => (D ℓ).bars.map
    actT := fun ℓ => (D ℓ).act
    actT_bar := fun ℓ g _ _ S => (D ℓ).act_bar ℓ.2 g S
    weighted_index_sum_le_cost := Z.exists_coupling_of_chain D
    res := fun P => (r P).res
    red := fun P => (r P).red
    reduction_length := fun P => (r P).reduction_length
    red_F := fun P => (r P).red_F
    red_act := fun P => (r P).red_act
    red_oplus := fun P => (r P).red_oplus
    red_map := fun P => (r P).red_map }⟩

theorem arith_of_model (m : Model) : Nonempty Arith :=
  let ⟨m'⟩ := m.toModelOn.exists_name
  let ⟨P⟩ := m'.exists_pModel
  let ⟨Z⟩ := P.exists_full
  Z.exists_arith

end AbcFoundations
