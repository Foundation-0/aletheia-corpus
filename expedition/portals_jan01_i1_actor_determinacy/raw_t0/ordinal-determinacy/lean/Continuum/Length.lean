import Continuum.Recipe
import Continuum.Family
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}

open CanonicalContinuum.Tag
variable {β₀ κ : UniversalDet.Ord}

theorem Def.by_unique {n : ℕ} {S : Z → Env (Option (Fin n)) → Prop}
    (m : ModelsZF M) (k : A ∈ M) (e : Expressible S) (v : Env (Fin n))
    (h : ∀ i, Def M T (v i)) (a : ∀ y ∈ M, S M (bindVar y v) ↔ y = A) : Def M T A :=
  ⟨k,((Pred.of_code m e).constants h).change fun _ b => a _ (b ())⟩

def OrdTest (x : Z) :=
  (∀ a ∈ x, ∀ b ∈ a, b ∈ x) ∧ ∀ a ∈ x, ∀ b ∈ a, ∀ c ∈ b, c ∈ a

theorem ord_test : OrdTest x ↔ x.IsOrdinal :=
  ⟨fun ⟨a,b⟩ => ⟨fun _ h _ k => a _ h _ k,fun l k h => b _ h _ k _ l⟩,
    fun o => ⟨fun _ h _ k => o.isTransitive _ h k,
      fun _ h _ k _ l => (o.mem h).isTransitive _ k l⟩⟩

def NextLimit (x y : Z) :=
  OrdTest y ∧ Limit.NoLast y ∧ x ∈ y ∧ ∀ z ∈ y, x ∈ z → ¬ Limit.NoLast z

theorem least_limit {δ : UniversalDet.Ord} (a : β₀ < δ) (h : Order.IsSuccLimit δ) :
    β₀ + Ordinal.omega0 ≤ δ := by
  apply (Ordinal.add_le_iff Ordinal.omega0_pos.ne').mpr
  intro j hj
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hj
  clear hj
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
    exact h.succ_lt ih

theorem next_limit : NextLimit β₀.toZFSet y ↔ y = Tag.length β₀ := by
  have a : β₀ < β₀ + Ordinal.omega0 := lt_add_of_pos_right _ Ordinal.omega0_pos
  constructor
  · rintro ⟨o,h,b,s⟩
    have e := (ord_test.mp o).toZFSet_rank_eq
    have v := (Limit.noLast_iff y.rank).mp (e.symm ▸ h)
    have k : β₀ < y.rank := Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [e])
    have l := least_limit k v
    have r : y.rank ≤ β₀ + Ordinal.omega0 := le_of_not_gt fun w =>
      s _ (e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr w)
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr a) (extra _)
    exact e.symm.trans (congrArg Ordinal.toZFSet (le_antisymm r l))
  rintro rfl
  refine ⟨ord_test.mpr (isOrdinal_toZFSet _),extra _,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr a,?_⟩
  intro z h b l
  obtain ⟨δ,c,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact (least_limit (Ordinal.toZFSet_mem_toZFSet_iff.mp b) ((Limit.noLast_iff δ).mp l)).not_gt c

theorem length_def (m : ModelsZF M) (d : Def M T β₀.toZFSet) (a : Tag.length β₀ ∈ M) :
    Def M T (Tag.length β₀) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) => NextLimit (v (some 0)) (v none)) := by
    unfold NextLimit OrdTest Limit.NoLast
    firstOrder
  exact Def.by_unique m a e (fun _ => β₀.toZFSet) (fun _ => d) (fun _ _ => next_limit)

end
end CanonicalContinuum.Definition
