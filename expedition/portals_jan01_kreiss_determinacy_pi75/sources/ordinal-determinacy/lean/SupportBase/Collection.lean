import SupportBase.Selector

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}

theorem ord_in : Includes (Admits H) := fun _ h => .inl h

theorem zero (m : ModelsZF D) : Local D H ∅ := by
  simpa [natZ] using number m (ord_in (H := H)) 0

theorem omega (m : ModelsZF D) : Local D H omegaZ :=
  atom m.omega_mem (.inl (isOrdinal_toZFSet _))

theorem Local.power (m : ModelsZF D) (p : Local D H X) : Local D H (powers D X) := by
  refine Names.write (F := fun _ X _ _ _ y => y ⊆ X) m ?_ p p p p (m.power _ p.1) ?_
  · intro ι i j k l r
    firstOrder
  exact fun _ hy => mem_powers.trans (and_iff_right hy)

theorem reals (m : ModelsZF D) : Local D H (Cantor D) := Local.power m (omega m)

theorem Local.pair (m : ModelsZF D) (p : Local D H X) (q : Local D H A) :
    Local D H (ZFSet.pair X A) := by
  refine Names.apply_four (F := fun _ X A _ _ y => y = ZFSet.pair X A)
    m ?_ p q p q (m.ordered p.1 q.1) (fun _ _ => Iff.rfl)
  intro ι i j k l r
  firstOrder

def fixedOp : Operation := fun M X Z A _ y => y ⊆ X ∧ ∃ e ∈ M, RelL M Z A e ∧ Eval M e y

theorem fixed_code : OrdinalDefinition.Code fixedOp := by
  intro ι i j k l r
  unfold fixedOp
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  exact Expressible.conj (rel_code _ _ _) (eval_code _ _)

structure Inner (D H A : Z)  : Prop extends Base D H where
  a : A ∈ H
  out : H = sectionL D ∅ A
  inside : H = sectionL H ∅ A

theorem inner (m : ModelsZF D) (a : A ∈ D) (t : Theta D K) (s : A ⊆ K) :
    Inner D (sectionL D ∅ A) A := by
  obtain ⟨r,h,i,b,v⟩ := Coding.inner m a t.1 t.2.1 s
  exact ⟨⟨m,h,r,fun x k o => (i x o).mpr k⟩,b,rfl,v⟩

def AllLocal (D H X Y : Z) := Local D H Y ∧ ∀ y, y ∈ Y ↔ y ⊆ X ∧ Local D H y

theorem Inner.all_local (f : Inner D H A) (u : Local D H X) : ∃ Y, AllLocal D H X Y := by
  have m := f.m
  obtain ⟨Y,h,b⟩ := separate m fixed_code u (zero m) (f.atom f.a) u (m.power _ u.1)
    (fun _ hy k => mem_powers.mpr ⟨hy,k.1⟩)
  have r : ∀ e, RelL D ∅ A e ↔ e ∈ H := by
    intro e
    rw [rel_iff m m.empty (f.sub f.a)]
    exact (mem_section m m.empty (f.sub f.a)).symm.trans (by rw [←f.out])
  refine ⟨_,h,?_⟩
  intro y
  constructor
  · intro l
    obtain ⟨s,e,_,q,k⟩ := (b y (m.trans _ h.1 l)).mp l
    exact ⟨s,f.sound ⟨_,(r e).mp q,k⟩⟩
  rintro ⟨s,q⟩
  obtain ⟨e,v,l⟩ := f.complete q
  exact (b _ q.1).mpr ⟨s,_,f.sub v,(r e).mpr v,l⟩

end Names
end
end VerificationMaster.Support
