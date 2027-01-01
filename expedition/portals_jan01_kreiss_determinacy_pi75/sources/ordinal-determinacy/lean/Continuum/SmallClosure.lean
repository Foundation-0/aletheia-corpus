import Continuum.PmaxResult

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet

/-- Membership in the least transitive cover of a single point. -/
def Below (M x y : Z) := ∀ T ∈ M, (∀ u ∈ T, ∀ v ∈ u, v ∈ T) → x ∈ T → y ∈ T

def closure (M x : Z) := M.sep (Below M x)

theorem root (h : x ∈ M) : x ∈ closure M x := mem_sep.mpr ⟨h,fun _ _ _ u => u⟩

theorem trans (m : ModelsZF M) : (closure M x).IsTransitive := by
  intro y h z u
  obtain ⟨a,b⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨m.trans _ a u,fun T k t v => t _ (b T k t v) z u⟩

theorem bounded (m : ModelsZF M) (h : x ∈ M) :
    ∃ T ∈ M, T.IsTransitive ∧ x ∈ T := by
  have a := Gap.up m (m.rankOrdinal h)
  exact ⟨_,m.rank_mem a,rankIn_trans m.trans _,rankIn_iff.mpr ⟨h,Order.lt_succ _⟩⟩

theorem closure_mem (m : ModelsZF M) (h : x ∈ M) : closure M x ∈ M := by
  obtain ⟨T,t,b,u⟩ := bounded m h
  have e : closure M x = T.sep (Below M x) := by
    ext y
    rw [closure,mem_sep,mem_sep]
    exact ⟨fun z => ⟨z.2 _ t b u,z.2⟩,fun z => ⟨m.trans _ t z.1,z.2⟩⟩
  have f : Expressible (fun M (v : Option (Fin 1) → Z) => Below M (v (some 0)) (v none)) := by
    firstOrder
  rw [e]
  exact f.sep m t (fun _ => x) (fun _ => h)

theorem least (m : ModelsZF M) (h : x ∈ M) (t : T.IsTransitive) (a : x ∈ T) :
    closure M x ⊆ T := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    let L := (closure M x).sep fun y => y = x ∨ ∃ u ∈ x, Below M u y
    have f : Expressible (fun M (v : Option (Fin 1) → Z) =>
        v none = v (some 0) ∨ ∃ u ∈ v (some 0), Below M u (v none)) := by firstOrder
    have v : L ∈ M := f.sep m (closure_mem m h) (fun _ => x) (fun _ => h)
    have k : x ∈ L := mem_sep.mpr ⟨root h,.inl rfl⟩
    have s : L.IsTransitive := by
      intro y i z j
      obtain ⟨r,q⟩ := mem_sep.mp i
      refine mem_sep.mpr ⟨trans m _ r j,.inr ?_⟩
      rcases q with rfl|⟨u,b,p⟩
      · exact ⟨z,j,fun _ _ _ w => w⟩
      exact ⟨u,b,fun U w e c => e _ (p U w e c) z j⟩
    intro y j
    obtain ⟨i,p⟩ := mem_sep.mp j
    rcases (mem_sep.mp (p L v s k)).2 with rfl|⟨u,b,d⟩
    · exact a
    exact ih u b (m.trans _ h b) (t _ a b) (mem_sep.mpr ⟨i,d⟩)

theorem closure_eq (m : ModelsZF M) (n : ModelsZF N) (h : x ∈ M) (k : x ∈ N) :
    closure M x = closure N x :=
  ZFSet.ext fun _ => ⟨fun u => least m h (trans n) (root k) u,fun u => least n k (trans m) (root h) u⟩

end
end CanonicalContinuum.Star
