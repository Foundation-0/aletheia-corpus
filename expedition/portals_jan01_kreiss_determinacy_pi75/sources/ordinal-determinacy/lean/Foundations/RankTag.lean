import Foundations.RestrictedGraphs

/-! Recover the tag used by the frozen derived-measure proof from
ordinary elementarity on rank segments satisfying ZF. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}

def rankTag := tagSet (fun _ => ∅) (fun _ => False)
def TaggedWorld (D : Z) : Expanded := ⟨D,rankTag⟩

def Mark (D z : Z) :=
  ∃ n ∈ D, (∀ x ∈ n, x ≠ x) ∧ ∃ x ∈ D, ∃ a ∈ D, ∃ p ∈ D,
    z = pair n p ∧ p = pair x a ∧ RankIs D x a

theorem mark_code : Expressible (fun W (v : Fin 1 → Z) => Mark W (v 0)) := by
  unfold Mark
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  iterate 3 apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply rank_is

theorem mark_iff (m : ModelsZF D) {z : Z} (hz : z ∈ D) : Mark D z ↔ rankTag z := by
  have zero : natZ 0 = ∅ := by simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero]
  constructor
  · rintro ⟨n,_,w,x,hx,a,ha,p,_,rfl,rfl,k⟩
    have e : n = natZ 0 := by
      rw [zero]
      exact ZFSet.ext fun _ => iff_of_false (fun h => w _ h rfl) (notMem_empty _)
    exact ⟨0,x,a,by rw [e],((rankIs_iff m hx ha).mp k).symm⟩
  rintro ⟨n,x,a,rfl,k⟩
  match n with
  | 0 =>
    have p := snd_in m.trans hz
    have hx := fst_in m.trans p
    have ha := snd_in m.trans p
    refine ⟨natZ 0,zero.symm ▸ m.empty,?_,x,hx,a,ha,_,p,rfl,rfl,(rankIs_iff m hx ha).mpr ?_⟩
    · rw [zero]
      exact fun _ h => (notMem_empty _ h).elim
    exact Eq.symm k
  | 1 => exact (notMem_empty _ k).elim
  | _+2 => exact False.elim k

def tags : Language := ⟨.eq 0 0,mark_code.choose⟩

theorem described (m : ModelsZF M) : Describes tags M (TaggedWorld M) :=
  ⟨fun _ h => h,fun _ h => iff_of_true rfl h,
    fun _ h => (mark_code.choose_spec M m.trans (fun _ => False) (fun _ => _) (fun _ => h)).trans
      (mark_iff m h)⟩

theorem tagged (m : ModelsZF M) (d : ModelsZF (rankIn M θ)) (v : ModelsZF (rankIn M ζ))
    (ht : θ.toZFSet ∈ M) (lim : IsSuccLimit θ) (big : Ordinal.omega0 < δ) (lt : δ < θ)
    (e : Elementary (fun _ => False) (rankIn M θ) (rankIn M ζ) i) (jump : MovesPast i δ θ) :
    Tagged M (fun _ => ∅) (fun _ => False) δ θ ζ i := by
  let j : Image (rankIn M θ) := ⟨_,v.trans,i,e,
    fun n => jump.1 _ ((Ordinal.natCast_lt_omega0 n).trans big),jump.1 _ big⟩
  exact ⟨m,fun _ l => m.trans _ ht (Ordinal.toZFSet_mem_toZFSet_iff.mpr l),
    lim,big,lt,jump,expanded_map (i := j) (N := TaggedWorld) (described d) (described v)⟩

end
end UniversalDet.Foundations.Extender
