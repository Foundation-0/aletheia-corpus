import UniversalDet.NameAction
import UniversalDet.IterationMatching

/-! Weak homogeneity, proved by a change of names in the ground. No
theorem about ZF preservation in the extension is needed. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration
variable {P R M G A L t V : Z} {α : Type}

theorem action_inclusion (m : ModelsZF M) (ha : A ∈ M) (sub : A ⊆ prod P P) :
    extension M (Iteration.pull P A G) ⊆ extension M G := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (eval_extension _ _ _).mp hx
  exact (eval_extension _ _ _).mpr
    ⟨_,((act_recursive m ha).total hu).1,val_act sub G u⟩

theorem invariant (m : ModelsZF M) (hp : P ∈ M) (ha : A ∈ M)
    (h : Permutes P R L A) (hg : G ⊆ P) :
    extension M (Iteration.pull P A G) = extension M G := by
  have k : Permutes P R ∅ A :=
    ⟨h.func,h.onto,h.one,h.respects,fun _ hx => (notMem_empty _ hx).elim⟩
  have sub : Iteration.pull P A G ⊆ P := fun _ hx => (mem_sep.mp hx).1
  have l := action_inclusion (G := Iteration.pull P A G) m
    (transpose_mem m hp ha) k.transposed.func.1
  rw [k.pull_transpose sub,h.push_pull hg] at l
  exact ZFSet.ext fun _ => ⟨fun hx => action_inclusion m ha h.func.1 hx,fun hx => l hx⟩

def IsTop (P R t : Z) := t ∈ P ∧ ∀ p ∈ P, relates R p t

theorem IsTop.compatible (ht : IsTop P R t) (p q : Z) :
    PrefixCompatible R {t} p q := by
  refine ⟨t,mem_singleton.mpr rfl,?_⟩
  intro a ha _
  rw [mem_singleton.mp ha]
  exact ht.2 t ht.1

theorem IsTop.member (ht : IsTop P R t) (gen : Generic M P R G) : t ∈ G := by
  obtain ⟨p,hp⟩ := gen.nonempty
  exact gen.upward _ hp _ ht.1 (ht.2 _ (gen.cond _ hp))

def top (M P R t : Z) (φ : Form α) (v : Env α) :=
  ∃ p ∈ P, forces M P R p φ (check t ∘ v)

theorem top_iff (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (ext : Evaluates M V G) [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    top M P R t φ v ↔ Holds V φ v := by
  have eq : V = extension M G :=
    ZFSet.ext fun x => (ext x).trans (eval_extension _ _ x).symm
  rw [eq]
  have h : InModel M (check t ∘ v) := fun i => check_mem b.model (b.point ht.1) (hv i)
  have checked (g : Z) (hg : Generic M P R g) : val g ∘ check t ∘ v = v :=
    funext fun i => val_check (ht.member hg) (v i)
  constructor
  · rintro ⟨p,hp,f⟩
    obtain ⟨A,ha,k,gen',hg,_⟩ := move_generic b.model b.model (fun _ h => h)
      b.order (b.model.sing (b.point ht.1)) hom hp (fun _ _ => ht.compatible _ _) gen
    have z := b.sound gen' hg φ _ h f
    rwa [checked _ gen',invariant b.model b.order.conditions ha k (fun _ hx => gen.cond _ hx)] at z
  · intro a
    have tr := b.truth gen φ _ h
    rw [checked _ gen] at tr
    obtain ⟨p,hp,f⟩ := tr.mp a
    exact ⟨p,gen.cond _ hp,f⟩

end
end UniversalDet.Forcing
