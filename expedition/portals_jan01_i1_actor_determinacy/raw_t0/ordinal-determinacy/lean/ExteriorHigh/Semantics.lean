import ExteriorHigh.Forces
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Forcing Iteration
variable {μ : Ord} {p : Z}

theorem checked (b : Base M P R) (gen : Generic M P R g) (hp : p ∈ g)
    (v : Fin 6 → Z) (hv : InModel M v) :
    Holds (extension M g) sentence (val g ∘ (check p ∘ v)) ↔
    Covers (extension M g) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have eq : val g ∘ (check p ∘ v) = v := funext fun i => val_check hp (v i)
  rw [eq]
  exact sat (b.zf gen) v (fun i => b.ground gen (hv i))

theorem params (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (ht : T ∈ M) (hh : H ∈ M) : InModel M ![omegaZ,X,U,V,T,H] := by
  intro i; fin_cases i
  · exact m.omega_mem
  · exact hx
  · exact hu
  · exact hv
  · exact ht
  · exact hh

theorem forced_sound (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    {t : PairTrees (Letter X) (Letter U) (Letter V)} (ht : TreePairIn M t)
    (f : Forced M μ.toZFSet X U V (treeZ t.positive) (treeZ t.negative))
    (E : Z) (k : Bound.SmallExtension M μ E) :
    t.Covers (Tracks E X) (Tracks E U) (Tracks E V) := by
  obtain ⟨P,R,o,a,g,h,ev⟩ := k
  have b : Base M P R := ⟨m,o⟩
  obtain ⟨p,hp⟩ := h.nonempty
  have eq : E = extension M g := by
    ext y
    exact (ev y).trans (eval_extension _ _ _).symm
  subst E
  have v := params m hx hu hv ht.1 ht.2
  have u := b.ground h
  exact (covers_iff (b.zf h) (u hx) (u hu) (u hv) t).mp ((checked b h hp _ v).mp
    (b.sound h hp _ _ (fun i => check_mem m (b.point (h.cond _ hp)) (v i))
      (f P R o a p (h.cond _ hp))))

theorem forced_complete (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    {t : PairTrees (Letter X) (Letter U) (Letter V)} (ht : TreePairIn M t)
    (h : ∀ E, Bound.SmallExtension M μ E → t.Covers (Tracks E X) (Tracks E U) (Tracks E V)) :
    Forced M μ.toZFSet X U V (treeZ t.positive) (treeZ t.negative) := by
  intro P R o a p hp
  have b : Base M P R := ⟨m,o⟩
  have v := params m hx hu hv ht.1 ht.2
  apply (b.semantics cnt hp _ _ (fun i => check_mem m (b.point hp) (v i))).mpr
  intro g gen hg
  have u := b.ground gen
  exact (checked b gen hg _ v).mpr
    ((covers_iff (b.zf gen) (u hx) (u hu) (u hv) t).mpr
      (h _ ⟨P,R,o,a,g,gen,eval_extension M g⟩))

/-- A single pair is chosen before the order. Both its old projections and
the forcing test are explicit. -/
def AtBound (M X A : Z) (μ : Ord) :=
  ∃ γ ν : Ord, γ.toZFSet ∈ M ∧ ν.toZFSet ∈ M ∧
    ∃ t : PairTrees (Letter X) (Letter γ.toZFSet) (Letter ν.toZFSet),
      TreePairIn M t ∧
      t.Represents (Tracks M X) (Tracks M _) (Tracks M _) (fun x => playZ x ∈ A) ∧
      Forced M μ.toZFSet X γ.toZFSet ν.toZFSet (treeZ t.positive) (treeZ t.negative)

def Absolute (M X A : Z) := ∀ μ : Ord, μ.toZFSet ∈ M → AtBound M X A μ

theorem absolute_pair (m : ModelsZF M) (hx : X ∈ M) (h : AtBound M X A μ) :
    AbsolutePair M X A (Bound.SmallExtension M μ) := by
  obtain ⟨γ,ν,a,b,t,i,g,f⟩ := h
  exact ⟨γ,ν,a,b,t,i,g,forced_sound m hx a b i f⟩

theorem of_countable (m : ModelsZF M) (cnt : (M : Set Z).Countable) (hx : X ∈ M)
    (h : AbsolutePair M X A (Bound.SmallExtension M μ)) : AtBound M X A μ := by
  obtain ⟨γ,ν,a,b,t,i,g,f⟩ := h
  exact ⟨γ,ν,a,b,t,i,g,forced_complete m cnt hx a b i f⟩

end
end UniversalDet.ExteriorHigh
