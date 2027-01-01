import Foundations.StretchLabels

/-! Against any actual branch, every response to a correctly coded
upper label leads to a uniformly smaller ordinal for the next node.
No restriction is imposed on the size of the witness alphabet. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}

def Below (T K F t v : Z) (α : Ord) :=
  Arena.Lower α.toZFSet F (pair (prod T K) (pair t v))

theorem member (m : ModelsZF M) (k : ModelsZF K) (hk : K ∈ M)
    (b : B ∈ M) (h : Codes M omegaZ K (pair I A) B) (p : v ∈ A) : v ∈ K ∧ v ∈ B := by
  obtain ⟨_,i,_,a,e,t,g⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have l := trace m (m.trans _ hk i) (m.trans _ hk a) hk b t.trans k.trans g
  exact ⟨k.trans _ a p,(mem_inter.mp (l ▸ p)).1⟩

theorem descent (d : System M (rankIn M δ) T E F) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (t' : t ∈ T) (v' : v ∈ rankIn M δ)
    (r : Below T (rankIn M δ) F t v α)
    (s' : s ∈ T) (x' : x ∈ rankIn M δ) (e : Edge M E t x s) :
    ∃ β < α, ∃ U ∈ M, U ⊆ rankIn M δ ∧
      (∀ u ∈ rankIn M δ, Codes M omegaZ (rankIn M δ) u U →
        Presents (rankIn M δ) omegaZ v (pair x u)) ∧
      ∀ w ∈ U, Below T (rankIn M δ) F s w β := by
  obtain ⟨a,i,j⟩ := r
  obtain ⟨β,ba,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i
  have g := Inference.below d.model (d.model.product d.tree d.large) d.deriv
    (pair_mem_prod.mpr ⟨t',v'⟩) j
  obtain ⟨_,P,_,k,l⟩ := g
  obtain ⟨_,_,_,W,h,c,r⟩ := rules_iff.mp k
  obtain ⟨U,u,y,b⟩ := r _ s' _ x' e
  exact ⟨β,ba,U,u,fun _ q => y.1 _ q,fun _ q z => realize d.model unb sc h c (b _ q z),
    fun _ q => l _ ((y.2 _ (y.1 _ q)).mp q)⟩

end
end UniversalDet.Foundations.Stretch
