import Foundations.Reflection

/-! Supercompactness in the small embedding formulation of Magidor
(The HOD Dichotomy, Theorem 12). The entire embedding graph is in the
ambient set model. This definition is for the external-games hypothesis. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Order Limit Limit.Hierarchy Search.Code.Bounds
variable {M D V x y a G : Z} {α β δ η ζ : Ord} {j : Z → Z}

def SupercompactIn (M : Z) (δ : Ord) :=
  Ordinal.omega0 < δ ∧ CardinalIn M δ ∧
  ∀ κ > δ, κ.toZFSet ∈ M → ∀ a ∈ rankIn M κ,
    ∃ θ < δ, ∃ α < θ, ∃ b ∈ rankIn M θ, ∃ j : Z → Z,
      graphOn (rankIn M (θ+1)) j ∈ M ∧
      Elementary (fun _ => False) (rankIn M (θ+1)) (rankIn M (κ+1)) j ∧
      (∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧ j α.toZFSet = δ.toZFSet ∧ j b = a

def UnboundedSupercompacts (M : Z) :=
  ∀ α : Ord, α.toZFSet ∈ M → ∃ δ > α, SupercompactIn M δ

namespace Magidor

theorem unpack (e : Elementary (fun _ => False) D V j) (d : D.IsTransitive)
    (v : V.IsTransitive) (ha : a ∈ D) (eq : j a = pair x y) :
    (∃ b ∈ D, j b = x) ∧ (∃ c ∈ D, j c = y) := by
  have code : Expressible (fun W (w : Fin 1 → Z) =>
      ∃ b ∈ W, ∃ c ∈ W, w 0 = pair b c) := by firstOrder
  have hv : pair x y ∈ V := eq ▸ e.maps ha
  obtain ⟨b,hb,c,hc,k⟩ := (code.transfer e d v (fun _ => a) (fun _ => ha)).mpr
    ⟨x,fst_in v hv,y,snd_in v hv,eq⟩
  have z := e.ordered d v hb hc (show pair b c ∈ D from k ▸ ha)
  have p := pair_inj.mp (z.symm.trans ((congrArg j k.symm).trans eq))
  exact ⟨⟨b,hb,p.1⟩,c,hc,p.2⟩

theorem below (e : Elementary (fun _ => False) D V j)
    (hα : α.toZFSet ∈ D) (fix : ∀ ξ < α, j ξ.toZFSet = ξ.toZFSet)
    (move : j α.toZFSet = δ.toZFSet)
    (lt : β < δ) (h : ∃ b ∈ D, j b = β.toZFSet) : β < α := by
  obtain ⟨b,hb,t⟩ := h
  have k := (e.mem hb hα).mpr (by rw [move,t]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  rwa [← Ordinal.toZFSet_injective ((fix i hi).symm.trans t)]

theorem recover (m : ModelsZF M) (hg : G ∈ rankIn M η) (lt : α < η)
    (h : History (rankIn M η) G α.toZFSet) : Correct M G α := by
  have src := rankIn_trans m.trans η
  intro i hi
  obtain ⟨low,ev⟩ := correct src h i hi
  have eq : rankIn (rankIn M η) i = rankIn M i := by
    ext z
    simp only [rankIn_iff]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.trans (hi.trans lt)⟩,p.2⟩⟩
  rw [eq] at low ev
  refine ⟨(rankIn_iff.mp low).1,?_⟩
  intro z _
  exact ⟨fun k => (ev _ (snd_in src (src _ hg k))).mp k,fun k => k.symm ▸ (ev _ low).mpr rfl⟩

end Magidor
end
end UniversalDet.Foundations
