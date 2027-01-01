import Foundations.NamedGraph

/-! Two tables can be compared without amalgamating the generics.
Each simultaneous pattern of two image columns is already realized
by a pair of ground columns, since the column sets have small rank. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a b : Z}

def Column (K T a : Z) := K.sep fun q => pair q a ∈ T

theorem column_mem (v : ModelsZF V) (hk : K ∈ V) (ht : T ∈ V) (ha : a ∈ V) :
    Column K T a ∈ V := by
  have c : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    pair (w none) (w (some 0)) ∈ w (some 1)) := by firstOrder
  exact c.sep v hk ![a,T] (by intro j; fin_cases j; exact ha; exact ht)

def SmallColumns (D V K : Z) (i : Z → Z) := ∀ A ∈ V, A ⊆ K → A ∈ D ∧ i A = A

theorem columns_small (e : Tagged M (fun _ => ∅) (fun _ => False) δ θ ζ i)
    (kd : κ < δ) : SmallColumns (rankIn M θ) (rankIn M ζ) (rankIn M κ) i := by
  intro A h s
  have r := ((rank_mono s).trans (rankIn_le _ _)).trans_lt kd
  exact ⟨rankIn_iff.mpr ⟨low h,r.trans e.src⟩,e.fixed (low h) r⟩

theorem realize (d : ModelsZF D) (v : ModelsZF V)
    (e : Elementary (fun _ => False) D V i)
    (hk : K ∈ V) (small : SmallColumns D V K i) (hx : X ∈ D) (ht : T ∈ D) (hs : S ∈ D)
    (ha : a ∈ i X) :
    ∃ b ∈ X, (∀ p ∈ K, pair p a ∈ i T ↔ pair p b ∈ T) ∧
      ∀ q ∈ K, pair q a ∈ i S ↔ pair q b ∈ S := by
  have hl := v.trans _ (e.maps hx) ha
  obtain ⟨w,h⟩ := small K hk (fun _ k => k)
  obtain ⟨u,hu⟩ := small _ (column_mem v hk (e.maps ht) hl) sep_subset
  obtain ⟨r,hr⟩ := small _ (column_mem v hk (e.maps hs) hl) sep_subset
  have code : Expressible (fun _ (f : Fin 6 → Z) =>
      ∃ b ∈ f 0, (∀ p ∈ f 1, p ∈ f 2 ↔ pair p b ∈ f 3) ∧
        ∀ q ∈ f 1, q ∈ f 4 ↔ pair q b ∈ f 5) := by firstOrder
  have hv : InModel D ![X,K,Column K (i T) a,T,Column K (i S) a,S] := by
    intro j; fin_cases j; exact hx; exact w; exact u; exact ht; exact r; exact hs
  have l : ∃ b ∈ X, (∀ p ∈ K, p ∈ Column K (i T) a ↔ pair p b ∈ T) ∧
        ∀ q ∈ K, q ∈ Column K (i S) a ↔ pair q b ∈ S := by
    apply (code.transfer e d.trans v.trans _ hv).mpr
    change ∃ b ∈ i X, (∀ p ∈ i K, p ∈ i (Column K (i T) a) ↔ pair p b ∈ i T) ∧
      ∀ q ∈ i K, q ∈ i (Column K (i S) a) ↔ pair q b ∈ i S
    rw [h,hu,hr]
    exact ⟨_,ha,fun _ p => mem_sep.trans (and_iff_right p),fun _ p => mem_sep.trans (and_iff_right p)⟩
  obtain ⟨b,hb,t,s⟩ := l
  exact ⟨b,hb,fun _ p => (mem_sep.trans (and_iff_right p)).symm.trans (t _ p),
    fun _ p => (mem_sep.trans (and_iff_right p)).symm.trans (s _ p)⟩

end
end UniversalDet.Foundations.Extender
