import Continuum.LotteryOrder
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L

def slice (P s D : Z) := P.sep fun p => pair s p ∈ D

theorem slice_mem (n : ModelsZF N) (a : P ∈ N) (b : s ∈ N) (c : D ∈ N) :
    slice P s D ∈ N := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep n a ![s,D] (by intro i; fin_cases i; exact b; exact c)

theorem fixed_iff : x ∈ prod {s} G ↔ ∃ p ∈ G, x = pair s p := by
  rw [mem_prod]
  constructor
  · rintro ⟨a,i,h⟩
    rwa [mem_singleton.mp i] at h
  exact fun h => ⟨_,mem_singleton.mpr rfl,h⟩

namespace Site
variable (d : Site L s P R t u) (z₀ : L.IsTransitive) (l : s ∈ L)
include d z₀ l

theorem dense (h : Dense (fun x => x ∈ O₀) (relates R₁) D) :
    Dense (fun x => x ∈ P) (relates R) (slice P s D) := by
  refine ⟨fun _ v => (mem_sep.mp v).1,?_,?_⟩
  · intro p k
    obtain ⟨x,i,j⟩ := h.2.1 _ (d.point z₀ l k)
    obtain ⟨q,e,rfl,w⟩ := d.left j
    exact ⟨_,mem_sep.mpr ⟨e,i⟩,w⟩
  intro p i q j w
  obtain ⟨a,b⟩ := mem_sep.mp i
  exact mem_sep.mpr ⟨j,h.2.2 _ b _ (d.point z₀ l j) (d.lift z₀ l j a w)⟩

theorem generic (n : ModelsZF N) (k : L ∈ N) (g : Generic N P R G) :
    Generic N O₀ R₁ (prod {s} G) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨p,h⟩ := g.nonempty
    exact ⟨_,fixed_iff.mpr ⟨_,h,rfl⟩⟩
  · intro x h
    obtain ⟨p,i,rfl⟩ := fixed_iff.mp h
    exact d.point z₀ l (g.cond _ i)
  · intro x h y _ r
    obtain ⟨p,i,rfl⟩ := fixed_iff.mp h
    obtain ⟨q,j,rfl,b⟩ := d.right r
    exact fixed_iff.mpr ⟨q,g.upward _ i _ j b,rfl⟩
  · intro x h y r
    obtain ⟨p,i,rfl⟩ := fixed_iff.mp h
    obtain ⟨q,j,rfl⟩ := fixed_iff.mp r
    obtain ⟨a,b,e,f⟩ := g.directed _ i _ j
    exact ⟨_,fixed_iff.mpr ⟨a,b,rfl⟩,d.lift z₀ l (g.cond _ b) (g.cond _ i) e,
      d.lift z₀ l (g.cond _ b) (g.cond _ j) f⟩
  intro D i h
  obtain ⟨p,j,w⟩ := g.meet _ (slice_mem n (n.trans _ k d.1) (n.trans _ k l) i) (d.dense z₀ l h)
  exact ⟨_,fixed_iff.mpr ⟨p,j,rfl⟩,(mem_sep.mp w).2⟩

end Site

end
end CanonicalContinuum.Parameters
