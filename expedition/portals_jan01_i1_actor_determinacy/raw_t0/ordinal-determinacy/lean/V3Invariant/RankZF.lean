import V3Invariant.Rank
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

/- Adapted from the supercompact-cut closure argument in
   Foundations.SupercompactCut. Replacement here uses the moving
   critical point, bounded enumeration and a fixed image. -/
open Limit
theorem cut_zf (m : ModelsZF M) (sc : TA.Application.Inaccessible M δ) (rep : Replaces (rankIn M δ)) : ModelsZF (rankIn M δ) := by
  have lim := sc.cardinal.limit m sc.uncountable.le
  refine ⟨rankIn_trans m.trans δ,?_,?_,?_,?_,?_,?_,rep⟩
  · exact rankIn_iff.mpr ⟨m.empty,rank_empty.trans_lt lim.pos⟩
  · intro x hx y hy
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    obtain ⟨c,d⟩ := rankIn_iff.mp hy
    refine rankIn_iff.mpr ⟨m.pair x a y c,?_⟩
    rw [rank_pair]
    exact max_lt (lim.succ_lt b) (lim.succ_lt d)
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨m.union x a,(rank_sUnion_le x).trans_lt b⟩
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    have h : x.powerset ∩ rankIn M δ = x.powerset ∩ M := by
      ext y
      simp only [mem_inter,mem_powerset,rankIn_iff]
      exact ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,(rank_mono k.1).trans_lt b⟩⟩
    rw [h]
    refine rankIn_iff.mpr ⟨m.power x a,?_⟩
    have sub : x.powerset ∩ M ⊆ x.powerset := fun _ k => (mem_inter.mp k).1
    exact (rank_mono sub).trans_lt ((rank_powerset x).trans_lt (lim.succ_lt b))
  · rw [← omegaZ_eq]
    exact rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt sc.uncountable⟩
  · intro n p v hv x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨sep_rank m (m.rank_mem sc.cardinal.1) a p v
      (fun i => (rankIn_iff.mp (hv i)).1),(rank_mono sep_subset).trans_lt b⟩

theorem cut_zfc (m : ModelsZFC M) (sc : TA.Application.Inaccessible M δ) (rep : Replaces (rankIn M δ)) : ModelsZFC (rankIn M δ) := by
  have w := cut_zf m.1 sc rep
  refine ⟨w,?_⟩
  intro a ha ne
  obtain ⟨f,hf,u,p⟩ := m.2 _ (rankIn_iff.mp ha).1 ne
  have r := rank_prod_lt (sc.cardinal.limit m.1 sc.uncountable.le) (rankIn_iff.mp ha).2
    (rankIn_iff.mp (w.union _ ha)).2
  exact ⟨_,rankIn_iff.mpr ⟨hf,(rank_mono u.1).trans_lt r⟩,u,p⟩

theorem Situation.cut_zfc (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (h : OmegaOne M Δ) : ModelsZFC (Cut M A δ) := by
  obtain ⟨κ,l,k⟩ := d.u δ h.old
  obtain ⟨_,_,_,r⟩ := d.step w a h k
  have p := inaccessible (d.hod a.1) (d.measurable w a.1 h)
  exact V3Invariant.cut_zfc (d.hod a.1) p (r.replaces p l)

theorem Situation.presentation (d : Situation M) (w : Weak.Universal (J M))
    (a : A ∈ J M) (h : OmegaOne M Δ) :
    ∃ R ∈ Hod M A, R ⊆ prod Δ Δ ∧ ∃ F ∈ Hod M A, Presentation Δ R (Cut M A δ) F := by
  have m := d.hod a
  obtain ⟨F,f,e⟩ := lists_rank m (d.measurable w a h)
  obtain ⟨R,r,p,t⟩ := present m.1 (d.ord h.old h.ord) (rankIn_trans m.1.trans _) f e
  exact ⟨R,r,p,F,f,t⟩

end
end V3Invariant
