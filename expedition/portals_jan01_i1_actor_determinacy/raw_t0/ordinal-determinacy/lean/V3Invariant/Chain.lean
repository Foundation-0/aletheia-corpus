import V3Invariant.Union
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

private theorem rename [Fintype ι] (e : Elem X Y id) (p : Form ι) (v : ι → Z) (h : InModel X v) :
    Form.sat X (fun _=>False) p v ↔ Form.sat Y (fun _=>False) p v := by
  let u := Fintype.equivFin ι
  have g := e.2 _ (Comparison.Hull.rename u p) (v ∘ u.symm) (fun i=>h _)
  rw [Comparison.Hull.sat_rename,Comparison.Hull.sat_rename] at g
  simpa [Function.comp_def] using g

private theorem Stage.chain_iff (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (p : Form ι) [fi : Fintype ι] (v : ι → Z)
    (k : SupercompactIn M κ) (h : Stage M A κ X) (t : InModel X v) :
    Form.sat X (fun _=>False) p v ↔ Form.sat (I M A) (fun _=>False) p v := by
  induction p generalizing κ X fi with
  | eq => rfl
  | mem => rfl
  | pred => rfl
  | neg p ih =>
    simp only [Form.sat]
    exact not_congr (ih v k h t)
  | conj p q i j =>
    simp only [Form.sat]
    exact and_congr (i v k h t) (j v k h t)
  | @ex α p ih =>
    constructor
    · rintro ⟨x,e,r⟩
      exact ⟨x,I.member d w a k h e,(ih _ k h (Limit.in_bind e t)).mp r⟩
    rintro ⟨x,e,r⟩
    have y : (max κ x.rank).toZFSet ∈ M := by
      rcases le_total κ x.rank with b | b
      · rw [max_eq_right b]
        exact d.m.1.rankOrdinal (mem_sep.mp e).1
      rw [max_eq_left b]; exact k.2.1.1
    obtain ⟨η,u,l⟩ := d.u _ y
    obtain ⟨f,g⟩ := max_lt_iff.mp u
    obtain ⟨Y,q,_⟩ := d.stage w a l
    have b := h.chain d w a k l f q
    have m := I.low d w a l q e g
    exact (rename b (.ex p) v t).mpr
      ⟨x,m,(ih _ l q (Limit.in_bind m (show InModel Y v from fun i=>b.maps (t i)))).mpr r⟩

theorem Stage.union_elem (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : SupercompactIn M κ) (h : Stage M A κ X) :
    Elem X (I M A) id :=
  ⟨fun _ u=>I.member d w a k h u,fun _ p v t=>h.chain_iff d w a p v k t⟩

theorem I.zfc (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A) :
    ModelsZFC (I M A) := by
  obtain ⟨κ,_,k⟩ := d.u _ d.m.1.omega_mem
  obtain ⟨X,h,_⟩ := d.stage w a k
  exact (h.union_elem d w a k).zfc_up (h.zfc d w a k) (transitive d a)

theorem I.elementary (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) : Elem (Cut M A δ) (I M A) id := by
  obtain ⟨κ,_,k⟩ := d.u _ l.old
  obtain ⟨X,h,_⟩ := d.stage w a k
  have e := h.elementary d w a l k
  have t := h.union_elem d w a k
  exact ⟨fun _ u=>t.maps (e.maps u),fun _ p v u =>
    (e.2 _ p v u).trans (t.2 _ p v (fun i=>e.maps (u i)))⟩

theorem I.rank (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) :
    Cut M A δ = rankIn (I M A) δ := by
  have v := inaccessible (d.hod a.1) (d.measurable w a.1 l)
  exact cut_eq (elementary d w a l) (d.cut_zfc w a l).1 (transitive d a)
    (v.cardinal.limit (d.hod a.1).1 v.uncountable.le)
    (fun _ e=>d.ord (d.m.1.trans _ l.old (Ordinal.toZFSet_mem_toZFSet_iff.mpr e))
      (isOrdinal_toZFSet _))

end
end V3Invariant
