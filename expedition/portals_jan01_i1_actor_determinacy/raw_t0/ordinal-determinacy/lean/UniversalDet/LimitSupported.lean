import UniversalDet.LimitFormed

/-!
# A common supported presentation

The earlier tower induction supplies the seed graphs before any
restoration is considered at the present stage. All needed tables
are named in one countable collapse. Every exterior generic over that
collapse gives a ZFC restoration with unbounded extendibles.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {K Θ : Ord} {P R G : Z} {Ω : Cardinal.{0}} {φ : Rule}
    {A : ℕ → Ord → Z} {F : Ord → Ord}

theorem Ready.basis (r : Ready Ω E K) (v : Vopenka Ω) (hk : K < Ω.ord)
    (build : Build E φ K) (start : E 0 = vonNeumann Ω.ord) :
    Basis (E K) :=
  ⟨(r.stage K le_rfl).model,(r.stage K le_rfl).dependent,Seed.supply v r hk build start⟩

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

structure Supported (B : Ord → Prop) : Prop where
  basis : Basis (c.D c.κ)
  links : c.HasLinks B
  structured : c.Structured B
  small : c.Small B

variable {c} {B : Ord → Prop} (h : c.Supported B)
include h

theorem Supported.common : CommonCuts s c.M (c.D c.κ) c.carrier c.relation :=
  c.common_cuts h.links h.structured h.small

theorem Supported.cuts : CofinalCuts s (c.D c.κ) c.G c.carrier c.relation :=
  c.all_cuts h.links h.structured

theorem Supported.model : ModelsZFC (extension (c.D c.κ) c.G) := c.presented.model h.cuts

theorem Supported.extendibles : UnboundedExtendibles (extension (c.D c.κ) c.G) :=
  c.unbounded h.links h.structured

theorem Supported.restore (gen : Generic c.M c.carrier c.relation G) :
    (c.restore gen).Supported B := ⟨h.basis,h.links,h.structured,h.small⟩

end PresentedFrame

theorem present_supported (v : Vopenka Ω) (r : Ready Ω E K) (build : Build E φ K)
    (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Reflected (E K))) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord)
    (f : Frame Ω.ord E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (ord : ∀ i, Good Ω E K A F i → ∃ t, CutOrder s (E K) P R i (A 0 i) (A 1 i) t)
    (formed : ∀ D, Basis D → (D : Set Z).Countable → Formed s D)
    {p : Z} (hp : p ∈ P) {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ (c : PresentedFrame s E g Ω.ord K P R) (B : Ord → Prop),
      (∃ r ∈ c.G, c.π r = p) ∧ (∀ i, B i → Good Ω E K A F (up c.π i)) ∧
        c.Supported B ∧ (∀ x ∈ a, Named c.M c.π x) ∧ ∀ i, Expanded c.M c.N c.π (V i) := by
  obtain ⟨L,hL,t⟩ := (r.basis v f.bound build start).tables
  obtain ⟨c,B,pres,eq,links,sm,names,exp⟩ := present_reflected v r build start pre Q ranks
    small f l u ord hp (hL.union ha) V
  have basis := t c.collapse.toMap c.presented.ground c.stage (fun x hx => names x (Or.inl hx))
  have structure' := c.structured_of (B := B) (formed _ basis c.inner.count)
    (fun _ hi h => PresentedFrame.reflected hi (eq _ h))
  exact ⟨c,B,pres,eq,⟨basis,links,structure',sm⟩,fun x hx => names x (Or.inr hx),exp⟩

end
end UniversalDet.Limit
