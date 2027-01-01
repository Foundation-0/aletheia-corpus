import UniversalDet.LimitPullMap

/-!
# Relativization with a named predicate

The predicate is coded on the entire ground. Its extension to sets
outside the ground plays no role. In particular the target embedding
family can use a different predicate at each index.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet

variable {α β : Type} {M N R B : Z} {π : Z → Z} {S : Z → Prop}

def annotated {α β : Type} (r b : β) (f : α → β) : Form α → Form β
  | .eq a c => .eq (f a) (f c)
  | .mem a c => .mem (f a) (f c)
  | .pred a => .mem (f a) b
  | .neg p => .neg (annotated r b f p)
  | .conj p q => .conj (annotated r b f p) (annotated r b f q)
  | .ex p => .ex (.conj (.mem none (some r))
      (annotated (some r) (some b) (Option.map f) p))

theorem sat_annotated (sub : R ⊆ M) (p : Form α) (r b : β) (f : α → β)
    (w : β → Z) (hr : w r = R) (hb : w b = B) (hv : InModel R (w ∘ f))
    (code : ∀ x ∈ R, x ∈ B ↔ S x) :
    Holds M (annotated r b f p) w ↔ p.sat R S (w ∘ f) := by
  induction p generalizing β with
  | eq | mem => rfl
  | pred a =>
    rw [← hb] at code
    exact code _ (hv a)
  | neg p ih => exact not_congr (ih r b f w hr hb hv)
  | conj p q ih ih' => exact and_congr (ih r b f w hr hb hv) (ih' r b f w hr hb hv)
  | ex p ih =>
    have h (x : Z) (hx : x ∈ R) :
        Holds M (annotated (some r) (some b) (Option.map f) p) (bindVar x w) ↔
          p.sat R S (bindVar x (w ∘ f)) := by
      rw [ih (some r) (some b) _ _ hr hb, Comparison.Hull.bind_comp]
      rw [Comparison.Hull.bind_comp]
      exact in_bind hx hv
    constructor
    · rintro ⟨x,_,hx,hp⟩
      have hx' : x ∈ w r := hx
      have hxR : x ∈ R := hr ▸ hx'
      exact ⟨x,hxR,(h x hxR).mp hp⟩
    · rintro ⟨x,hx,hp⟩
      have hx' : x ∈ w r := hr.symm ▸ hx
      exact ⟨x,sub hx,hx',(h x hx).mpr hp⟩

theorem Map.expanded (e : Map M N π) (hr : R ∈ M) (hb : B ∈ M)
    {P : Z → Prop} (src : ∀ x ∈ R, x ∈ B ↔ S x)
    (tgt : ∀ x ∈ π R, x ∈ π B ↔ P x)
    [Fintype α] (p : Form α) (v : α → Z) (hv : InModel R v) :
    p.sat R S v ↔ p.sat (π R) P (π ∘ v) := by
  let w := bindVar R (bindVar B v)
  let f : α → Option (Option α) := some ∘ some
  have hw : InModel M w := in_bind hr (in_bind hb (fun i => e.left _ hr (hv i)))
  have he := Iteration.finite_transfer e.elem (annotated none (some none) f p) hw
  have h : InModel (π R) (π ∘ v) :=
    fun i => (e.elem.mem (e.left _ hr (hv i)) hr).mp (hv i)
  have l := sat_annotated (e.left _ hr) p none (some none) f w rfl rfl hv src
  have r := sat_annotated (e.right _ (e.elem.maps hr)) p none (some none) f (π ∘ w) rfl rfl h tgt
  exact l.symm.trans (he.trans r)

variable {T : Z} {θ Θ : Ord} {E D : Ord → Z} {d g : Ord → Ord}

namespace Collapse
variable (c : Collapse M N π θ Θ D E d g T)
include c

theorem data (P : Z → Prop) (i : ℕ) {x y : Z} (hx : x ∈ D 0) (hy : y ∈ D 0) :
    tagData D (P ∘ π) i x y ↔ tagData E P i (π x) (π y) := by
  have m := c.zf c.limit.pos
  have n := c.tower.zf c.tower.lim.pos
  have eq := Iteration.map_rank c.ground m n hx
  match i with
  | 0 =>
    change x.rank.toZFSet = y ↔ (π x).rank.toZFSet = π y
    rw [← eq]
    exact ⟨congrArg _, c.inj (c.belongs (m.rankOrdinal hx)) (c.belongs hy)⟩
  | 1 =>
    have h := c.mem_iff (c.height c.limit.pos _ hx) (c.belongs hy)
    rw [up,eq,Ordinal.rank_toZFSet] at h
    exact h
  | _+2 => rfl

theorem shape (i : ℕ) {z : Z} (hz : z ∈ D 0) :
    (∃ x ∈ D 0, ∃ y ∈ D 0, z = pair (natZ i) (pair x y)) ↔
      ∃ x ∈ E 0, ∃ y ∈ E 0, π z = pair (natZ i) (pair x y) := by
  have p : Expressible (fun W (v : Fin 2 → Z) =>
      ∃ x ∈ W, ∃ y ∈ W, ∃ u ∈ W, u = pair x y ∧ v 0 = pair (v 1) u) := by firstOrder
  let v := ![z,natZ i]
  have m := c.zf c.limit.pos
  have n := c.tower.zf c.tower.lim.pos
  have hv : InModel (D 0) v := by
    intro k
    fin_cases k
    · exact hz
    · exact m.trans _ m.omega_mem (natZ_in_omega i)
  have h := p.transfer c.ground m.trans n.trans v hv
  change (∃ x ∈ D 0, ∃ y ∈ D 0, ∃ u ∈ D 0, u = pair x y ∧ z = pair (natZ i) u) ↔
    (∃ x ∈ E 0, ∃ y ∈ E 0, ∃ u ∈ E 0, u = pair x y ∧ π z = pair (π (natZ i)) u) at h
  rw [c.nat] at h
  constructor
  · rintro ⟨x,hx,y,hy,eq⟩
    obtain ⟨a,ha,b,hb,_,_,rfl,e⟩ := h.mp ⟨x,hx,y,hy,_,m.ordered hx hy,rfl,eq⟩
    exact ⟨a,ha,b,hb,e⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    obtain ⟨a,ha,b,hb,_,_,rfl,e⟩ := h.mpr ⟨x,hx,y,hy,_,n.ordered hx hy,rfl,eq⟩
    exact ⟨a,ha,b,hb,e⟩

theorem tag (P : Z → Prop) {z : Z} (hz : z ∈ D 0) :
    tagSet D (P ∘ π) z ↔ tagSet E P (π z) := by
  have m := c.zf c.limit.pos
  have n := c.tower.zf c.tower.lim.pos
  have ord (i : ℕ) {x y : Z} (hx : x ∈ D 0) (hy : y ∈ D 0) :
      π (pair (natZ i) (pair x y)) = pair (natZ i) (pair (π x) (π y)) := by
    have hi := m.trans _ m.omega_mem (natZ_in_omega i)
    rw [c.ground.ordered m.trans n.trans hi (m.ordered hx hy) (m.ordered hi (m.ordered hx hy)),
      c.nat,c.ground.ordered m.trans n.trans hx hy (m.ordered hx hy)]
  constructor
  · rintro ⟨i,x,y,rfl,h⟩
    have hs := snd_in m.trans hz
    have hx := fst_in m.trans hs
    have hy := snd_in m.trans hs
    exact ⟨i,_,_,ord i hx hy,(c.data P i hx hy).mp h⟩
  · rintro ⟨i,x,y,eq,h⟩
    have hs := snd_in n.trans (eq ▸ c.ground.maps hz)
    obtain ⟨u,hu,v,hv,rfl⟩ := (c.shape i hz).mpr ⟨x,fst_in n.trans hs,y,snd_in n.trans hs,eq⟩
    rw [ord i hu hv] at eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (pair_inj.mp eq).2
    exact ⟨i,u,v,rfl,(c.data P i hu hv).mpr h⟩

end Collapse
end
end UniversalDet.Limit
