import UniversalDet.RowValid

/-! A condition deciding validity may use its own check names.
In particular no canonical top has to be chosen for this operation. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P R U L N p x y g : Z} {α : Type} {γ δ : Ord}

def Hit (M P R N p x y : Z) :=
  ∃ a ∈ M, Trace Collects M p x a ∧ forces M P R p (.link 0 1 2) ![a,y,N]

def Selected (M P R K D L p x y : Z) :=
  ∃ N ∈ M, Depicts M L N ∧ Authorizes M P R K D N p ∧ Hit M P R N p x y

theorem hit_code (p r n a x y : α) :
    Expressible (fun W v => Hit W (v p) (v r) (v n) (v a) (v x) (v y)) := by
  unfold Hit
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  have h := forces_code (.link 0 1 2) (some p) (some r) (some a) ![none,some y,some n]
  have e (v : Option α → Z) :
      v ∘ ![none,some y,some n] = ![v none,v (some y),v (some n)] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at h
  exact h

theorem selected_code (p r k d l a x y : α) :
    Expressible (fun W v => Selected W (v p) (v r) (v k) (v d) (v l) (v a) (v x) (v y)) := by
  unfold Selected
  apply Expressible.bound
  apply Expressible.conj
  · apply depicts_code
  apply Expressible.conj
  · apply authorizes_code
  · apply hit_code

variable (c : Context M P R γ δ) (hl : L ∈ M) (d : Typed P (slot γ δ) U L)
include c hl d

theorem decide (gen : Generic M P R g) (ok : Valid M γ δ L g) :
    ∃ p ∈ g, ∀ w, Generic M P R w → p ∈ w → Valid M γ δ L w := by
  have b := c.base
  obtain ⟨N,hn,s⟩ := d.name b.model hl
  obtain ⟨a,ha⟩ := gen.nonempty
  have k := b.point (gen.cond _ ha)
  let v := ![check a γ.toZFSet,check a δ.toZFSet,N]
  have hv : InModel M v := by
    intro i; fin_cases i; exact check_mem b.model k c.row; exact check_mem b.model k c.high; exact hn
  obtain ⟨q,hq,f⟩ := (b.truth gen legal v hv).mp ((reads c hl hn s d gen ha).mpr ok)
  obtain ⟨p,hp,r,l⟩ := gen.directed _ ha _ hq
  refine ⟨p,hp,fun w h u => ?_⟩
  have hw := h.upward _ u _ (gen.cond _ ha) r
  exact (reads c hl hn s d h hw).mp (b.sound h (h.upward _ u _ (gen.cond _ hq) l) legal v hv f)

theorem hit_iff (hn : N ∈ M) (s : Depicts M L N)
    (hp : p ∈ P) (hx : x ∈ M) (hy : y ∈ M) :
    Hit M P R N p x y ↔
      ∀ g, Generic M P R g → p ∈ g → Active L g x (val g y) := by
  have b := c.base
  have a := b.point hp
  have k := check_mem b.model a hx
  let v := ![check p x,y,N]
  have hv : InModel M v := by intro i; fin_cases i; exact k; exact hy; exact hn
  have e := b.semantics c.count hp (.link 0 1 2) v hv
  have h (g : Z) (hg : p ∈ g) :
      Holds (extension M g) (.link 0 1 2) (val g ∘ v) ↔ Active L g x (val g y) := by
    have eq : val g ∘ v = ![x,val g y,val g N] := by
      funext i; fin_cases i; exact val_check hg _; rfl; rfl
    rw [eq,← s.link b.model hl hn d]
    exact Form.sat_link (b.transitive g) _ _ 0 1 2 ((eval_extension M g _).mpr ⟨N,hn,rfl⟩)
  constructor
  · rintro ⟨u,hu,t,f⟩ g w hg
    rw [(check_iff b.model a hx hu).mp t] at f
    exact (h g hg).mp (e.mp f g w hg)
  · intro f
    exact ⟨_,k,(check_iff b.model a hx k).mpr rfl,
      e.mpr (fun g w hg => (h g hg).mpr (f g w hg))⟩

theorem selected_iff (hp : p ∈ P) (hx : x ∈ M) (hy : y ∈ M) :
    Selected M P R γ.toZFSet δ.toZFSet L p x y ↔
      ∀ g, Generic M P R g → p ∈ g → Valid M γ δ L g ∧ Active L g x (val g y) := by
  constructor
  · rintro ⟨_,hn,s,f,k⟩ g w h
    exact ⟨(authorizes_iff c hl hn s d hp).mp f _ w h,
      (hit_iff c hl d hn s hp hx hy).mp k _ w h⟩
  · intro h
    obtain ⟨N,hn,s⟩ := d.name c.base.model hl
    exact ⟨N,hn,s,(authorizes_iff c hl hn s d hp).mpr (fun _ w k => (h _ w k).1),
      (hit_iff c hl d hn s hp hx hy).mpr (fun _ w k => (h _ w k).2)⟩

end
end UniversalDet.Row
