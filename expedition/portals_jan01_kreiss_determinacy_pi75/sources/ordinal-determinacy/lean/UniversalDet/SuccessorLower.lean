import UniversalDet.SuccessorPaste

/-!
# Closing the tail with a strengthened prefix

The descending sequence and the strengthened prefix are in the ZFC
model before the prefix forcing. Choose a sequence of meets there.
Any lower bound in the full order of these meets works.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {P R A S M q : Z}
local notation "P₂" => ZFSet.pair

theorem serial_map (m : ModelsZFC M) (hp : P ∈ M) (hr : R ∈ M)
    (tot : ∀ x ∈ P, ∃ y ∈ P, P₂ x y ∈ R) :
    ∃ f : Letter P → Letter P, letterZ f ∈ M ∧ ∀ x, P₂ x.val (f x).val ∈ R := by
  obtain ⟨s⟩ := selection_exists m.1 m.2 hp
  choose f h e using Foundation.pick m.1 hp hr tot s
  have eq : letterZ f = (prod P P).sep (fun z => ∃ x ∈ P, ∃ y ∈ P, z = P₂ x y ∧
      Foundation.Chooses M P R s.graph x y) := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨x,rfl⟩ := mem_range.mp k
      exact ⟨pair_mem_prod.mpr ⟨x.property,(f x).property⟩,_,x.property,_,(f x).property,
        rfl,(e x _).mpr rfl⟩
    rintro ⟨_,x,hx,y,_,rfl,k⟩
    exact mem_range.mpr ⟨⟨x,hx⟩,congrArg (P₂ x) ((e ⟨x,hx⟩ y).mp k)⟩
  refine ⟨f,?_,h⟩
  rw [eq]
  have code : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 0), v none = P₂ x y ∧
        Foundation.Chooses W (v (some 0)) (v (some 1)) (v (some 2)) x y) := by
    unfold Foundation.Chooses
    firstOrder
  exact code.sep m.1 (m.1.product hp hp) ![P,R,s.graph]
    (by intro i; fin_cases i; exact hp; exact hr; exact s.member)

theorem joint_lower (m : ModelsZFC M) (b : Base M P R) (closed : LiteralClosed M P R)
    (a : Base M A S) (h : Paste P R A S) (hq : q ∈ A)
    (f : Play (Letter P)) (hf : playZ f ∈ M)
    (dec : ∀ i, relates R (f (i+1)).val (f i).val)
    (fit : ∀ i, Admits A R S (f i).val q) :
    ∃ p ∈ P, relates R p q ∧ ∀ i, relates R p (f i).val := by
  let Y := (prod P P).sep (fun z => ∃ x ∈ P, ∃ y ∈ P, z = P₂ x y ∧
    (Admits A R S x q → Greatest P R x q y))
  have hy : Y ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 5) → Z) =>
        ∃ x ∈ v (some 0), ∃ y ∈ v (some 0), v none = P₂ x y ∧
        (Admits (v (some 2)) (v (some 1)) (v (some 3)) x (v (some 4)) →
        Greatest (v (some 0)) (v (some 1)) x (v (some 4)) y)) := by
      unfold Admits Greatest relates
      firstOrder
    exact code.sep m.1 (m.1.product b.order.conditions b.order.conditions) ![P,R,A,S,q]
      (by intro i; fin_cases i
          · exact b.order.conditions
          · exact b.order.order
          · exact a.order.conditions
          · exact a.order.order
          · exact a.point hq)
  have total (x : Z) (hx : x ∈ P) : ∃ y ∈ P, P₂ x y ∈ Y := by
    by_cases ok : Admits A R S x q
    · obtain ⟨y,k,g⟩ := h x hx q hq ok
      exact ⟨y,k,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,k⟩,x,hx,y,k,rfl,fun _ => g⟩⟩
    exact ⟨x,hx,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hx⟩,x,hx,x,hx,rfl,
      fun k => (ok k).elim⟩⟩
  obtain ⟨g,hg,r⟩ := serial_map m b.order.conditions hy total
  have eq (i : ℕ) : Greatest P R (f i).val q (g (f i)).val := by
    obtain ⟨x,_,y,_,e,h⟩ := (mem_sep.mp (r (f i))).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h (fit i)
  have desc (i : ℕ) : relates R (g (f (i+1))).val (g (f i)).val :=
    (eq i).2.2 _ (g (f (i+1))).property (b.chain (eq (i+1)).1 (dec i)) (eq (i+1)).2.1
  have mem := compose_play m.1 m.1.omega_mem b.order.conditions b.order.conditions g hg f hf
  obtain ⟨p,hp,le⟩ := closed (g ∘ f) mem desc
  exact ⟨p,hp,b.chain (le 0) (eq 0).2.1,fun i => b.chain (le i) (eq i).1⟩

end
end UniversalDet.Successor
