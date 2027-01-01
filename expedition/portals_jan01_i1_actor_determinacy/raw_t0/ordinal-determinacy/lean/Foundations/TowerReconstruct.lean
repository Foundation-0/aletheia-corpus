import Foundations.TowerEnlarge

/-! Compute the graph of the sequence in the target using its own
separation, the image of the ground decision table and one seed. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

def Output (M X P S T i y : Z) := ∃ q ∈ P, Captures M X q ∧
  ∃ x ∈ S, Wide M T q i x ∧ Reads M x X y

def outputs (M X P S T B : Z) := filterPairs (prod omegaZ B) (Output M X P S T)

theorem outputs_mem (m : ModelsZF M) (hx : X ∈ M) (hp : P ∈ M) (hs : S ∈ M)
    (ht : T ∈ M) (hb : B ∈ M) : outputs M X P S T B ∈ M := by
  have v : InModel M ![X,P,S,T] := by intro i; fin_cases i; exact hx; exact hp; exact hs; exact ht
  let j := fun i : Fin 4 => some (some (some i))
  apply table_mem m (m.product m.omega_mem hb) _ v _
    (fun W u => Output W (u (j 0)) (u (j 1)) (u (j 2)) (u (j 3)) (u (some none)) (u none))
  · unfold Output
    apply Expressible.bounded
    apply Expressible.conj
    · unfold Captures Restricts
      firstOrder
    apply Expressible.bounded
    exact (wide_code _ _ _ _).conj (reads_code _ _ _)
  exact fun _ _ _ _ _ _ => Iff.rfl

namespace Founded
variable (w : Founded M κ g)

theorem pull_wide (hn : n ∈ M) (hs : S ∈ M) (ht : T ∈ M)
    (t : Record M κ n S T) (fn : IsFunc omegaZ S (val g n))
    (hq : q ∈ g) (i : ℕ) (hx : x ∈ S) (e : pair (natZ i) x ∈ val g n)
    (r : z ∈ w.map S) (l : Wide w.target (w.map T) (w.map q) (natZ i) z) :
    z = w.map x ∧ Wide M T q (natZ i) x := by
  have m := w.model.1
  have b := w.forcing
  have hi := natZ_in_omega i
  have v : InModel M ![S,T,q,natZ i,x] := by
    intro j; fin_cases j; exact hs; exact ht; exact b.point (w.gen.cond _ hq)
    exact m.trans _ m.omega_mem hi; exact m.trans _ hs hx
  have c : Expressible (fun W (u : Fin 5 → Z) =>
      ∀ y ∈ u 0, Wide W (u 1) (u 2) (u 3) y → y = u 4) := by
    apply Expressible.boundedAll
    apply Expressible.impl (wide_code _ _ _ _)
    firstOrder
  have k : ∀ y ∈ w.map S, Wide w.target (w.map T) (w.map q) (w.map (natZ i)) y → y = w.map x :=
    (c.transfer w.elem m.trans w.trans _ v).mp (fun _ a d =>
      isFunc_unique fn (w.toRun.wide_entry hn hs t hi hq a d) e)
  rw [w.nat] at k
  obtain rfl := k _ r l
  have a := (wide_code (1 : Fin 5) 2 3 4).transfer w.elem m.trans w.trans _ v
  exact ⟨rfl,a.mpr (by
    change Wide _ (w.map T) (w.map q) (w.map (natZ i)) (w.map x)
    rwa [w.nat])⟩

theorem reconstruct (hb : B ∈ M) (hn : n ∈ M) (ht : T ∈ M)
    (t : Record M κ n (roster M κ B) T) (fn : IsFunc omegaZ (roster M κ B) (val g n))
    (hx : X ∈ rankIn M κ) (v : X.IsTransitive)
    (i : ℕ) (f : Rep M κ) (hf : f.Into B) (e : pair (natZ i) f.code ∈ val g n)
    (k : ∃ q ∈ X, q ∈ g ∧ ∃ x ∈ roster M κ B, Wide M T q (natZ i) x) :
    Output w.target (imageSupport w.map X) (w.map (space M κ))
      (w.map (roster M κ B)) (w.map T) (natZ i) y ↔ w.value f = y := by
  have m := w.model.1
  have hs := roster_mem m w.card hb
  have h := hf.mem m w.card
  have b := w.forcing
  constructor
  · rintro ⟨a,ha,c,x,u,l,r⟩
    obtain ⟨⟨q,hq⟩,rfl⟩ := mem_range.mp c.1
    have hp := (w.elem.mem (m.trans _ (low hx) hq) b.order.conditions).mpr ha
    have gq := (w.captured hx v hp hq).mp c
    obtain ⟨rfl,wq⟩ := w.pull_wide hn hs ht t fn gq i h e u l
    exact (w.reading hx f hb hf (wq.sub hq v)).mp r
  intro eq
  obtain ⟨q,hq,gq,x,u,l⟩ := k
  have h' := w.toRun.wide_entry hn hs t (natZ_in_omega i) gq u l
  obtain rfl := isFunc_unique fn h' e
  have hp := w.gen.cond _ gq
  refine ⟨_,(w.elem.mem (b.point hp) b.order.conditions).mp hp,
    (w.captured hx v hp hq).mpr gq,_,(w.elem.mem (f.code_mem m) hs).mp h,?_,
    (w.reading hx f hb hf (l.sub hq v)).mpr eq⟩
  have d : InModel M ![T,q,natZ i,f.code] := by
    intro j; fin_cases j; exact ht; exact b.point hp
    exact m.trans _ m.omega_mem (natZ_in_omega i); exact f.code_mem m
  have a : Wide w.target (w.map T) (w.map q) (w.map (natZ i)) (w.map f.code) :=
    ((wide_code (0 : Fin 4) 1 2 3).transfer w.elem m.trans w.trans _ d).mp l
  rwa [w.nat] at a

end Founded
end
end UniversalDet.Foundations.Tower
