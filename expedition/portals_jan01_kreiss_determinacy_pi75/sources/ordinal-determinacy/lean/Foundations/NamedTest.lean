import Foundations.ImageNames

/-! Homogeneity for three objects defined from fixed ground parameters
in the comparison collapses. The ordinal tested is also a ground parameter. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
open Search.Code.Collapse

theorem top_test [Fintype α] (v : ModelsZF V) (hk : κ.toZFSet ∈ V)
    (c : FullCollapse V κ D) (p : Form α) (g : α → Z) (hg : InModel V g) :
    Forcing.top V (levy κ) (reverse (levy κ)) ∅ p g ↔ Holds D p g := by
  obtain ⟨_,w,wg,_,e⟩ := c
  have gen := reverse_generic (P := levy κ) (fun _ => levy_mem) wg
  exact Forcing.top_iff (levy_order v hk) (Collapse.top _) (homogeneous v hk) gen
    (Iteration.raw_valuation e v.trans).universe_eq p g hg

theorem same_test [Fintype α] (v : ModelsZF V) (hk : κ.toZFSet ∈ V)
    (h : Compares s H) {Q : Z → (α → Z) → Prop} (code : Expressible Q)
    (g : α → Z) (hg : InModel V g) (j k : s.Index) : Q (H j) g ↔ Q (H k) g := by
  obtain ⟨p,hp⟩ := code
  have a (i : s.Index) : Forcing.top V (levy κ) (reverse (levy κ)) ∅ p g ↔ Q (H i) g :=
    (top_test v hk (h i).1 p g hg).trans
      (hp _ (full_collapse_zf v hk (h i).1).trans (fun _ => False) g (fun _ => (h i).1.1 (hg _)))
  exact (a j).symm.trans (a k)

def question {γ : Type} (p : Form (Option α)) (q : Form (Option β)) (r : Form (Option γ))
    (W : Z) (g : Option (α ⊕ β ⊕ γ) → Z) :=
  ∃ l ∈ W, ask p W (fun a => g (some (Sum.inl a))) l ∧
  ∃ c ∈ W, ask q W (fun b => g (some (Sum.inr (Sum.inl b)))) c ∧
  ∃ y ∈ W, ask r W (fun t => g (some (Sum.inr (Sum.inr t)))) y ∧ Reads W l c y (g none)

theorem question_code {γ : Type} (p : Form (Option α)) (q : Form (Option β))
    (r : Form (Option γ)) : Expressible (question p q r) := by
  unfold question
  apply Expressible.bound
  apply Expressible.conj
  · exact ask_code p (fun a => some (some (Sum.inl a))) none
  apply Expressible.bound
  apply Expressible.conj
  · exact ask_code q (fun b => some (some (some (Sum.inr (Sum.inl b))))) none
  apply Expressible.bound
  apply Expressible.conj
  · exact ask_code r (fun t => some (some (some (some (Sum.inr (Sum.inr t)))))) none
  exact reads_code (some (some none)) (some none) none (some (some (some none)))

theorem same_read (v : ModelsZF V) (hk : κ.toZFSet ∈ V) (h : Compares s H)
    (l : Named s H L) (c : Named s H C) (g : Named s H G) {a : Z} (ha : a ∈ V)
    (j k : s.Index) :
    Reads (H j) ((s.images j).map L) ((s.images j).map C) ((s.images j).map G) a ↔
    Reads (H k) ((s.images k).map L) ((s.images k).map C) ((s.images k).map G) a := by
  obtain ⟨α,ia,p,u,hu,pu⟩ := l
  obtain ⟨β,ib,q,w,hw,qw⟩ := c
  obtain ⟨γ,ic,r,z,hz,rz⟩ := g
  let t := bindVar a (Sum.elim u (Sum.elim w z))
  have ht : InModel V t := by
    rintro (_|x|y|b)
    · exact ha
    · exact hu x
    · exact hw y
    · exact hz b
  have e (i : s.Index) : question p q r (H i) t ↔
      Reads (H i) ((s.images i).map L) ((s.images i).map C) ((s.images i).map G) a := by
    constructor
    · rintro ⟨x,hx,ex,y,hy,ey,b,hb,eb,t'⟩
      obtain rfl := ((pu i).2 x hx).mp ex
      obtain rfl := ((qw i).2 y hy).mp ey
      obtain rfl := ((rz i).2 b hb).mp eb
      exact t'
    · exact fun d => ⟨_,(pu i).1,((pu i).2 _ (pu i).1).mpr rfl,
        _,(qw i).1,((qw i).2 _ (qw i).1).mpr rfl,
        _,(rz i).1,((rz i).2 _ (rz i).1).mpr rfl,d⟩
  exact (e j).symm.trans ((same_test v hk h (question_code p q r) t ht j k).trans (e k))

end
end UniversalDet.Foundations.Extender
