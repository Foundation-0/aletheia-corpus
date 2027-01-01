import Foundations.CollapseTable

/-! A ground restriction of the embedding on the space of tables
suffices to compute every linked value in the collapse. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a b : Z}
variable {x y W : Z}

def tables (D K X : Z) := (prod K X).powerset ∩ D

def Rule (W K X Y F x y : Z) :=
  ∃ T ∈ W, ∃ U ∈ W, pair T U ∈ F ∧ ∃ g ∈ W, Uses K X T g x ∧ Uses K Y U g y

theorem rule_code {ι : Type} (k x y f a b : ι) :
    Expressible (fun W w => Rule W (w k) (w x) (w y) (w f) (w a) (w b)) := by
  unfold Rule
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply uses_code
  · apply uses_code

theorem Rule.linked (r : Rule W K X (i X) (graphOn (tables D K X) i) x y) :
    Linked D K X i x y := by
  obtain ⟨T,_,U,_,q,g,_,h,t⟩ := r
  obtain ⟨w,rfl⟩ := pair_graphOn.mp q
  exact ⟨_,(mem_inter.mp w).2,(· ∈ g),h,t⟩

theorem rule_exists (v : ModelsZF V) (sc : SupercompactIn V κ) (c : FullCollapse V κ W)
    (sub : D ⊆ V) (closed : Agreement.ClosedUnderSubsets D V)
    (d : ModelsZF D) (e : Elementary (fun _ => False) D V i)
    (hk : rankIn V κ ∈ D) (hx : X ∈ D) (a : x ∈ W) (b : x ⊆ X) :
    ∃ y ∈ W, Rule W (rankIn V κ) X (i X) (graphOn (tables D (rankIn V κ) X) i) x y := by
  obtain ⟨T,ht,k,g,hg,u⟩ := collapse_table v sc c (sub hx) a b
  have r := closed _ (d.product hk hx) _ ht k
  have w := full_collapse_zf v sc.2.1.1 c
  have l := c.1 (e.maps r)
  obtain ⟨y,hy,t⟩ := uses_in w (c.1 (sub hk)) (c.1 (e.maps hx)) l hg
  exact ⟨_,hy,_,c.1 ht,_,l,pair_graphOn.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr k,r⟩,rfl⟩,_,hg,u,t⟩

def Draw (W K X Y F C a : Z) :=
  ∃ x ∈ C, ∃ y ∈ W, a = pair x y ∧ Rule W K X Y F x y

theorem draw_code {ι : Type} (k x y f c a : ι) :
    Expressible (fun W w => Draw W (w k) (w x) (w y) (w f) (w c) (w a)) := by
  unfold Draw
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply rule_code

def Acts (D K X : Z) (i : Z → Z) (C G : Z) :=
  (∀ a ∈ G, ∃ x ∈ C, ∃ y, a = pair x y ∧ Linked D K X i x y) ∧
  ∀ x ∈ C, ∃ y, pair x y ∈ G

theorem draws (v : ModelsZF V) (sc : SupercompactIn V κ) (c : FullCollapse V κ W)
    (sub : D ⊆ V) (closed : Agreement.ClosedUnderSubsets D V)
    (d : ModelsZF D) (e : Elementary (fun _ => False) D V i)
    (hk : rankIn V κ ∈ D) (small : SmallColumns D V (rankIn V κ) i) (hx : X ∈ D)
    (hc : C ∈ W) (act : Acts D (rankIn V κ) X i C G) (a : Z) :
    a ∈ G ↔ Draw W (rankIn V κ) X (i X) (graphOn (tables D (rankIn V κ) X) i) C a := by
  have w := full_collapse_zf v sc.2.1.1 c
  constructor
  · intro l
    obtain ⟨x,t,y,rfl,r⟩ := act.1 _ l
    obtain ⟨_,k,rule⟩ := rule_exists v sc c sub closed d e hk hx (w.trans _ hc t)
      (by obtain ⟨_,_,_,j,_⟩ := r; exact j.1)
    obtain rfl := unique d v e (sub hk) small hx r rule.linked
    exact ⟨_,t,_,k,rfl,rule⟩
  · rintro ⟨x,t,y,_,rfl,r⟩
    obtain ⟨z,hz⟩ := act.2 x t
    obtain ⟨_,_,_,u,f⟩ := act.1 _ hz
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    rwa [unique d v e (sub hk) small hx r.linked f]

end
end UniversalDet.Foundations.Extender
