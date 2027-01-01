import Foundations.TableRule

/-! Uniformly name the image of a graph in comparison collapses
by its linked action on a named domain. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a b : Z}
variable {W : Z}

theorem draw_mem (w : ModelsZF W) (hk : K ∈ W) (hx : X ∈ W) (hy : Y ∈ W)
    (hf : F ∈ W) (hc : C ∈ W) (eq : ∀ a, a ∈ G ↔ Draw W K X Y F C a) : G ∈ W := by
  have h : G = (prod C (Y.powerset ∩ W)).sep (Draw W K X Y F C) := by
    ext a
    rw [eq,mem_sep]
    refine ⟨fun k => ⟨?_,k⟩,And.right⟩
    obtain ⟨x,t,y,r,rfl,_,_,_,_,_,_,_,_,u,_⟩ := k
    exact pair_mem_prod.mpr ⟨t,mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => u _ k),r⟩⟩
  rw [h]
  exact (draw_code (some 0) (some 1) (some 2) (some 3) (some 4) none).sep w
    (w.product hc (w.power _ hy)) ![K,X,Y,F,C]
    (by intro j; fin_cases j; exact hk; exact hx; exact hy; exact hf; exact hc)

def describesGraph (p : Form (Option α)) (W : Z) (t : Option (Fin 4 ⊕ α) → Z) :=
  ∃ c ∈ W, ask p W (fun a => t (some (Sum.inr a))) c ∧
    ∀ z ∈ W, z ∈ t none ↔ Draw W (t (some (.inl 0))) (t (some (.inl 1)))
      (t (some (.inl 2))) (t (some (.inl 3))) c z

theorem graph_code (p : Form (Option α)) : Expressible (describesGraph p) := by
  unfold describesGraph
  apply Expressible.bound
  apply Expressible.conj
  · exact ask_code p (fun a => some (some (Sum.inr a))) none
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply draw_code

theorem draw_named (v : ModelsZF V) (sc : SupercompactIn V κ) (h : Compares s H)
    (hk : K ∈ V) (hx : X ∈ V) (hy : Y ∈ V) (hf : F ∈ V) (c : Named s H C)
    (eq : ∀ j a, a ∈ (s.images j).map G ↔ Draw (H j) K X Y F ((s.images j).map C) a) :
    Named s H G := by
  obtain ⟨α,inst,p,g,hg,r⟩ := c
  obtain ⟨q,hq⟩ := graph_code p
  let u : Fin 4 ⊕ α → Z := Sum.elim ![K,X,Y,F] g
  have hu : InModel V u := by
    rintro (a|b)
    · fin_cases a; exact hk; exact hx; exact hy; exact hf
    exact hg b
  refine ⟨_,inferInstance,q,u,hu,?_⟩
  intro j
  have w := full_collapse_zf v sc.2.1.1 (h j).1
  have sub := (h j).1.1
  have t := draw_mem w (sub hk) (sub hx) (sub hy) (sub hf) (r j).1 (eq j)
  refine ⟨t,?_⟩
  intro x a
  have hh : InModel (H j) u := fun b => sub (hu b)
  refine (hq _ w.trans (fun _ => False) _ (hh.cons a)).trans ?_
  constructor
  · rintro ⟨b,hb,k,m⟩
    obtain rfl := ((r j).2 _ hb).mp k
    ext z
    exact ⟨fun l => (eq j _).mpr ((m z (w.trans _ a l)).mp l),
      fun l => (m z (w.trans _ t l)).mpr ((eq j _).mp l)⟩
  · rintro rfl
    exact ⟨_,(r j).1,((r j).2 _ (r j).1).mpr rfl,fun z _ => eq j z⟩

end
end UniversalDet.Foundations.Extender
