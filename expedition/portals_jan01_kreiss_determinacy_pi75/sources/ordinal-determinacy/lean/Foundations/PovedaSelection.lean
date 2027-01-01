import Foundations.PovedaDense

/-! Given a representative of a dense set in the ultrapower, the
samples selecting themselves via that representative form a positive
family even after imposing any trace from the tower generic. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
variable (w : Founded M κ g)

def Selects (W X F a : Z) := X ∈ a ∧
  ∃ b ∈ W, Restricts X a b ∧ ∃ D ∈ W, pair b D ∈ F ∧ a ∈ D

def selection (M P X F : Z) := P.sep (Selects M X F)

theorem selects_code (x f a : ι) :
    Expressible (fun W v => Selects W (v x) (v f) (v a)) := by
  unfold Selects Restricts
  firstOrder

theorem selection_mem (m : ModelsZF M) (hp : P ∈ M) (hx : X ∈ M) (hf : F ∈ M) :
    selection M P X F ∈ M :=
  (selects_code (ι := Option (Fin 2)) (some 0) (some 1) none).sep m hp ![X,F]
    (by intro i; fin_cases i; exact hx; exact hf)

theorem selection_image (hp : P ∈ M) (hx : X ∈ M) (hf : F ∈ M) (ha : a ∈ w.map P) :
    a ∈ w.map (selection M P X F) ↔ Selects w.target (w.map X) (w.map F) a := by
  have m := w.model.1
  have c : Expressible (fun W (v : Fin 4 → Z) =>
      ∀ a ∈ v 0, a ∈ v 3 ↔ Selects W (v 1) (v 2) a) := by
    apply Expressible.boundedAll
    apply Expressible.iff (by firstOrder)
    exact selects_code _ _ _
  exact (c.transfer w.elem m.trans w.trans ![P,X,F,selection M P X F] (by
    intro i; fin_cases i; exact hp; exact hx; exact hf; exact selection_mem m hp hx hf)).mp
      (fun _ h => mem_sep.trans (and_iff_right h)) _ ha

theorem Site.positive (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (f : Rep M κ) (d : ∀ p ∈ w.map P, ∃ q ∈ w.value f, relates (relation w P) q p)
    (k : pair Y B ∈ g) :
    ∃ C, Positive M U C ∧ C ⊆ selection M P f.X f.F ∧ ∀ a ∈ C, a ∩ Y ∈ B := by
  have m := w.model.1
  obtain ⟨hy,t⟩ := w.toRun.parts k
  let A := selection M P f.X f.F
  let V := Projection.pull A Y B
  have ha := selection_mem m s.club.member (low f.small) f.member
  have hv : V ∈ M := Projection.pull_mem m ha (low hy) t.member
  have sub : V ⊆ A := by unfold V Projection.pull; exact sep_subset
  have b : A ⊆ P := sep_subset
  refine ⟨V,⟨hv,fun _ h => s.club.domain (b (sub h)),?_⟩,sub,
    fun _ r => (pull_iff (sub r)).mp r⟩
  intro C c
  obtain ⟨a,p,r,h,x,tx,ty⟩ := s.dense w unb c f.small hy d
  have z : a ∈ w.map A :=
    (selection_image w s.club.member (low f.small) f.member p).mpr
      ⟨x,_,w.seed_mem f.small,tx,_,w.target_iff.mpr ⟨_,rfl⟩,w.evaluate f,r⟩
  have e : Expressible (fun _ (u : Fin 4 → Z) =>
      ∀ a ∈ u 0, (∃ b ∈ u 1, Restricts (u 2) a b) → a ∈ u 3) := by
    unfold Restricts
    firstOrder
  have j : a ∈ w.map V :=
    (e.transfer w.elem m.trans w.trans ![A,B,Y,V] (by
      intro i; fin_cases i; exact ha; exact t.member; exact low hy; exact hv)).mp
        (fun x i q => (show x ∈ Projection.pull A Y B from mem_sep.mpr ⟨i,q⟩)) _ z ⟨_,(w.test hy t.member t.domain).mpr k,ty⟩
  have y : Expressible (fun _ (u : Fin 2 → Z) => ∃ a ∈ u 0, a ∈ u 1) := by firstOrder
  exact (y.transfer w.elem m.trans w.trans ![C,V] (by
    intro i; fin_cases i; exact c.member; exact hv)).mpr ⟨_,h,j⟩

theorem Site.meet (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (hd : D ∈ w.target) (d : ∀ p ∈ w.map P, ∃ q ∈ D, relates (relation w P) q p) :
    ∃ S, Point w U P S ∧ imageSupport w.map S ∈ D := by
  obtain ⟨f,rfl⟩ := w.target_iff.mp hd
  have m := w.model.1
  have a := selection_mem m s.club.member (low f.small) f.member
  obtain ⟨S,p,r⟩ := s.hits w unb a sep_subset (fun _ _ k => s.positive w unb f d k)
  obtain ⟨i,b,_,l,y,_,e,t⟩ :=
    (selection_image w s.club.member (low f.small) f.member p.cond).mp r
  obtain ⟨x,z⟩ := mem_range.mp i
  have j : x.val = f.X := w.image.inj (m.trans _ p.member x.property) (low f.small) z
  have u : f.X ∈ S := j ▸ x.property
  have q : Restricts (w.map f.X) (imageSupport w.map S) (imageSupport w.map f.X) :=
    restrict_seed m w.image (low f.small) p.member (fun _ h => p.segment _ u f.small _ h)
  rw [l.unique q] at e
  exact ⟨_,p,(w.elem.unique m.trans w.trans f.member f.unique e (w.evaluate f)) ▸ t⟩

end
end UniversalDet.Foundations.Poveda
