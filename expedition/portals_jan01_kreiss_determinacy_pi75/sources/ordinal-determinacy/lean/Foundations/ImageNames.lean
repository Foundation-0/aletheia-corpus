import Foundations.RecoverGraph

/-! Uniform definitions of tower images in comparison collapse
extensions. Parameters come from the ground and are independent
of the tower index. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}

def Compares (s : OrdinaryTower V κ) (H : s.Index → Z) :=
  ∀ k, FullCollapse V κ (H k) ∧ N (s.images k).target = N (H k)

def ask (p : Form (Option α)) (W : Z) (g : α → Z) (x : Z) :=
  Holds W p (bindVar x g)

theorem ask_code (p : Form (Option α)) (g : α → β) (x : β) :
    Expressible (fun W v => ask p W (v ∘ g) (v x)) := by
  refine Block.change (Forcing.pure_expr p (fun j => Option.elim j x g)) ?_
  intro W v
  unfold ask
  rw [show v ∘ (fun j => Option.elim j x g) = bindVar (v x) (v ∘ g) from
    funext (by rintro (_|a) <;> rfl)]

def Named (s : OrdinaryTower V κ) (H : s.Index → Z) (A : Z) :=
  ∃ α : Type, ∃ _ : Fintype α, ∃ p : Form (Option α), ∃ g : α → Z, InModel V g ∧
    ∀ k, (s.images k).map A ∈ H k ∧ ∀ x ∈ H k,
      ask p (H k) g x ↔ x = (s.images k).map A

theorem names_inner (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (unb : UnboundedSupercompacts V) (supply : Cross.Supply V)
    (sc : SupercompactIn V κ) (r : RepresentsAll s)
    (ord : ∀ a ∈ V, a.IsOrdinal → Fixed s a) (h : Compares s H)
    (ha : A ∈ (N V).carrier) : Named s H A := by
  obtain ⟨S,hs,fix,d⟩ := parameter_at v cnt unb supply sc s r ord ha
  obtain ⟨T,t,w⟩ := s.common_old cnt (Berkeley.sub V hs.1) hs.2 fix
  have code : Expressible (fun W (b : Option Unit → Z) =>
      ∀ z ∈ W, z ∈ b none ↔ Holds W (language.formula formula) (twoVars z (b (some ())))) := by
    apply Expressible.univ
    apply Expressible.iff
    · exact Expressible.member _ _
    refine Block.change (Forcing.pure_expr (language.formula formula)
      (![none,some (some ())] : Fin 2 → Option (Option Unit))) ?_
    intro W b
    rw [show b ∘ ![none,some (some ())] = twoVars (b none) (b (some (some ()))) from
      funext (by intro j; fin_cases j <;> rfl)]
    exact Iff.rfl
  obtain ⟨p,hp⟩ := code
  refine ⟨Unit,inferInstance,p,fun _ => T,fun _ => t,?_⟩
  intro k
  have m := full_collapse_zf v.1 sc.2.1.1 (h k).1
  have j := (target_model v (s.images k)).1
  have a := d.move (expanded_map (i := s.images k) (describes v.1) (describes j))
  rw [w k,(h k).2] at a
  have z := Berkeley.sub (H k) a.1
  refine ⟨z,?_⟩
  intro x hx
  have ht := (h k).1.1 t
  have u : InModel (H k) (fun _ : Unit => T) := fun _ => ht
  refine (hp _ m.trans (fun _ => False) _ (u.cons hx)).trans ?_
  have b (y : Z) (hy : y ∈ H k) : Holds (H k) (language.formula formula) (twoVars y T) ↔
      y ∈ (s.images k).map A :=
    (Language.test_iff (describes m) _ hy ht).trans (a.test (transitive m) y)
  constructor
  · intro r'
    ext y
    exact ⟨fun l => (b y (m.trans _ hx l)).mp ((r' y (m.trans _ hx l)).mp l),
      fun l => (r' y (m.trans _ z l)).mpr ((b y (m.trans _ z l)).mpr l)⟩
  · rintro rfl y hy
    exact (b y hy).symm

end
end UniversalDet.Foundations.Extender
