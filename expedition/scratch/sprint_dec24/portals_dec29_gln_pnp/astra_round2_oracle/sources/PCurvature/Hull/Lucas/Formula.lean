import GaussianModel.Arakelov.Places.DiagonalTransport

namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations Lin.Sub GaussianVarieties.Pascal Function Arakelov.Places

variable {L : Lin} {μ ι κ ι' κ' α : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']

inductive Formula : ∀ {ι : Type} [Finite ι], ((μ → L.Sub Unit) → L.Sub ι) → Prop
  | var (a) : Formula fun P => P a
  | top {ι : Type} [Finite ι] : Formula fun _ => (⊤ : L.Sub ι)
  | inf {ι : Type} [Finite ι] {Φ Ψ : _ → L.Sub ι} : Formula Φ → Formula Ψ → Formula fun P => Φ P ⊓ Ψ P
  | map {ι κ : Type} [Finite ι] [Finite κ] {Φ} (f : Mat ι κ) : Formula Φ → Formula fun P => (Φ P).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] {Φ} (f : Mat ι κ) : Formula Φ → Formula fun P => (Φ P).comap f

namespace Formula
variable {Φ Ψ : (μ → L.Sub Unit) → L.Sub ι} {Θ : α → (μ → L.Sub Unit) → L.Sub ι} {R : (μ → L.Sub Unit) → L.Sub (ι ⊕ κ)}

theorem sup (h : Formula Φ) (k : Formula Ψ) : Formula fun P => Φ P ⊔ Ψ P := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

theorem finsetSup (s : Finset α) (h : ∀ a, Formula (Θ a)) : Formula fun P => s.sup (Θ · P) :=
  s.cons_induction (by convert (top (L := L) (μ := μ)).map (0 : Mat ι ι) using 2; ext; simp [eq_comm]) fun a _ _ k => by simpa using (h a).sup k

theorem finsetInf (s : Finset α) (h : ∀ a, Formula (Θ a)) : Formula fun P => s.inf (Θ · P) :=
  s.cons_induction top fun a _ _ k => by simpa using (h a).inf k

theorem pow {Q : (μ → L.Sub Unit) → L.Sub Unit} (h : Formula Q) : Formula fun P => (Q P).pow ι := finsetInf _ fun _ => h.comap _

theorem relComp {S : _ → L.Sub (κ ⊕ κ')} (s : Formula S) (r : Formula R) : Formula fun P => (S P).relComp (R P) :=
  ((r.comap _).inf ((s.comap _).comap _)).map _

theorem mem (h : Formula Φ) {C : Class L} {P} (m : ∀ a, C (P a)) : C (Φ P) := by
  induction h with
  | var a => exact m a
  | top => exact C.top
  | inf _ _ a b => exact C.inf a b
  | map _ _ a => exact C.map a
  | comap _ _ a => exact C.comap a

theorem rename (h : Formula Φ) (f : μ → α) : Formula fun P => Φ (P <| f ·) := by
  induction h with
  | var a => exact var _
  | top => exact top
  | inf _ _ a b => exact a.inf b
  | map _ _ a => exact a.map _
  | comap _ _ a => exact a.comap _

theorem exists_expr (h : Formula Φ) {C : Class L} (v : PHom C L → (α → L.Sub Unit) → μ → L.Sub Unit)
    (k : ∀ a, ∃ e : Expr C (fun _ : α => Unit) Unit, ∀ φ A, e.eval φ A = v φ A a) : ∃ e : Expr C (fun _ : α => Unit) ι, ∀ φ A, e.eval φ A = Φ (v φ A) := by
  induction h with
  | var a => exact k a
  | top => exact (Expr.exists_const _ C.top).imp fun _ h _ _ => by simp [h]
  | inf _ _ a b => obtain ⟨e, a⟩ := a; obtain ⟨e', b⟩ := b; exact (e.exists_inf e').imp fun _ h _ _ => by rw [h, a, b]
  | map f _ a => obtain ⟨e, a⟩ := a; exact (e.exists_map f).imp fun _ h _ _ => by rw [h, a]
  | comap f _ a => obtain ⟨e, a⟩ := a; exact (e.exists_comap f).imp fun _ h _ _ => by rw [h, a]

theorem exists_list [World L] (h : Formula Φ) : ∃ l : List μ, ∀ {u : L.Map Unit Unit} {P P' δ}, Bijective u →
    (∀ a ∈ l, dist (u.image (P a)) (P' a) ≤ δ) → dist ((diag fun _ => u).image (Φ P)) (Φ P') ≤ l.length * δ := by
  have comm {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (u : L.Map Unit Unit) x : f.app (diag (fun _ => u) x) = diag (fun _ => u) (f.app x) :=
    funext (f.app_natural (.mk' (fun x => u (fun _ => x) ()) fun _ _ => congrFun (map_add u ..) _) x)
  have bijective_diag {ι : Type} [Finite ι] {u : L.Map Unit Unit} (i : Bijective u) : Bijective (diag fun _ : ι => u) := let := Fintype.ofFinite ι; bijective_diag i
  induction h with
  | var a => exact ⟨[a], fun {u _ _ _} _ h => by simpa [show (diag fun _ : Unit => u) = u from DFunLike.ext _ _ fun _ => rfl] using h⟩
  | @top ι _ => exact ⟨[], fun i _ => by simpa using (Lin.Map.surjective_iff _).1 (bijective_diag (ι := ι) i).2⟩
  | @inf ι _ _ _ _ _ a b =>
    obtain ⟨l, a⟩ := a; obtain ⟨l', b⟩ := b
    refine ⟨l ++ l', fun i h => ?_⟩
    grw [image_inf (bijective_diag i).1, dist_inf_inf, a i fun _ m => h _ (by simp [m]), b i fun _ m => h _ (by simp [m])]; simp [add_mul]
  | map f _ a =>
    refine a.imp fun l a u P P' δ i h => ((dist_map_le f ..).trans (a i h)).trans_eq' (congrArg (dist · _) ?_)
    ext; simp [comm]
  | comap f _ a =>
    refine a.imp fun l a u P P' δ i h => ((dist_comap_le f ..).trans (a i h)).trans_eq' (congrArg (dist · _) ?_)
    exact Lin.Sub.ext ((bijective_diag i).2.forall.2 fun _ => by simp [comm, (bijective_diag i).1.eq_iff])

end PCurvatureTheory.Hull.Lucas.Formula
