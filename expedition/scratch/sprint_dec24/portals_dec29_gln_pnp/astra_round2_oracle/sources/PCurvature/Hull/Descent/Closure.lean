import PCurvature.Hull.Descent.Defs

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open Function GaussianFoundations.Motives.Local

variable [Ground] {F : Type} [Field F] [Algebra F Qbar] {σ κ κ' μ β : Type} [Fintype σ] [DecidableEq σ] [Finite κ] [Finite κ'] [Finite μ] [Finite β]
  {u : L.Map Unit Unit} {ε : ℝ}

theorem eventually_fine {p : Model F σ → Prop} : (∀ᶠ A in fine F σ, p A) ↔ ∃ s, ∃ δ > 0, ∀ A : Model F σ, s ⊆ A.leaves → A.δ ≤ δ → p A := by
  simp [fine, ((atTop_basis.prod Metric.nhds_basis_closedBall).comap _).eventually_iff, fun A : Model F σ => abs_of_pos A.pos]

theorem eventually_precise (pos : 0 < ε) : ∀ᶠ A in fine F σ, A.δ ≤ ε := eventually_fine.2 ⟨∅, ε, pos, fun _ _ => id⟩

theorem Model.Carries.bijective_each {A : Model F σ} {B g} (c : A.Carries B g u) : Bijective (each κ u) :=
  have := Fintype.ofFinite κ; Arakelov.Places.bijective_diag c.bijective

theorem Descent.exists_hom (b : Bijective u) : ∃ φ : Hom L L, ∀ {κ : Type} [Finite κ] (X : L.Sub κ), (each κ u).image X = φ X := by
  obtain ⟨u, rfl⟩ := Lin.Map.isUnit_iff.2 b
  exact ⟨diagHom u, fun X => by rw [diagHom_eq]; congr 1; exact Lin.Map.ext fun _ => (diagMap_apply ..).symm⟩

namespace Descends
variable {X X' : Board σ → GalQ → L.Sub κ} {Y : Board σ → GalQ → L.Sub κ'} {f f' : Board σ → GalQ → L.Map κ κ'}

theorem congr (h : Descends F X) (e : ∀ B g, X B g = X' B g) : Descends F X' := funext₂ e ▸ h

theorem const {C : L.Sub κ} (n : Neutral C) (o : On ∅ C) : Descends F fun (_ : Board σ) _ => C := fun ε pos =>
  .of_forall fun _ => ⟨C, Arakelov.Places.constants_le_numberField _ n, fun B g u c => by
    have : (each κ u).image C = C := eq_of_le_of_rk_le
      (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (mem_of_rk_tens (GaussianFoundations.rk_tens (On.indep (on_univ _) o (by simp))) m))
      (Lin.Map.rk_image_eq _ _ c.bijective_each.1).ge
    simpa [this, GaussianVarieties.Pascal.translate_neutral _ _ n] using pos.le⟩

theorem top : Descends F fun (_ : Board σ) _ => (⊤ : L.Sub κ) := const (Class.top _) (Class.top _)

theorem bot : Descends F fun (_ : Board σ) _ => (⊥ : L.Sub κ) := const (Class.bot _) (Class.bot _)

theorem ofMat (a : Mat κ κ') : Descends F fun (_ : Board σ) _ => (Lin.Map.ofMat a : L.Map κ κ').graph := const (Class.HasMap.ofMat a) (Class.HasMap.ofMat a)

theorem leaf (l : σ × Option F × ℝ) : Descends F fun B g => B.leaf g l := fun ε pos =>
  eventually_fine.2 ⟨{l}, ε, pos, fun A m le => ⟨_, A.mem l, fun _ _ _ c => (c.near l (m (by simp))).trans le⟩⟩

theorem inf (h : Descends F X) (k : Descends F X') : Descends F fun B g => X B g ⊓ X' B g := fun ε pos =>
  ((h _ (half_pos pos)).and (k _ (half_pos pos))).mono fun _ ⟨⟨Y, y, h⟩, Y', y', k⟩ => ⟨Y ⊓ Y', Class.inf _ y y', fun B g u c => by
    grw [Arakelov.Places.image_inf c.bijective_each.1, PHom.map_inf _ y.1 y'.1, dist_inf_inf, h B g u c, k B g u c, add_halves]⟩

theorem map (h : Descends F X) (a : Mat κ κ') : Descends F fun B g => (X B g).map a := fun ε pos =>
  (h ε pos).mono fun _ ⟨Y, y, h⟩ => ⟨Y.map a, Class.map _ y, fun B g u c => by
    obtain ⟨φ, e⟩ := Descent.exists_hom c.bijective
    grw [e, Hom.map_map, PHom.map_map _ _ y.1, dist_map_le, ← e, h B g u c]⟩

theorem comap (h : Descends F X) (a : Mat κ' κ) : Descends F fun B g => (X B g).comap a := fun ε pos =>
  (h ε pos).mono fun _ ⟨Y, y, h⟩ => ⟨Y.comap a, Class.comap _ y, fun B g u c => by
    obtain ⟨φ, e⟩ := Descent.exists_hom c.bijective
    grw [e, Hom.map_comap, PHom.map_comap _ _ y.1, dist_comap_le, ← e, h B g u c]⟩

theorem limit (h : ∀ ε > 0, ∃ X', Descends F X' ∧ ∀ B g, dist (X B g) (X' B g) ≤ ε) : Descends F X := fun ε pos =>
  have ⟨X', h, k⟩ := h _ (half_pos pos)
  (h _ (half_pos pos)).mono fun _ ⟨Y, y, h⟩ => ⟨Y, y, fun B g u c => by
    grw [dist_triangle _ ((each κ u).image (X' B g)), Lin.Map.dist_image_le, k, h B g u c, add_halves]⟩

theorem prod (h : Descends F X) (k : Descends F Y) : Descends F fun B g => (X B g).prod (Y B g) := (h.comap _).inf (k.comap _)

theorem sup (h : Descends F X) (k : Descends F X') : Descends F fun B g => X B g ⊔ X' B g := ((h.prod k).map _).congr fun _ _ => (Lin.Sub.sup_eq_map ..).symm

theorem inter {X : β → Board σ → GalQ → L.Sub κ} (h : ∀ b, Descends F (X b)) : Descends F fun B g => .inter (X · B g) := by
  unfold Lin.Sub.inter
  induction @Finset.univ β (.ofFinite β) using Finset.cons_induction with
  | empty => exact top
  | cons b _ _ ih => simpa only [Finset.inf_cons] using (h b).inf ih

theorem image (h : Descends F X) (k : Descends F fun B g => (f B g).graph) : Descends F fun B g => (f B g).image (X B g) :=
  ((k.inf (h.comap .fst)).map .snd).congr fun _ _ => by ext; simp [Sum.exists_sum, Lin.Map.mem_graph]; simp only [and_comm]

theorem preimage (h : Descends F Y) (k : Descends F fun B g => (f B g).graph) : Descends F fun B g => (f B g).preimage (Y B g) :=
  ((k.inf (h.comap .snd)).map .fst).congr fun _ _ => by ext; simp [Sum.exists_sum, Lin.Map.mem_graph]

theorem comp {e : Board σ → GalQ → L.Map κ' μ} (h : Descends F fun B g => (e B g).graph) (k : Descends F fun B g => (f B g).graph) :
    Descends F fun B g => ((e B g).comp (f B g)).graph :=
  (((k.comap (.pull (Sum.map id .inl))).inf (h.comap .snd)).map (.pull (Sum.map id .inr))).congr fun _ _ => by
    ext; simp [Sum.exists_sum, Lin.Map.mem_graph, funext_iff (α := κ ⊕ μ), ← funext_iff (α := κ), ← funext_iff (α := μ)]

theorem pair {e : Board σ → GalQ → L.Map κ μ} (h : Descends F fun B g => (e B g).graph) (k : Descends F fun B g => (f B g).graph) :
    Descends F fun B g => ((e B g).pair (f B g)).graph :=
  ((h.comap (.pull (Sum.map id .inl))).inf (k.comap (.pull (Sum.map id .inr)))).congr fun _ _ => by ext; simp [Lin.Map.mem_graph, funext_iff]

theorem tuple {f : β → Board σ → GalQ → L.Map κ κ'} (h : ∀ b, Descends F fun B g => (f b B g).graph) : Descends F fun B g => (Lin.Map.tuple (f · B g)).graph :=
  (inter fun b => (h b).comap _).congr fun _ _ => (Lin.Map.graph_tuple _).symm

theorem blocks {f : κ' → κ → Board σ → GalQ → L.Map Unit Unit} (h : ∀ k' k, Descends F fun B g => (f k' k B g).graph) :
    Descends F fun B g => (ofBlocks (f · · B g)).graph :=
  (ofMat _).comp ((tuple fun k' => (ofMat _).comp (tuple fun k => (h k' k).comp (ofMat _))).comp (ofMat _))

theorem add (h : Descends F fun B g => (f B g).graph) (k : Descends F fun B g => (f' B g).graph) : Descends F fun B g => (f B g + f' B g).graph :=
  ((ofMat (.fst + .snd)).comp (h.pair k)).congr fun _ _ => congrArg _ (by ext; simp)

theorem sub (h : Descends F fun B g => (f B g).graph) (k : Descends F fun B g => (f' B g).graph) : Descends F fun B g => (f B g - f' B g).graph :=
  ((ofMat (.fst - .snd)).comp (h.pair k)).congr fun _ _ => congrArg _ (by ext; simp)

theorem exists_map (h : Descends F fun B g => (f B g).graph) (pos : 0 < ε) : ∀ᶠ A in fine F σ, ∃ y : L.Map κ κ', KF F y.graph ∧
    ∀ B g u, A.Carries B g u → ∃ y' : L.Map κ κ', y'.graph = B.shift g y.graph ∧ rk ((each κ' u).comp (f B g) - y'.comp (each κ u)).range ≤ ε := by
  filter_upwards [h _ (half_pos pos)] with A ⟨Y, m, h⟩
  obtain ⟨y, k, e⟩ := (rich (Arakelov.Places.constants_le_numberField (fixing F))).exists_map_near_rel m
  refine ⟨y, k, fun B g u c => ⟨_, (B.shift g).graph_onMap k.1, ?_⟩⟩
  have b := c.bijective_each (κ := κ)
  obtain ⟨x, eq⟩ : ∃ x : L.Map κ κ', (each κ' u).comp (f B g) = x.comp (each κ u) := ⟨((each κ' u).comp (f B g)).comp (.inv _ b), by ext1; simp⟩
  specialize h B g u c
  rw [show (each _ u).image (f B g).graph = x.graph from eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun v m =>
    Lin.Map.mem_preimage.2 (Lin.Map.mem_graph.2 ((DFunLike.congr_fun eq _).symm.trans (congrArg (each κ' u) (Lin.Map.mem_graph.1 m)))))
    (by simp [Lin.Map.rk_image_eq _ _ c.bijective_each.1])] at h
  have p := (excess_map_le₃ .fst ..).trans ((excess_le_dist₂ ..).trans h); have q := abs_le.1 ((abs_rk_sub_le ..).trans h)
  rw [Lin.Map.graph_total, ← PHom.map_map _ _ m.1, ← (B.shift g).map_top, (B.shift g).exc_apply_apply (Class.top _) (Class.map _ m.1)] at p
  rw [Lin.Map.rk_graph, (B.shift g).rk_eq m.1] at q
  have := dist_triangle_right x.graph (B.shift g y.graph) (B.shift g Y)
  rw [(B.shift g).dist_eq k.1 m.1, ← (B.shift g).graph_onMap k.1, Lin.Map.dist_graph, dist_eq_two_mul_excess y.graph, y.rk_graph] at this
  grw [eq, ← Lin.Map.sub_comp, Lin.Map.range, Lin.Map.image_comp, le_top (a := (each κ u).image ⊤)]
  linarith

end Descends

end PCurvatureTheory.Hull
