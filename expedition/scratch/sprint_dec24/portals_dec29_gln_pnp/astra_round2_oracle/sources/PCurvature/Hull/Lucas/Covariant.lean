import PCurvature.Hull.Lucas.Flip
import PCurvature.Hull.Lucas.Thick
import PCurvature.Hull.Descent.Main

noncomputable section
namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties RankTwoForms.Planes Function Real Setting Ground
open GaussianVarieties.Pascal (Mark field thick depth thick_pos)
open GaussianFoundations.Motives (GalQ)
open Arakelov.Places (IsNearBoundedHeight smallHeight_zero_iff Conj)

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {σ κ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype κ] {ε δ : ℝ}
  {X : Board σ → GalQ → L.Sub κ}

theorem exists_conjugator (s : Finset (σ × Option F × ℝ)) (pos : 0 < δ) : ∃ A : Model F σ, s ⊆ A.leaves ∧ A.δ = δ ∧
    ∃ (Φ : (σ × Mark ⊕ σ × Option F × ℝ → L.Sub Unit) → _) (S : Set Site), Formula Φ ∧ S.Countable ∧
      ∀ B g, Avoid S B.leg → ∃ u, A.Carries B g u ∧ dist u.graph (Φ (Sum.elim (leaves B.leg g) (B.shift g <| A.leaf ·))) ≤ δ := by
  classical
  have third : 0 < δ / 3 := by positivity
  obtain ⟨Φ, φ, moves⟩ := moves_all σ matrices _ third
  obtain ⟨l, lip⟩ := φ.exists_list
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt third (l.length + 1)
  have z : 0 ≤ l.length * η := by positivity
  obtain ⟨A, sub, rfl, model⟩ := exists_model (s ∪ l.toFinset.image fun a => (a.1.elim id id, a.2.1.map Nat.cast, a.2.2)) η0
  obtain ⟨S, -, c, lies⟩ := On.exists_countable_family (S := .univ) (ι := fun _ => Unit) (X := fun a : A.leaves => A.leaf a) fun a =>
    let ⟨S, c, f⟩ := Sited.exists_fixed (A.leaf a); ⟨S, le_top, c, f⟩
  refine ⟨{A with δ, pos}, by simp [sub], rfl, _, S,
    φ.rename fun a => a.1.map (·, a.2.1.map Nat.cast, a.2.2) (·, a.2.1.map Nat.cast, a.2.2), c, fun B g d => ?_⟩
  obtain ⟨G, apart, off⟩ := Board.exists_legs σ B.M (Set.countable_iUnion fun s => (B.leg s).finite.countable)
  obtain ⟨u, h⟩ := model (.ofLegs B.pos G apart)
  obtain ⟨u, outside, i, bdl, low, near⟩ := Conj.exists_on (S := (⋃ s, (B.leg s).sites)ᶜ) (α := A.leaves)
    ⟨u, (h g).1, (smallHeight_zero_iff.1 (h g).2).1, (smallHeight_zero_iff.1 (h g).2).2, fun a => (h g).3 a a.2⟩
    (Arakelov.Places.uncountable_compl (Set.countable_iUnion fun s => (B.leg s).finite.countable)) (fun _ => On.compl (GaussianVarieties.Pascal.on_step ..) (off _))
    fun a => On.compl ((B.shift g).on (A.mem a).1 (lies a)) (Set.disjoint_iUnion_left.2 fun s => (d.2 s).symm)
  obtain ⟨U, j, cheap, graph, carry⟩ := moves (Sum.elim B.leg G) <| by
    simp only [Set.disjoint_iUnion_left] at off
    rintro (a | a) (b | b) n; exacts [B.disjoint (by simpa using n), off .., (off ..).symm, apart (by simpa using n)]
  have fixed s a := Arakelov.Places.image_eq_self i.1 (On.indep_compl (On.mono (GaussianVarieties.Pascal.on_step (B.leg s) a) (Set.subset_iUnion (B.leg · |>.sites) s)) outside).symm
  have k := smallHeight_zero_iff.2 ⟨bdl, low⟩
  refine ⟨(u.comp U).comp (u.inv i), ⟨(i.comp j).comp (Equiv.ofBijective u i).symm.bijective, ?_, fun a m => ?_⟩, ?_⟩
  · simp only [Lin.Map.graph_comp, u.graph_inv]
    exact ((k.relComp cheap).relComp (k.comap _)).mono (by simp) (by dsimp only; nlinarith [B.pos])
  · rw [Board.leaf, ← fixed, Lin.Map.image_comp, show ∀ X, (u.inv i).image (u.image X) = X from fun _ => by
      rw [← Lin.Map.image_comp, u.inv_comp, Lin.Map.image_one], Lin.Map.image_comp]
    exact (dist_triangle ..).trans ((add_le_add ((u.dist_image_le ..).trans (carry a.1 _)) (near ⟨a, m⟩)).trans (by dsimp only; linarith))
  have inv x : u.inv i (u x) = x := DFunLike.congr_fun (u.inv_comp i) x
  rw [show ((u.comp U).comp (u.inv i)).graph = (each _ u).image U.graph from Lin.Sub.ext <| (Arakelov.Places.bijective_diag i).2.forall.2 fun x => by
    simp only [Lin.Map.mem_image, (Arakelov.Places.bijective_diag i).1.eq_iff, exists_eq_right, mem_iff_rel, Lin.Map.rel_graph]
    change u (U (u.inv i (u fun i => x (.inl i)))) = u (fun i => x (.inr i)) ↔ _
    rw [inv, i.1.eq_iff]]
  refine (dist_triangle ..).trans ((add_le_add ((Lin.Map.dist_image_le ..).trans graph) (lip (δ := A.δ) i ?_)).trans (by linarith))
  rintro ⟨s | s, o, t⟩ m
  · cases o <;> simpa [fixed, leaves, GaussianVarieties.Pascal.conj] using η0.le
  have := near ⟨(s, o.map Nat.cast, t), sub ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, List.mem_toFinset.2 m, rfl⟩)⟩
  cases o <;> simpa [Board.leaf, GaussianVarieties.Pascal.conj] using this

theorem exists_expr (h : Descends F X) (pos : 0 < ε) : ∃ (e : Expr (field matrices).toClass (fun _ : σ × Mark => Unit) κ) (S : Set Site), S.Countable ∧
    ∀ B g, Avoid S B.leg → dist (X B g) (e.eval (B.shift g).toPHom (leaves B.leg g)) ≤ ε := by
  obtain ⟨s, δ, δ0, h⟩ := eventually_fine.1 (h _ (half_pos pos))
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos pos) (Fintype.card κ)
  obtain ⟨A, sub, eq, Φ, S, φ, c, k⟩ := exists_conjugator s (lt_min δ0 η0)
  obtain ⟨Y, y, h⟩ := h A sub (by simp [eq])
  obtain ⟨e, he⟩ := (Formula.finsetInf (@Finset.univ κ (.ofFinite κ)) fun k => φ.comap (.pull (Sum.map (fun _ => k) fun _ => k))).exists_expr
    (C := (field matrices).toClass) (fun φ P => Sum.elim P (φ <| A.leaf ·)) <| Sum.forall.2
      ⟨fun a => (Expr.exists_gen _ (fun _ => Unit) a).imp fun _ h _ _ => h _ _, fun a => (Expr.exists_const _ (A.mem a).1).imp fun _ h _ _ => h _ _⟩
  obtain ⟨e', he'⟩ := Expr.exists_const (fun _ : σ × Mark => Unit) ((field matrices).comap (f := (.snd : Mat (κ ⊕ κ) κ)) y.1)
  obtain ⟨p, hp⟩ := e'.exists_inf e; obtain ⟨q, hq⟩ := p.exists_map .fst
  refine ⟨q, S, c, fun B g d => ?_⟩
  obtain ⟨u, carries, near⟩ := k B g d
  rw [hq, hp, he, he', PHom.map_comap _ _ y.1, show X B g = (each κ u).preimage ((each κ u).image (X B g)) by
    rw [Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 (Arakelov.Places.bijective_diag carries.1).1, sup_bot_eq]]
  refine (dist_relPreimage ..).trans ((add_le_add ?_ (h B g u carries)).trans_eq (add_halves ε))
  rw [Arakelov.Places.graph_diag]
  exact (dist_inter ..).trans ((Finset.sum_le_sum fun _ _ => (dist_comap_le ..).trans (near.trans (min_le_right ..))).trans (by simpa using small.le))

theorem thick_descends (h : Descends F X) (pos : 0 < ε) : ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in thick matrices, ∀ B B' : Board σ, Avoid S B.leg → Avoid S B'.leg →
    B'.M.scale = y.2.1 * B.M.scale → (∀ s, (B.leg s).Coarser (B'.leg s).toActs y.2.1) → distAt (depth y (log B.M.scale)) (X B y.2.2.2) (X B' 1) ≤ ε := by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨e, S, s, near⟩ := exists_expr h third
  obtain ⟨T, t, fix⟩ := Sited.exists_fixed e.K
  refine ⟨S ∪ T, s.union t, ?_⟩
  filter_upwards [thick_pos matrices, thick_expr (S := S ∪ T) e ⟨T, by simp, t, fix⟩ third] with y div h B B' d d' scale c
  replace scale : log B.M.scale + log y.2.1 = log B'.M.scale := by rw [scale, log_mul (mod_cast y.2.1.2.ne_zero) B.pos.ne', add_comm]
  specialize h _ B.leg B'.leg (exp_log B.pos).symm (by rw [scale, exp_log B'.pos]) d d' c
  rw [scale] at h
  have := (abs_le.1 ((abs_distAt_sub_le (div (log B.M.scale)) ..).trans (add_le_add
    (near B y.2.2.2 ⟨d.1, (d.2 · |>.mono_left le_sup_left)⟩) (near B' 1 ⟨d'.1, (d'.2 · |>.mono_left le_sup_left)⟩)))).2
  linarith

end PCurvatureTheory.Hull.Lucas
