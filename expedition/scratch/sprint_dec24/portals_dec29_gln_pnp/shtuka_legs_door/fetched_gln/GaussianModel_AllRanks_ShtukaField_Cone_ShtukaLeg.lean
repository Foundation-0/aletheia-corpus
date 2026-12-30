import GaussianModel.AllRanks.ShtukaField.Cone.Main
import GaussianModel.AllRanks.ShtukaField.Cone.Cover
import GaussianModel.AllRanks.ShtukaField.FarValues
import GaussianModel.AllRanks.Descent.Main

noncomputable section
namespace Grand.Tangent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {Z : L.Sub ι} {s : FarPoint n → ℝ}

variable (L n) in
theorem exists_not_neutral : ∃ Z : L.Sub Unit, legField L n Z ∧ ¬Neutral Z := by
  obtain ⟨X, moves⟩ := Sht.exists_flow_ne (W := matrices L) (n := n) one_ne_zero
  obtain ⟨Y, v, inv⟩ := Sht.exists_values X
  obtain ⟨x, int⟩ := GenericPoint.exists_int (W := matrices L) (n := n) (tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop)
  by_contra! h
  refine moves (x.emb.eq_iff.1 ?_)
  rw [v.emb_flow, v.emb_eq]; congr 1; funext i
  obtain ⟨m, α, e⟩ := int i
  exact e ▸ (closedFlow L).neutral _ (h _ (FarPoint.legField_invariant (inv _) fun _ => ⟨_, rfl⟩))

variable (L) in
theorem _root_.Grand.intField_le_coverField {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar) : intField L ≤ coverField L i := by
  let _ : HasField 1 := ⟨ℚ, 1, one_pos, by simp⟩
  obtain ⟨Z, m, z⟩ := exists_not_neutral L 1
  have r (a) : ∃ q : ℚ, (FarPoint.ofField (embeddingInAlgebraicClosure₂ 1)).α a = q := ⟨_, eq_ratCast (F := ℚ →+* _) (embeddingInAlgebraicClosure₂ 1) _⟩
  exact (FarPoint.intField_le_invariants m r z).trans (FarPoint.invariants_le_coverField _ fun a => let ⟨q, e⟩ := r a; ⟨q, by simp [e]⟩)

omit [NeZero n] in
variable (L n) in
theorem _root_.Grand.intField_le_legField : intField L ≤ legField L n := intField_le_coverField L _

variable (h : IsLeg (matrices L) fun x => (s x).exp)
include h

theorem IsLeg.exists_near (z : legField L n Z) {ε : ℝ} (p : 0 < ε) :
    ∃ Y, ∀ x : GenericPoint (matrices L) n, dist (ulim x.𝒰 fun i => frob L (s (x.pt i)) Z) (x.emb Y) < ε := by
  let q := FarPoint.ofField (embeddingInAlgebraicClosure₂ n)
  choose num site using fun t => (FarPoint.mem_sites_ofField (embeddingInAlgebraicClosure₂ n)).1 (q.mem_sites.2 ⟨t, rfl⟩)
  obtain ⟨e, near⟩ : ∃ e : FarFormula L _ ι, e.gap (constants L).incl (q.model (matrices L)) Z < ε := z ε p
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 near) (6 * e.weight)
  have (a : e.Frames) : NearlyOver (matrices L) fun x l => (q.model (matrices L)).scale (s x) (e.kind a) (e.label l) := by
    simp only [FarPoint.model_scale, FarPoint.frame, ← funext site]
    exact h.model (mul_pos (e.kind a).2 (density_pos q.g)) _ _ _ _
  choose K akin using (this · δ d)
  obtain ⟨S, c, o, r⟩ := Site.exists_large ((eventually_on Z).and (eventually_on e.rel))
  obtain ⟨π, placed⟩ := (eventually_placed c e.frame fun l => K (e.frame l) l).exists
  let f : Formula (Const L) e.Frames e.Slots ι := ⟨⟨e.Slots, e.Frames, e.frame, fun a => a, fun l => l⟩, e.rel⟩
  refine ⟨f.eval (Sht.const _ n) K π, fun x => ?_⟩
  have z' : On S (ulim x.𝒰 fun i => frob L (s (x.pt i)) Z) := on_ultralimit <| .of_forall fun _ => (frob L _).toPPoint.on (legField_le_closure L n z) o
  rw [f.map_eval, ← Formula.gap_eq_of_placed (e := f) (T := fun a l => x.emb (K a l)) (g := π)
    ⟨fun l => by simpa only [x.emb.map_perm] using x.emb.on (placed.off l), fun k => by simpa using x.emb.toPoint.indep (placed.indep k)⟩ c z' r,
    show x.emb.comp (Sht.const _ n) = x.const by ext1; simp]
  have t := e.tendsto_gap x.𝒰 (fun _ => (constants L).incl) (fun i => (q.model (matrices L)).scale (s (x.pt i))) fun i => frob L (s (x.pt i)) Z
  simp only [FarPoint.gap_frob (x := q) z, SitedFieldEmbedding.ulim_const_eq_udiag_comp, tendsto_const_nhds_iff] at t
  have b := le_of_abs_le (f.abs_gap_sub_le x.const (T := fun a l => x.emb (K a l))
    (T' := fun a l => x.lim fun y => (q.model (matrices L)).scale (s y) (e.kind a) (e.label l)) d.le (akin · x) (ulim x.𝒰 fun i => frob L (s (x.pt i)) Z))
  linarith [t.trans (congrFun (f.gap_relabel x.const e.kind (fun _ => e.label) _) _), show f.weight * δ = e.weight * δ from rfl]

theorem IsLeg.exists_leg : ∃ σ : PartialFieldEmb (legField L n) (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z →
    Sht.HasValues (σ Z) fun x => frob L (s x) Z := by
  obtain ⟨x⟩ : Nonempty (GenericPoint (matrices L) n) := inferInstance
  have mem {ι : Type} [Finite ι] {Z : L.Sub ι} (z : legField L n Z) : x.emb.range (ulim x.𝒰 fun i => frob L (s (x.pt i)) Z) :=
    x.emb.range.closed.of_dist fun ε p => let ⟨Y, d⟩ := h.exists_near z p; ⟨_, x.emb.range_self Y, d x⟩
  refine ⟨x.emb.invOn.comp ((PartialFieldEmb.ulim x.𝒰 fun i => frob L (s (x.pt i))).restrict (legField_le_closure L n)) fun _ _ _ => mem, fun {_ _ Z} z =>
    ⟨fun _ => legField_le_closure L n (legField_frob z _), fun y => FarPoint.gap_frob_of_invariant (y := .ofField (embeddingInAlgebraicClosure₂ n)) (legField_frob z (s y)) y, Sht.tendsto_gap fun y => eq_of_forall_dist_le fun ε p => ?_⟩⟩
  obtain ⟨Y, d⟩ := h.exists_near z (half_pos p)
  have := d x
  rw [← x.emb.apply_invOn (mem z), x.emb.dist_eq, ← y.emb.dist_eq] at this
  exact (dist_triangle_right ..).trans ((add_lt_add this (d y)).trans_eq (add_halves ε)).le

end Grand.Tangent
