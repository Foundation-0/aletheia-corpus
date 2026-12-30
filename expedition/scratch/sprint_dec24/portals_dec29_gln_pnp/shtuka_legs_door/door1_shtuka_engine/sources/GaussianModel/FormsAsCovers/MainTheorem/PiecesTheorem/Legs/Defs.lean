import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.FunctionOfDeterminant
import GaussianModel.FormsAsCovers.Cover.ClassField.ClassField

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.LegFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points Powers.Shtuka Powers.Joint Powers.Canonical Cover.ClassField
open Blur.Dense (legFunctions legFunctions_legs legFunctions_act legFunctions_flow)
open FormsAsCovers.Graph (base)
open RamanujanBound.Cusp (GA)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {B : Base}
  {X : (Sht (matrices L) n).Sub ι} {F : CoverField L}

variable (L n) in
theorem exists_toOne : ∃ σ : PartialFieldEmb (legFunctions (matrices L) n) (RankOneShtuka L n), ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding (Const L) Ω} {T S}
    (a : IsGeneric (n := n) (matrices L) j T) (b : IsGeneric (matrices L) j S), IsPair (matrices L) j T S →
      ∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι}, legFunctions _ n X → b.emb (σ X) = a.emb X := by
  obtain ⟨B, x, h⟩ := exists_isExact L n
  obtain ⟨σ, e⟩ : ∃ σ : PartialFieldEmb (legFunctions (matrices L) n) (RankOneShtuka L n),
      ∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι}, legFunctions _ n X → (rankOne L n B).emb (σ X) = x.emb X :=
    ⟨(rankOne L n B).emb.invOn.comp (x.emb.toPartialFieldEmb _) fun _ _ _ => mem_rankOne h, fun m => SitedFieldEmbedding.apply_invOn _ (mem_rankOne h m)⟩
  refine ⟨σ, fun {Ω _ _ j T S} a b pair ι _ X m => dist_le_zero.1 ?_⟩
  have meet := (pair.rk_inf_eq h.pair a b x.generic.isGeneric (rankOne L n B).generic.isGeneric X (σ X)).trans (rk_emb_inf x (rankOne L n B) X (σ X)).symm
  have rank := congrArg rk (e m)
  simp only [e m, inf_idem, Emb.rk_eq] at meet
  simp only [Emb.rk_eq] at rank
  rw [dist_comm, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  simp [meet, rank]

variable (L n) in
def toOne : PartialFieldEmb (legFunctions (matrices L) n) (RankOneShtuka L n) := (exists_toOne L n).choose

theorem emb_toOne {x : B.Point L n} {y} (h : IsDet x y) (m : legFunctions _ n X) : y.emb (toOne L n X) = x.emb X :=
  ((Kbar L).incl.upow B.𝒰).eq_iff.1 (by rw [x.incl_emb, y.incl_emb]; exact (exists_toOne L n).choose_spec x.generic.isGeneric y.generic.isGeneric h m)

theorem toOne_legs {Z : L.Sub ι} (z : legField L n Z) :
    toOne L n (Sht.leg₁ L n Z) = Sht.leg₁ L (base n) Z ∧ toOne L n (Sht.leg₂ L n Z) = Sht.leg₂ L (base n) Z := by
  obtain ⟨B, x, y, h⟩ := exists_isDet L n
  obtain ⟨Z, rfl⟩ := (Kbar L).field.exists_incl (legField_le_closure L _ z)
  have w := legField_base.ge z
  exact ⟨y.emb.eq_iff.1 ((emb_toOne h (legFunctions_legs z).1).trans ((x.emb_leg₁ z).trans (y.emb_leg₁ w).symm)),
    y.emb.eq_iff.1 ((emb_toOne h (legFunctions_legs z).2).trans ((x.emb_leg₂ z).trans (y.emb_leg₂ w).symm))⟩

@[simp] theorem toOne_const (C : (Const L).Sub ι) : toOne L n (Sht.const _ n C) = Sht.const _ _ C := by
  simpa only [Sht.leg₁_const] using (toOne_legs (n := n) (legField_const C)).1

theorem toOne_flow (m : legFunctions _ n X) (t : ℝ) : toOne L n ((Sht.scaling _ n).emb t X) = (Sht.scaling _ _).emb t (toOne L n X) := by
  obtain ⟨B, x, y, h⟩ := exists_isDet L n
  exact y.emb.eq_iff.1 ((emb_toOne h (legFunctions_flow m _)).trans ((x.emb_flow X t).trans (by rw [y.emb_flow, emb_toOne h m])))

omit [NeZero n] in
theorem act_detGL (g : GA (frank n) (Fld n)) (Y : (RankOneShtuka L n).Sub ι) : Sht.act _ (detGL n g) Y = shift L n (QuotientGroup.mk g.det⁻¹) Y := by
  refine .trans ?_ (shift_mk (n := n) g.det⁻¹ Y).symm
  rw [← map_inv, detGL_eq, ideleGL_eq, inv_inv]; rfl

theorem toOne_act (m : legFunctions _ n X) (g) : toOne L n (Sht.act _ (resGL n g) X) = Sht.act _ (detGL n g) (toOne L n X) := by
  obtain ⟨B, x, y, h⟩ := exists_isDet L n
  have b : IsGeneric (matrices L) x.generic.const y.generic.model := y.generic.isGeneric
  refine b.emb.eq_iff.1 (((exists_toOne L n).choose_spec x.generic.isGeneric b h (legFunctions_act m _)).trans ?_)
  rw [IsGeneric.emb_act _ (restrictScalarsGL_mem ..), IsGeneric.emb_act _ (detGL_mem _)]
  exact ((exists_toOne L n).choose_spec _ _ (IsPair.act h g) m).symm

variable (h : Receives n F)

def toSquare : PartialFieldEmb (legFunctions (matrices L) n) F.Sq := h.emb.compPartialFieldEmb (toOne L n)

theorem toSquare_apply : toSquare h X = h.emb (toOne L n X) := rfl

@[simp] theorem toSquare_const (C : (Const L).Sub ι) : toSquare h (Sht.const _ n C) = F.sqConst C := by simp [toSquare_apply]

theorem toSquare_flow (m : legFunctions _ n X) (t : ℝ) : toSquare h ((Sht.scaling _ n).emb t X) = F.sqScaling.emb t (toSquare h X) := by
  rw [toSquare_apply, toOne_flow m, h.emb_flow, toSquare_apply]

theorem toSquare_legs {Z : F.lin.Sub ι} (z : legField L n (F.incl Z)) :
    toSquare h (Sht.leg₁ L n (F.incl Z)) = F.leg₁ Z ∧ toSquare h (Sht.leg₂ L n (F.incl Z)) = F.leg₂ Z := by
  simp only [toSquare_apply, toOne_legs z]; exact ⟨h.emb_leg₁ (legField_base.ge z), h.emb_leg₂ (legField_base.ge z)⟩

theorem legs_mem_range {Z : F.lin.Sub ι} (z : legField L n (F.incl Z)) : (toSquare h).range (F.leg₁ Z) ∧ (toSquare h).range (F.leg₂ Z) :=
  ⟨⟨_, (legFunctions_legs z).1, (toSquare_legs h z).1⟩, _, (legFunctions_legs z).2, (toSquare_legs h z).2⟩

theorem isGaloisExt (G : Weil F) : IsGaloisExt (toSquare h).range ⊤ := G.isGaloisExt fun _ _ _ z => legs_mem_range h (intField_le_legField L n z)

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

theorem toSquare_act (G : Weil (classField L n)) (m : legFunctions _ n X) (g : GA (frank n) (Fld n)) :
    toSquare (receives_class L n) (Sht.act _ (resGL n g) X) = G.second (artin G (QuotientGroup.mk g.det⁻¹)) (toSquare (receives_class L n) X) := by
  rw [toSquare_apply, toOne_act m, act_detGL, emb_shift G, toSquare_apply]

theorem exists_shift_eq (a : SitedFieldEmbedding (Sht (matrices L) n) Ω) (b : SitedFieldEmbedding (RankOneShtuka L n) Ω) (legs : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : L.Sub ι⦄, legField L n Z →
    a (Sht.leg₁ L n Z) = b (Sht.leg₁ L _ Z) ∧ a (Sht.leg₂ L n Z) = b (Sht.leg₂ L _ Z)) :
    ∃ c : normOne n, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Lin.Sub _ ι⦄, legFunctions _ n X → a X = b (shift L n c (toOne L n X)) := by
  have le : radial L n ≤ (toOne L n).range := radial_le fun _ _ _ z => have z := legField_base.le z
    ⟨⟨_, (legFunctions_legs z).1, (toOne_legs z).1⟩, _, (legFunctions_legs z).2, (toOne_legs z).2⟩
  have rich : (toOne L n).range.Rich := rich_of_le (k := Sht.consts _ _)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ C => le (Sht.leg₁_const (n := base n) C ▸ radial_leg₁ (legField_const C)))
  have gal := (hasRoots_radial (.id (RankOneShtuka L n)) (E := (toOne L n).range) le).isGaloisExt rich.packings
  obtain ⟨_, _, _, j, τ, e⟩ := gal.extend rich (a.compPartialFieldEmb (toOne L n).symm)
  replace e {ι : Type} [Finite ι] {X : Lin.Sub _ ι} (m : legFunctions _ n X) : τ (toOne L n X) = j (a X) := by
    rw [e ((toOne L n).range_self m), SitedFieldEmbedding.compPartialFieldEmb_apply, PartialFieldEmb.symm_apply_apply _ m]
  let υ := τ.after (.id _) fun _ _ Y => SubField.sup_right (SitedFieldEmbedding.range_self _ Y)
  obtain ⟨c, eq⟩ := ((shift L n).restrict (normOne n)).conjugate (j.comp b).toPoint υ.toPoint fun _ _ _ rad =>
    radial_le (D := .equalizer υ (j.comp b)) (fun _ _ Z z => by
      replace z := legField_base.le z
      have x := e (legFunctions_legs z).1
      have y := e (legFunctions_legs z).2
      simp only [toOne_legs z, legs z] at x y
      exact ⟨x, y⟩) rad
  exact ⟨c, fun _ _ _ m => j.eq_iff.1 ((e m).symm.trans (eq _))⟩

end FormsAsCovers.Summit.LegFunctions
