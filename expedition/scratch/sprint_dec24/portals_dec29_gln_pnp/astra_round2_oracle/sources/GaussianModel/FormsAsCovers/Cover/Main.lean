import GaussianModel.FormsAsCovers.Cover.Base.Main
import GaussianModel.FormsAsCovers.Cover.Base.LieCoverLabels
import GaussianModel.FormsAsCovers.Cover.Model.Main
import GaussianModel.FormsAsCovers.Period.Local.Main
import GaussianModel.FormsAsCovers.Period.Local.DisjointFibres

noncomputable section

namespace FormsAsCovers.Cover
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Period FormsAsCovers.Close NumberField Filter Space
open Grand (HasField Fld frank Arith thetaCode legField)
open FormsAsCovers.Graph (Pair graph Meets base)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)
open GaussianFoundations.Integers (Realisation)
open FormsAsCovers.Powers (CoverField)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Y Z : Flow} {M : GaussianFoundations.Integers.Cover (thetaCode L) Y}
  {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] [NeZero N]

structure Shtukas (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n)) (R : Realisation M L') (Γ : LanglandsGroupTheory.Labels M (Fld n)) (S : Finset (Place (Fld n))) where
  moderate : (CoverField.of M).Moderate
  two : (CoverField.of M).Two
  divisor : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Y
  unit : GaussianFoundations.Copy L' L → (ℕ →₀ ℝ) → ℕ → Grand.InvertibleMatrixClass (CoverField.of M).Sq
  equations : AreEquations R divisor unit
  copy : GaussianFoundations.Copy L' L
  isUnits : Grand.Volume.IsUnits (CoverField.of M).sqScaling (CoverField.of M).sqSizes Grand.Variety.late (unit copy)
  cauchy : ∀ h ∈ (CoverField.of M).sqSizes, ∀ χ, h.matrixSizes.Agree (Grand.Variety.late.toFilter ×ˢ Grand.Variety.late.toFilter) (unit copy χ ·.1) (unit copy χ ·.2)
  variety : Over.Total 𝓖 𝓗 ((moderate.sqFactor two).adjoin (u := unit copy) isUnits cauchy) (.inr ..)
  adelic : Model.IsAdelic variety
  act : Model.Special n → GaussianFoundations.Galois.SitedFieldEmbedding variety.Ω variety.Ω
  acts : Model.Acts variety act
  P : Type
  [meets : Meets (2 * frank n - 1) P]
  [action : MulAction (Model.Special n) P]
  place : P → Pair n × (ℕ → ℝ)
  places : ∃ G, Model.ArePlaces G variety place
  moves : Model.Moves place
  sections : Nonempty (Model.Sections (GaussianFoundations.Laurent.Op variety.k.lin) (Over.val <| place ·) variety.monos.Mono (GaussianFoundations.Laurent.OpHom.ofFEmb <| act ·) Model.move)
  fibres : Set (Fibre R (base n))
  profiles : AddSubmonoid (flow Γ → ℝ)
  countable : fibres.Countable ∧ Countable profiles
  good : ∀ J ∈ fibres, J.prime ∉ S
  supply : IsDenseProfileMonoid profiles
  enough : (boxes (n := base n) R Γ).Enough S fibres profiles
  bands : Period.Base ((boxes (n := base n) R Γ).only fibres) (total P) profiles
  isTrue : IsTrue divisor place bands

attribute [instance] Shtukas.meets Shtukas.action

variable {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {R : Realisation M L'} {Γ : LanglandsGroupTheory.Labels M (Fld n)} {S : Finset (Place (Fld n))}

theorem exists_model (le : legField L (base n) ≤ M.field) (group : Γ.group = Graph.Base.fixing le) (rich : (Powers.Bands.consts R.curve).Rich) (lie : Y.Lie)
    (rank : 2 ≤ frank n) {Q : _ → _ → Set _} (generic : ∀ E u, AreEquations R E u → Q E u ∈ R.ext.copies) :
    ∃ X : Shtukas 𝓖 𝓗 R Γ S, X.copy ∈ Q X.divisor X.unit := by
  obtain ⟨⟨𝓜⟩, 𝓣, two⟩ := And.intro (CoverField.moderate_of_lie M lie) (CoverField.exists_two (F := .of M) n (Graph.Base.legField_base (L := L) (n := n) ▸ le))
  obtain ⟨E, u, eqs, h⟩ := exists_true R le group rich lie rank 𝓖 𝓗 𝓜 𝓣 S
  obtain ⟨p, ⟨U, cauchy, h⟩, m⟩ := (h.and (generic E u eqs)).exists
  obtain ⟨J, adelic, σ, model⟩ := Model.exists_total 𝓖 𝓗 rank 𝓜 two U cauchy
  obtain ⟨G, P, _, x, places, A, 𝒯, ⟨count, good, enough⟩, few, supply, D, true⟩ := h J adelic.legs
  obtain ⟨_, moves, sections⟩ := model.places places fun q m p e => show (p.det, q.2) ∈ G from e ▸ m
  exact ⟨⟨𝓜, 𝓣, E, u, eqs, p, U, cauchy, J, adelic, σ, model.1, P, x, ⟨_, places⟩, moves, sections, A, 𝒯, ⟨count, few⟩, good, supply, enough, D, true⟩, m⟩

namespace Shtukas
variable (X : Shtukas 𝓖 𝓗 R Γ S)

abbrev sharp : Set X.P := {p | (X.place p).1.chain.z = 0}

variable (N) in
abbrev Charts := Global.Charts X.sharp (fun p => (X.place p).1.chain) (fun p => graph (X.place p).1.det) N

instance : Nonempty (X.Charts N) :=
  have h := X.places.choose_spec.hecke
  (exists_charts h.1 h.2 (h.3 ⟨·, ·⟩) (h.4 ⟨·, ·⟩) (h.5 ⟨·, ·⟩) one_pos).nonempty

theorem liesOver (level : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) : X.bands.LiesOver (n := n) N X.sharp S (X.place · |>.1) := by
  have places := X.places.choose_spec.hecke
  have h := X.isTrue.orders
  refine ⟨places, fun 𝔭 m => exists_good (level 𝔭 m), fun G => ?_, fun {ψ} m => ?_⟩
  · rw [h.legs.1, h.legs.2]; exact ⟨funext fun p => (G.orders places p).1, funext fun p => (G.orders places p).2⟩
  refine (X.isTrue.obeys.exists_graph (X.place · |>.1.det_fixed) (X.supply.1 m)).imp fun C => .imp_right fun k p q => ?_
  have l := h.band m ((Graph.z_eq_of_fieldAnomaly (X.place p).1.first).trans p.2)
  exact (k p (q.trans_le l)).imp fun _ => .imp_right l.trans

theorem areFibres : Local.AreFibres X.sharp X.bands.z := X.isTrue.orders.legs.1 ▸ Local.areFibres_legs (x := (X.place · |>.1)) X.places.choose_spec.hecke.1

end Shtukas

open Classical in
theorem exists_extend {F ι : Type} [Field F] [NumberField F] {B : Boxes F Y ι} {S A 𝒯 r t} (h : (B.only A).IsLocal S .univ 𝒯 r t) (enough : B.Enough S A 𝒯) : ∃ u,
    B.IsLocal S A 𝒯 r u ∧ (∀ 𝔭 p, (B.only A).SatisfiesHeckeRecurrence .univ 𝒯 r t 𝔭 p → B.SatisfiesHeckeRecurrence A 𝒯 r u 𝔭 p) ∧ ∀ f, HasDensity A 𝒯 r u f → HasDensity .univ 𝒯 r t f := by
  obtain ⟨e, eq⟩ : ∃ e : (A → (Y → ℝ) → ℝ) → ι → (Y → ℝ) → ℝ, ∀ u {J} (m : J ∈ A), e u J = u ⟨J, m⟩ := ⟨fun u J => if m : J ∈ A then u ⟨J, m⟩ else 0, by simp +contextual⟩
  have near {𝔭 u} (h : (B.only A).IsLipschitz .univ 𝒯 𝔭 u) : B.IsLipschitz A 𝒯 𝔭 (e u) := fun K k => (h k).imp fun C l J m => eq u m ▸ l ⟨J, m⟩ trivial
  exact ⟨fun s => e (t s), ⟨h.1, h.2, enough, fun _ _ => near (h.near ..), fun m => by simpa only [eq _ m] using h.add trivial,
    fun m k => by simpa only [eq _ m, eq _ k] using h.same trivial trivial⟩, fun 𝔭 p => .imp fun I => .imp_right fun k L s ψ m ε pos =>
      let ⟨u, a, b⟩ := k L s ψ m ε pos; ⟨fun j => e (u j), fun j m => near (a j m), fun J m => by simpa only [eq _ m] using! b ⟨J, m⟩ trivial⟩,
    fun f k => ⟨k.1, fun J _ => by simpa only [eq _ J.2] using k.2 J J.2⟩⟩

omit [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] [NeZero n] in
theorem isTrue_base (h : Γ.IsTrue (Fast.ordinary L n)) : LanglandsGroupTheory.Labels.IsTrue (E := Fld (base n)) (Fast.ordinary L (base n)) Γ := by
  rw [Fast.ordinary, Graph.Base.femb_base_eq]; exact h

variable {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {α : Place (Fld n) → Fin (frank n) → ℂ}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem main (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (tame : IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) : ∀ᶠ S : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y⦄ ⦃M : GaussianFoundations.Integers.Cover (thetaCode L) Y⦄ ⦃Γ : LanglandsGroupTheory.Labels M (Fld n)⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, Fast.IsRestriction q → Y.Lie →
    ∀ ⦃L' : Lin⦄ [GaussianFoundations.World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] ⦃R : Realisation M L'⦄ ⦃𝓖 𝓗⦄ (X : Shtukas 𝓖 𝓗 R Γ S) (K : X.Charts N),
    ∀ Q ∈ (total X.P).rich ×ˢ (space X.sharp).rich, Local.ForLarge (GaussianFoundations.Laurent.Op X.variety.k.lin) X.P fun T H =>
      ∀ (A : Type) [Ring A] [Algebra ℚ A] [RamanujanBound.BigLength A], ∃ (T' : Sheaves X.sharp) (ρ : (T.whole.sheaves H A).Ob → T'.Ob) (χ : _),
        (T.whole.sheaves H A, T') ∈ Q ∧ X.bands.Localises Subtype.val (T.whole.sheaves H A) T' ρ χ Local.euler ∧ (∃ b, HasSummands (T.whole.sheaves H A) b) ∧
        ∀ M, (∀ J, X.bands.IsThick _ M J) →
          X.fibres.Nonempty ∧ ∃ f, HasDensity .univ X.profiles (1 / 16) (Period.Base.test (n := n) (x := (X.place · |>.1)) φ X.bands K ρ χ M) f ∧
            IsSolution (recurrence α ramanujan) Fr S (f ∘ q) := by
  have few := Ideal.finite_factors (I := .span {(N : 𝓞 (Fld n))}) (by simp [NeZero.ne])
  filter_upwards [Cover.exists_solution (n := base n) (Fast.isOrdinary (n := base n) abs (isTrue_base true)) frob, eventually_ge_atTop few.toFinset]
    with S sol big Y M Γ q res lie L' _ _ _ R 𝓖 𝓗 X K Q rich
  have := X.countable.1.to_subtype; have := X.countable.2
  have h := X.liesOver (N := N) fun 𝔭 => mt fun m => big (by simpa using m)
  refine (Local.forLarge (n := n) _ h X.areFibres X.places.choose_spec.big (Eventually.and rich (h.rules (n := n) tame K X.supply Set.countable_univ (fun J _ => X.good J J.2)
    (fun J _ _ d => ⟨J, trivial, rfl, d⟩) α))).mono fun T H k A _ _ _ => ?_
  obtain ⟨T', ρ, χ, ⟨m, rules⟩, l, ⟨b, sum⟩, angles⟩ := k A
  refine ⟨T', ρ, χ, m, l, ⟨b, sum⟩, fun C thick => ?_⟩
  replace rules := rules l sum C fun J _ => thick J
  obtain ⟨u, loc, recurs, density⟩ := exists_extend rules.1 X.enough
  exact (sol res lie (group_eq_fixing (n := base n) abs (isTrue_base true) res).1 R (recurrence (n := n) α ramanujan) loc <|
    (Subtype.val_injective.tendsto_cofinite.eventually (S.eventually_cofinite_notMem.and satake)).mono fun v k =>
      recurs _ _ (rules.2 v k.1 (angles _ k.1) k.2)).imp_right (.imp fun f => .imp_left (density f))

theorem exists_cover (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (rank : 2 ≤ frank n) (M : GaussianFoundations.Integers.Cover (thetaCode L) Y) (lie : Y.Lie) :
    ∃ (Y' : Flow) (M' : GaussianFoundations.Integers.Cover (thetaCode L) Y') (Γ : LanglandsGroupTheory.Labels M' (Fld n)) (q : flow Λ →ₜ* flow Γ) (L' : Lin) (_ : GaussianFoundations.World L') (_ : GaussianFoundations.Sheaves L')
      (_ : GaussianFoundations.Places L') (R : Realisation M' L'), Fast.IsRestriction q ∧ Y'.Lie ∧ M.field ≤ M'.field ∧ ∀ 𝓖 𝓗 S, Nonempty (Shtukas 𝓖 𝓗 R Γ S) := by
  obtain ⟨Y', M', Γ, q, res, lie, le⟩ := exists_restriction abs Λ M lie
  obtain ⟨⟨L', _, _, _, R, rich⟩, leg, group⟩ := And.intro (Powers.Bands.exists_realisation_rich M') (group_eq_fixing (n := base n) abs (isTrue_base true) res)
  exact ⟨Y', M', Γ, q, L', _, _, _, R, res, lie, le, fun _ _ _ => (exists_model (n := n) leg group rich lie rank (Q := fun _ _ => .univ) fun _ _ _ => univ_mem).nonempty⟩

variable (n) in
theorem exists_labels : ∃ (L : Lin) (_ : GaussianFoundations.World L) (_ : Arith L) (Z : Flow) (W : GaussianFoundations.Integers.Cover (thetaCode L) Z) (Λ : LanglandsGroupTheory.Labels W (Fld n)) (Fr : _),
    LanglandsGroupTheory.IsAbsolute W ∧ Λ.IsTrue (Fast.ordinary L n) ∧ AreFrobenius Λ Fr ∧ Nonempty (Grand.Setting L n) ∧ Nonempty (Grand.Setting L (base n)) := by
  obtain ⟨L, _, _, h⟩ := Fast.exists_arith_classFields
  obtain ⟨Z, W, abs⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute (thetaCode L)
  obtain ⟨Λ, ord⟩ := Fast.exists_isOrdinary abs (h n)
  exact ⟨L, _, _, Z, W, Λ, _, abs, ord.2, (exists_frobenius Λ).choose_spec, inferInstance, inferInstance⟩

end FormsAsCovers.Cover
