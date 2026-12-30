import GaussianModel.FormsAsCovers.Correspondence.GeometricHypotheses
import GaussianModel.FormsAsCovers.Correspondence.OrthogonalityDichotomy
import GaussianModel.FormsAsCovers.Correspondence.BaseChangeDescent
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.Main
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.RanksOneAndTwo
import GaussianModel.LanglandsGroup.TransferCountabilityGerms
import GaussianModel.Ramanujan.Main

namespace FormsAsCovers.Close
open Filter LanglandsGroupTheory FormsAsCovers.Statement
open GaussianFoundations (Lin World)
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Place ResidueFieldSize IsImaginaryQuadratic)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {F : AutomorphicGLn.Statement.Forms k}

theorem tempered_params (f : Eigenform n k) : Tempered (params f) := f.S.eventually_cofinite_notMem.mono fun v good =>
  Multiset.forall_mem_map_iff.2 fun i _ => RamanujanBound.Main.ramanujan n k v f.φ _ f.cusp (f.satake v good) i

theorem bounded_realPart (f : Eigenform n k) : ∃ B, ∀ v, |realPart f v| ≤ B :=
  ((tempered_params f).bounded (d := n) (by simp [params])).imp fun _ h v => (Complex.abs_re_le_norm _).trans (h v)

theorem IsSimple.congr {α β : Place k → Multiset ℂ} (h : IsSimple Θ α) (e : ∀ᶠ v in cofinite, α v = β v) : IsSimple Θ β :=
  fun _ _ p q k => h p q ((e.and k).mono fun _ e => e.1 ▸ e.2)

theorem isCover_of {f : Eigenform n k} (h : ∀ (L : Lin) [World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), Equipped L →
    Represents Θ (params f) ∧ IsSimple Θ (params f)) : IsCover f := fun L _ _ Θ _ _ e a =>
  ((h L Θ e).1.absolute a).imp_right fun r Λ => exists_irreducible (r Λ) (h L Θ e).2 (by simp [params])

theorem isImaginaryQuadratic [IsCyclotomicExtension {4} ℚ k] : IsImaginaryQuadratic k :=
  ⟨IsCyclotomicExtension.Rat.finrank 4 k, IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) k (by simp)⟩

theorem NearlyConstant.isSmall {b : Place k → ℝ} (h : NearlyConstant Θ b) (u : Uncorrelated Θ b) : IsSmall (b ^ 2) := fun R => by
  obtain ⟨Z, Fr, φ, 𝒰, belongs, c, compact, pos, total, ne, top, h⟩ := h R
  refine ⟨Z, Fr, ⟨1, 1, ⟨1, by simp⟩, by simp⟩, φ, 𝒰, belongs.pos, c, compact, total, ne, top, fun σ l => ?_⟩
  obtain ⟨a, h⟩ := h σ l
  filter_upwards [h, top (((u belongs (continuous_shift c σ) (compact_shift compact σ)).const_mul (2 * a)).eventually_le_const (u := 1 / 12) (by simp))] with x p q
  have := mean_square_le (b := b) belongs.pos (compact_shift (compact_shift compact σ) (Z.real x)) (fun z => pos (z * (Z.real x)⁻¹ * σ⁻¹)) a
  simp only [Weights.far, Fin.sum_univ_one, Pi.one_apply, one_smul, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  linarith

theorem not_persists_of_small {f : Eigenform n k} (h : IsSmall (realPart f ^ 2)) : ¬Persists (realPart f ^ 2) :=
  have ⟨B, le⟩ := bounded_realPart f; h.not_persists (B := B ^ 2) fun v => by grw [Pi.pow_apply, abs_pow, le]

theorem geometry_of_constant {f : Eigenform n k}
    (h : ∀ (L : Lin) [World L] [GaussianFoundations.Integers.Large L], Equipped L → Reaches L fun _ _ Θ => NearlyConstant Θ (realPart f)) : Geometry f :=
  fun L _ _ Θ e u => have ⟨_, _, _, _, same, c⟩ := (h L e).sameGroup e.hard Θ; not_persists_of_small (c.isSmall (u _ _ same).1)

section
variable [IsImaginaryQuadratic k] (K : F.SatisfiesClassicalTheorems) {f : Eigenform n k} (G : 3 ≤ n → Geometry f)
include K G

theorem represents_quadratic [GaussianFoundations.Integers.Large L] (h : Equipped L) (Θ : GaussianFoundations.Integers.Theta L) : Represents Θ (params f) := by
  obtain low | high := le_or_gt n 2
  · exact represents_low h Θ low f
  obtain ⟨σ, e⟩ := exists_form K high.le f
  obtain ⟨B, le⟩ := bounded_realPart f
  have t : Tempered (F.α σ) := (e.and (tempered_params f)).mono fun _ e => e.1 ▸ e.2
  have real : ∀ᶠ v in cofinite, realPart f v = (F.α σ v).sum.re := e.mono fun _ e => e ▸ rfl
  obtain ⟨C, bound⟩ := (tempered_params f).bounded (d := n) (by simp [params])
  by_contra no
  refine G high L Θ h (fun _ _ _ _ same => ⟨?_, ?_⟩) ((persists_square K.1.some t).congr (real.mono fun v e => by simp [e]))
  · exact uncorrelated h K t (fun r => no (r.congr e)) (·.transfer same) le 1 (by simpa only [one_mul] using real)
  · exact uncorrelated h K t (fun r => no (r.congr e)) (·.transfer same) (fun v => (Complex.abs_im_le_norm _).trans (bound v)) (-.I)
      (e.mono fun v e => by simp [e, imagPart, params, List.sum_ofFn])

theorem isCover_quadratic (pos : 1 ≤ n) : IsCover f := isCover_of fun L _ _ Θ h => ⟨represents_quadratic K G h Θ, by
  obtain rfl | two := pos.eq_or_lt
  · intro β γ _ _ e
    obtain ⟨v, a, b, e⟩ := e.exists
    have : 1 = (β v).card + (γ v).card := by simpa [params] using congrArg Multiset.card e
    rw [← Multiset.card_pos] at a b; omega
  obtain ⟨σ, e⟩ := exists_form K two f
  exact (isSimple_form h K ((e.and (tempered_params f)).mono fun _ e => e.1 ▸ e.2)).congr e⟩

end

theorem isCover_rational [IsImaginaryQuadratic k] {Q F} (K : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (complete : Complete Q) (pos : 1 ≤ n) {f : Eigenform n ℚ}
    {l : Multiset (Σ m, Eigenform (m + 1) k)} (e : ∀ p ∉ f.S, ∀ (v : Place k) (j : ℕ), ResidueFieldSize v = ResidueFieldSize p ^ j → l.bind (params ·.2 v) = (params f p).map (· ^ j))
    (G : ∀ g ∈ l, 3 ≤ g.1 + 1 → Geometry g.2) : IsCover f := isCover_of fun L _ _ Θ h => by
  obtain ⟨π, same⟩ := complete n pos f
  refine ⟨represents_of_baseChange h K π (α := fun v => l.bind (params ·.2 v)) ?_ same ?_, (isSimple_rational h K π).congr same⟩
  · clear e
    induction l using Multiset.induction with
    | empty =>
      obtain ⟨Z, N, Λ, -⟩ := h.character (E := k) Θ ⟨1, rfl⟩
      exact ⟨Z, N, Λ, LanglandsGroupTheory.Forms.represents_iff.2 ⟨_, LanglandsGroupTheory.Forms.isSpectrum_zero, .of_forall fun _ _ _ => rfl⟩⟩
    | cons g l ih =>
      rw [Multiset.forall_mem_cons] at G
      simpa only [Multiset.cons_bind] using (represents_quadratic (K.2 k).1 G.1 h Θ).add (ih G.2)
  filter_upwards [(eventually_all_finset f.S).2 fun p _ => (AutomorphicGLn.Input.placesOver k (ResidueFieldSize p).minFac).eventually_cofinite_notMem] with v out p j eq
  refine e p (fun m => out p m (AutomorphicGLn.Input.mem_placesOver.2 ((congrArg Nat.minFac eq).trans (Nat.pow_minFac ?_)))) v j eq
  rintro rfl; simpa [eq] using AutomorphicGLn.Converse.two_le_placeNorm₃ v

instance cyclotomic : @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ DivisionRing.toRatAlgebra := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim ..

theorem cusp_forms_are_covers_of_geometry (G : ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] {n} (f : Eigenform n k), 3 ≤ n → Geometry f) :
    Gaussian ∧ Rational := by
  refine ⟨fun k _ _ _ _ K _ pos f => have := isImaginaryQuadratic (k := k); isCover_quadratic K (G k f) pos, fun Q F K complete change n pos f => ?_⟩
  obtain ⟨l, e⟩ := change n pos f
  have := isImaginaryQuadratic (k := CyclotomicField 4 ℚ)
  exact isCover_rational K complete pos (fun p m v j k => (e p m v j k).2) fun g _ => G _ g.2

theorem distinct_claims (G : ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] {n} (f : Eigenform n k), HasDistinct f → 3 ≤ n → Geometry f) :
    GaussianDistinct ∧ RationalDistinct := by
  refine ⟨fun k _ _ _ _ K _ pos f d => have := isImaginaryQuadratic (k := k); isCover_quadratic K (G k f d) pos, ?_⟩
  rintro Q F K complete change n pos f ⟨p, good, mod, distinct⟩
  obtain ⟨l, e⟩ := change n pos f
  have := isImaginaryQuadratic (k := CyclotomicField 4 ℚ)
  obtain ⟨q, m⟩ := Maass.Legs.exists_mem_primesAbove p
  obtain ⟨v, norm⟩ := exists_split (k := CyclotomicField 4 ℚ) (p := ResidueFieldSize p) (by rw [show ResidueFieldSize p = q from LanglandsGroupTheory.Forms.pnorm_of_mem m]; exact q.2) mod
  obtain ⟨out, eq⟩ := e p good v 1 (by simpa)
  refine isCover_rational K complete pos (fun p m v j k => (e p m v j k).2) fun g m => G _ g.2 ⟨v, out g m, norm ▸ mod, ?_⟩
  exact Multiset.nodup_of_le (Multiset.le_bind (f := (params ·.2 v)) l m) (by rw [eq]; simpa)

end FormsAsCovers.Close
