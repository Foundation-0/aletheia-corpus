import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Existence
import GaussianModel.FormsAsCovers.Correspondence.Main

namespace FormsAsCovers.Summit.Main
open Grand FormsAsCovers.Graph FormsAsCovers.Close Filter NumberField
open FormsOfAllRanks.Statement (Eigenform)
open FormsAsCovers.Infinity.True (IsSmoothCusp IsAllowed)

theorem exists_universe (G : Given) {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [large : GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (e : _root_.LanglandsGroupTheory.Equipped L) :
    ∃ U : Universe G, _root_.LanglandsGroupTheory.SameGroup Θ (thetaCode U.L) := by
  obtain ⟨⟨O, copy⟩, _, le, -, _, same⟩ := And.intro (e.exists_origin large.swaps) (_root_.LanglandsGroupTheory.transfer Θ e.hard)
  let _ : Arith O.L := ⟨O.τ, O.W, O.codes.Θ, O.codes.primes_eq, O.separating, O.dvd⟩
  obtain ⟨Z, W, abs⟩ := _root_.LanglandsGroupTheory.CountablyMany.exists_absolute (thetaCode O.L)
  obtain ⟨Λ, ord⟩ := Period.Fast.exists_isOrdinary (n := G.n) abs (_root_.LanglandsGroupTheory.hasClassFields_ground O.codes _)
  obtain ⟨Fr, frob⟩ := exists_frobenius Λ
  have good := G.bad.eventually_cofinite_notMem
  exact ⟨⟨O.L, Z, W, Λ, Fr, abs, ord.2, frob, _, fun _ _ tame =>
    Fibres.eventually_solves abs ord.2 frob (Nat.le_of_succ_le G.rank) tame (good.mono G.form.satake) (good.mono G.ramanujan), rfl⟩, same _ (copy.mono le)⟩

theorem Universe.belongs {G : Given} (U : Universe G) {C : LieCover U.Λ} (real : C.IsStraight) : Belongs (thetaCode U.L) (C.q ∘ U.Fr) :=
  U.frob.belongs.map ⟨C.q, C.onto.surjective, C.restricts.pos, real⟩

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Allowed (f : Eigenform m k) : Prop := ∃ ι : GL (Fin m) ℂ ≃ₜ* GL (Fin m) (mixedEmbedding.mixedSpace k), (∀ v g a b, (ι g a b).2 v = g a b) ∧
  ∃ N ≠ 0, ∃ μ φ, φ ≠ 0 ∧ Grand.Cusp.IsForm f.S f.α φ ∧ IsSmoothCusp ι N μ φ ∧ IsAllowed ι μ φ

theorem gaussian_cases {p : ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), Eigenform m k → Prop} [cyclotomic : IsCyclotomicExtension {4} ℚ k] (f : Eigenform m k) (pos : 0 < m)
    (h : ∀ (n : ℕ) [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [IsTotallyComplex (Fld n)] (i : 𝓞 (Fld n)), i * i = -1 → fdeg n = 2 →
      ∀ f, p (Fld n) (frank n) f) : p k m f := by
  suffices ∀ (n : ℕ) [HasField n], IsCyclotomicExtension {4} ℚ (Fld n) → ∀ f, p (Fld n) (frank n) f from @this _ ⟨k, m, pos, rfl⟩ cyclotomic f
  intro n _ cyclotomic
  have := HasField.neZero n
  have : IsGauss (Fld n) := ⟨.inr cyclotomic⟩
  have := IsGauss.isPrincipal (Fld n)
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) (Fld n) (by simp)
  exact h n _ ((sq _).symm.trans ((IsCyclotomicExtension.zeta_spec 4 ℚ (Fld n)).toInteger_isPrimitiveRoot.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right)
    (IsCyclotomicExtension.Rat.finrank 4 (Fld n))

variable [IsCyclotomicExtension {4} ℚ k] (f : Eigenform m k)

theorem allowed_of_known (known : Tempered.KnownAtInfinity) (rank : 2 ≤ m) : Allowed f := by
  refine gaussian_cases (p := fun _ _ _ m f => 2 ≤ m → Allowed f) f (by omega) (fun n _ _ _ _ _ i hi two f rank => ?_) rank
  obtain ⟨⟨ι, w, e, N, pos, μ, φ, ne, form, smooth⟩, -⟩ := Infinity.True.exists_hypotheses hi two rank (Grand.Cusp.isForm_of_eigenform f) f.cusp.ne_zero
  have coords (v) : ∀ g a b, (ι g a b).2 v = g a b := Subsingleton.elim w v ▸ e
  exact ⟨ι, coords, N, pos, μ, φ, ne, form, smooth, known.isAllowed two coords pos smooth form ne⟩

theorem geometry_of (h : ∀ {G} {U : Universe G}, U.IsUncorrelated → ¬Persists fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) (rank : 3 ≤ m) (allowed : Allowed f) : Geometry f := by
  refine gaussian_cases (p := fun _ _ _ m f => 3 ≤ m → Allowed f → Geometry f) f (by omega) ?_ rank allowed
  rintro n _ _ _ _ complex i hi two f rank ⟨ι, coords, N, pos, μ, φ, ne, form, allowed⟩ L _ _ Θ equipped null
  obtain ⟨B, suits⟩ := Total.exists_suits hi two (coords ⟨Classical.arbitrary _, complex.1 _⟩)
  obtain ⟨U, same⟩ := exists_universe ⟨n, rank, ι, coords, B, suits, φ, ne, f.S, f.α, form,
    fun v good => RamanujanBound.Main.ramanujan _ _ v f.φ _ f.cusp (f.satake v good), ⟨N, Nat.pos_of_ne_zero pos⟩, μ, allowed⟩ Θ equipped
  exact h (U := U) fun C real => (null _ _ same).imp (· (U.belongs real)) (· (U.belongs real))

end FormsAsCovers.Summit.Main
