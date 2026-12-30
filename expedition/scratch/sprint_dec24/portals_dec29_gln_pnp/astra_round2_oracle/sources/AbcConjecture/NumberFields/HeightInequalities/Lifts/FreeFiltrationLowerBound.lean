import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace AboveStart
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem rung (h : JetTheory.Par p η l) (L : Levels D η l) (i : Fin n) :
    IsNormalPoint (fun A : NameSampleSpace → ZMod (p ^ n) => loNNReal η l • (L.G (n - i)).up n A) ∧
      ShiftLe (fun A : NameSampleSpace → ZMod (p ^ n) => loNNReal η l • (L.G (n - i)).up n A) fun A => loNNReal η l • FZ W A := by
  obtain ⟨isNormalPoint₂, -, le, -⟩ := Good.read_up h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, isNormalPoint₂.eqv g E hE], fun E hE => (isNormalPoint₂.inN E hE).smul _⟩, le.smul _⟩

theorem ladder_eqv (h : JetTheory.Par p η l) (L : Levels D η l) : Eqv (ladder L n) := fun g E hE => by
  rw [ladder, ladder, renaming_smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun i _ => (rung h L i).1.eqv g _ (((unif_pi_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem ladder_le (h : JetTheory.Par p η l) (L : Levels D η l) : ShiftLe (ladder L n) fun E => loNNReal η l • FZ W E :=
    fun E E' hE => by
  have pairs : Unif fun ω (i : Fin n) => (E ω i, E' ω i) :=
    FiniteVariables.unif_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨unif, ind⟩ := (unif_pi_iff (E := fun i ω => (E ω i, E' ω i))).1 pairs
  have one := fun i => unif_pair_iff.1 (unif i)
  have moved := fun i => LocalPeriod.shift (one i).1 (one i).2.2 (LocalPeriod.funOf_refl (fun ω => E' ω i))
  beta_reduce
  rw [variableFiltration_coords (W := W) (e := fun i ω => E' ω i) (unif_pair_iff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : NameSampleSpace → Fin n → ZMod (p ^ n), (∀ i, Unif (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      FunOf (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      ladder L n A ⊞₂ loNNReal η l • finsetBoxSum Finset.univ (fun i => FZ W fun ω => E' ω i) =
        finsetBoxSum Finset.univ fun i : Fin n => loNNReal η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ loNNReal η l • FZ W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (rung h L i).1.eqv.fix (hA i).1
    have hV := fun i => fix_varFiltration (W := W) (one i).2.1.1
    refine finsetBox_box_ray ind (fun i => ⟨(rung h L i).1.inN _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨inInvariantPolarCone_variableFiltration (one i).2.1.1, (hV i).mono (LocalPeriod.funOf_snd _ _)⟩) (fun i => ?_) _
    exact (N_box_var (hA i).2.1 ((rung h L i).1.inN _ (hA i).1) (hx i) (hV i)).2 (inInvariantPolarCone_variableFiltration (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(moved i).1, (moved i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, LocalPeriod.funOf_fst _ _⟩]
  exact finsetBoxSum_congr₃ fun i _ => shift_box_eq (rung h L i).1.eqv (rung h L i).2 (one i).1 (one i).2.2 id

end AboveStart

theorem aboveStart : AboveStart := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : FunOf (fun ω (i : Fin n) => ch.X i ω) (CoordinateRestriction₂ I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact shift_box_eq (AboveStart.ladder_eqv h L) (AboveStart.ladder_le h L) hE (hind.mono (LocalPeriod.funOf_refl E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end AbcNumberFields.E.LiftsP
