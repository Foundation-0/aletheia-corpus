import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Main
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.SublatticeSaturation
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionLowerBound
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointBound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Laws PP.Sub

namespace TwistedSections

section Graph
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem graph_eq_map (t : Matrix κ ι K) (Λ : M.Sub κ) :
    SectionHeight.graph t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine ext_mem fun x => ?_
  rw [SectionHeight.mem_graph]
  simp only [mem_map, mem_comap, act_fromRows, act_one]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : Host) (q : Nat.Primes) {n : A.X q}

theorem bAt_bot {ι : Type} [Fintype ι] (n : A.X q) : A.B.bAt q (⊥ : A.M.Sub ι) n = 0 := by
  rw [ArithOver.bAt, CurveA.Volume.BarBasics.bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top {ι : Type} [Fintype ι] (hn : (A.pl q).vol n = 0) : A.B.bAt q (⊤ : A.M.Sub ι) n = 0 := by
  have vol : (A.pl q).T.toNormSys.vol n.pt.1 = 0 := hn
  rw [ArithOver.bAt, CurveA.Volume.BarBasics.bar_top, Closed.bSub_top n.pt.2, vol, mul_zero]

theorem bAt_oplus {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.bAt q (S.oplus S' : A.M.Sub (ι ⊕ κ)) n = A.B.bAt q S n + A.B.bAt q S' n := by
  rw [ArithOver.bAt, A.B.bar_oplus, Closed.bSub_oplus (A.B.bar_pure q S).1 (A.B.bar_pure q S').1 n.pt.2]
  rfl

theorem bAt_map_split {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.bAt q (S.map (intCastMatrix₂ A.F t)) n = A.B.bAt q S n := by
  rw [ArithOver.bAt, CurveB.TorsionLower.bar_map_split A q h S, Closed.bSub_map_split h (A.B.bar_pure q S).1 n.pt.2]
  rfl

theorem bAt_of_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.bAt q T n = A.B.bAt q S n := by
  classical
  have act : ∀ x : ι → A.M.W, act A.M.W (bijectionMatrix A.F e) x = fun k => x (e.symm k) :=
    act_pick e.symm _ (fun k => by simp [bijectionMatrix]) fun k i hi => by
      simp only [bijectionMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (intCastMatrix₂ A.F (bijectionMatrix ℤ e)) := by
    rw [intCastMatrix_bijectionMatrix]
    refine ext_mem fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, bAt_map_split A q (bijectionMatrix_symm_mul e)]

theorem bAt_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.bAt q S n = 0 := by
  have eq : S = ⊥ := ext_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, bAt_bot]

theorem bAt_pi {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.bAt q (PP.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.bAt q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.bAt q (PP.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.bAt q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine bAt_of_equiv A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [mem_pi, mem_pi]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (bAt_of_isEmpty A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← bAt_oplus]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine bAt_of_equiv A q e _ (fun x => ?_) n
    rw [mem_pi, mem_oplus, mem_pi, Option.forall]
    rfl

theorem bAt_directSum₂ {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.bAt q (HarderNarasimhan.directSumSub U) n = ∑ j, A.B.bAt q (U j) n := by
  rw [← bAt_pi A q n ι U]
  refine bAt_of_equiv A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [mem_pi, HarderNarasimhan.mem_directSumSub]
  rfl

variable {A q} {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem bAt_lam (hn : (A.pl q).vol n = 0) :
    A.B.bAt q (SectionHeight.lam E.z E.R) n = ∑ v, (A.pl q).b (E.z v) n := by
  rw [SectionHeight.lam, bAt_directSum₂ A q (fun i : SectionHeight.Rows E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [CurveB.PointEvalBound.b_eq_sum q (E.int v) hn,
    CurveB.PointEvalBound.sum_Ioc_eq_sum_range (E.R v) fun a => A.B.bAt q ((E.z v).step a) n, Finset.sum_range]

theorem word_lam : A.B.toLeveledPartitionPartyModel.Word (SectionHeight.lam E.z E.R) := by
  rw [SectionHeight.lam, HarderNarasimhan.directSumSub, ← Finset.inf_univ_eq_iInf]
  exact PP.Word.finsetInf _ fun i _ => ((E.fin i.1).2 _).comap _

theorem sum_b_le (hn : (A.pl q).vol n = 0) {e : ℕ} (he : 2 * E.RR ≤ e) :
    ∑ v, (A.pl q).b (E.z v) n - (A.B.tauAtE q (SectionHeight.gate (SectionHeight.co E.gz E.R e))
      ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))).toReal ≤ A.B.bAt q (E.Gam e) n := by
  classical
  set co := SectionHeight.co E.gz E.R e
  set Λ := SectionHeight.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ SectionHeight.Rows E.R) := (⊤ : A.M.Sub (Fin e)).oplus Λ
  set t := SectionHeight.gate co
  have word : A.B.toLeveledPartitionPartyModel.Word S :=
    PP.Word.oplus (PP.Word.top _) (word_lam E)
  have fin : A.B.tauAtE q t S ≠ ∞ := CurveB.ContactStep.tauAtE_ne_top A q (A.dg.summable t S word)
  have hK : (A.pl q).T.Pure ((A.B.bar q S) ⊓ PP.Sub.comap t ⊥) := by
    rw [← CurveA.Volume.BarBasics.bar_ker]
    exact (A.B.bar_pure q _).1
  have law := Closed.bSub_le_map t (A.B.bar_pure q S).1 hK (A.B.bar_pure q (S.map (intCastMatrix₂ A.F t))).1
    (CurveA.Volume.BarBasics.map_bar_le A q t S) fin n.pt.2
  rw [← CurveA.Volume.BarBasics.bar_ker] at law
  change A.B.bAt q S n ≤ A.B.bAt q _ n + A.B.bAt q (S.map (intCastMatrix₂ A.F t)) n + (A.B.tauAtE q t S).toReal at law
  have img : S.map (intCastMatrix₂ A.F t) = ⊤ := by
    rw [SectionHeight.castM_gate_eq_gate_castM]
    exact SectionHeight.map_gate_top_oplus_eq_top _ _ (SectionHeight.map_co_top E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (SectionHeight.Rows E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : intCastMatrix₂ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (intCastMatrix₂ A.F co) := by
    ext (i | i) j <;> simp [intCastMatrix₂, Matrix.one_apply]
  have ker : S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) ⊥ = (E.Gam e).map (intCastMatrix₂ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [SectionHeight.castM_gate_eq_gate_castM, cast, SectionHeight.Gam_eq E.toData E.cast E.one e]
    exact graph_eq_map _ _
  rw [ker, bAt_map_split A q split, img, bAt_top A q hn, add_zero] at law
  rw [bAt_oplus, bAt_top A q hn, zero_add, bAt_lam E hn] at law
  linarith

end TwistedSections

open TwistedSections in
theorem twistedSections : TwistedSections := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.TwistedHeight q n (E.z v) = -A.D (E.z v) + Real.log q * (A.pl q).b (E.z v) n := fun v => by
    rw [Host.TwistedHeight]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · have hRv : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := CurveA.DegLam.D_eq_sum A (E.z v) (E.int v)
      rw [hRv v] at this
      simpa using this
    have hb : ∀ v, (A.pl q).b (E.z v) n = 0 := fun v => by
      have := CurveB.PointEvalBound.b_eq_sum q (E.int v) hn
      rw [hRv v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [twistedDegree, hR, mul_zero, CurveA.DegLam.deg_of_isEmpty, bAt_of_isEmpty A q]
    simp
  · have gam := CurveA.gamLowerLaw A E (2 * E.RR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := sum_b_le E hn (le_refl (2 * E.RR))
    have hlog := CurveB.SectionDegree.log_two_mul_mul_nonneg E.H E.RR hR
    have hsq : 0 ≤ (E.RR : ℝ) ^ 2 := sq_nonneg _
    have big := mul_nonneg hsq hlog
    have tw := mul_le_mul_of_nonneg_left twist hL
    rw [twistedDegree]
    nlinarith

end AbcNumberFields.DegreeFree.Layer.Bounded
