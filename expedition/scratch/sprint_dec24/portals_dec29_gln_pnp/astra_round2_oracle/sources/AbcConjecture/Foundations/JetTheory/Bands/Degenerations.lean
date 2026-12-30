module

public import AbcConjecture.Foundations.JetTheory.Bands.Ultraproducts
public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations
import AbcConjecture.Foundations.JetTheory.Bands.Ultralimits.Chain
import AbcConjecture.Foundations.JetTheory.Bands.GradedCuts.Ultralimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → FinitaryGL p := (exists_approx ι).choose
structure Shift (ι : ℕ ↪ ℕ) (S T : Stage K (FinitaryGL p)) where
  E : Ext S T
  E' : Ext S (T.res (reidx p ι))
  inner_source : ∀ x y t, (∀ᶠ n in atTop, ip (S.src.a.fil (approx p ι n) x) y = t) → ip (E'.i.fil x) (E.i.fil y) = t
  inner_target : ∀ x y t, (∀ᶠ n in atTop, ip (S.tgt.a.fil (approx p ι n) x) y = t) → ip (E'.i'.fil x) (E.i'.fil y) = t
private theorem approx_vec (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = upV ι v :=
  (exists_approx ι).choose_spec.1 v
private theorem approx_form (ι : ℕ ↪ ℕ) {φ} (h : FinForm p φ) : ∀ᶠ n in atTop, coact (approx p ι n) φ = upF ι φ :=
  (exists_approx ι).choose_spec.2.1 φ h
private theorem approx_conj (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = reidx p ι g := (exists_approx ι).choose_spec.2.2.1 g
theorem exists_shift (ι : ℕ ↪ ℕ) (S : Stage K (FinitaryGL p)) : ∃ T, Nonempty (Shift ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_stageUltrapower (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approx_conj (p := p) ι g)
  obtain ⟨j, hj⟩ := Ultralimits.exists_moved ⟨E.U, E.act⟩ (approx p ι) (reidx p ι) conj
  obtain ⟨j', hj'⟩ := Ultralimits.exists_moved ⟨E.U', E.act'⟩ (approx p ι) (reidx p ι) conj
  have comm : ∀ x, T.d.fil (j.fil x) = j'.fil (S.d.fil x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.d_lim (hj x).1]
    exact congrArg _ (funext fun n => S.d.fil_act _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.i_fil]
    exact tendsto_nhds_unique (E.U.tendsto_inner_ultralimit (fun _ => S.src.one) (hj x).1 (Tight.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.i'_fil]
    exact tendsto_nhds_unique (E.U'.tendsto_inner_ultralimit (fun _ => S.tgt.one) (hj' x).1 (Tight.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section Moved
variable {ι : ℕ ↪ ℕ} {O P : Obj K (FinitaryGL p)} (i : EquivariantHom O.a P.a) (j : EquivariantHom O.a (P.a.comp (reidx p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, ip (O.a.fil (approx p ι n) x) y = t) → ip (j.fil x) (i.fil y) = t)
include h
private theorem moved_eq {x y} (e : ∀ᶠ n in atTop, O.a.fil (approx p ι n) x = y) : j.fil x = i.fil y := by
  have prod := h x y (nrm y ^ 2) (e.mono fun n hn => by rw [hn, coneInner_self])
  obtain ⟨n, hn⟩ := e.exists
  have norm : nrm x = nrm y := hn ▸ (norm_mapFiltration₂ _ _ x).symm
  have sq := dist_sq_eq (j.fil x) (i.fil y)
  rw [prod, EquivariantHom.fil, EquivariantHom.fil, norm_mapFiltration₂, norm_mapFiltration₂, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem moved_eqv (X : Member O.a) : (X.mapH j).Eqv ((X.mapH i).res ι) := by
  constructor
  · refine moved_eq i j h ((approx_vec ι (e p 0)).mono fun n hn => ?_)
    rw [X.F_g _ _ (e_ne_zero 0), hn]
  · refine moved_eq i j h ((approx_form ι (finForm_eStar (p := p) 0)).mono fun n hn => ?_)
    exact (X.H_g _ _ (finForm_eStar 0)).trans (congrArg X.H hn)
end Moved
private theorem inner_act_left_eq_inner_act_inv {M : FiniteLengthSystem.{0} K} (a : Act G M) (g : G) (x y : M.F) :
    ip (a.fil g x) y = ip x (a.fil g⁻¹ y) := by
  conv_lhs => rw [← Act.fil_one (a := a) y, ← mul_inv_cancel g, Act.fil_mul]
  exact inner_mapFiltration₂ _ _ _ _
namespace Shift
variable {ι : ℕ ↪ ℕ} {S T : Stage K (FinitaryGL p)} (σ : Shift ι S T)
theorem eqv (X : Member S.src.a) : (X.mapH σ.E'.i).Eqv ((X.mapH σ.E.i).res ι) :=
  moved_eqv σ.E.i σ.E'.i σ.inner_source X
theorem eqv' (X : Member S.tgt.a) : (X.mapH σ.E'.i').Eqv ((X.mapH σ.E.i').res ι) :=
  moved_eqv σ.E.i' σ.E'.i' σ.inner_target X
theorem keepsSub (X : Member S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, eStar p n v = 0 → FinForm p ψ → ψ v ≠ 0 → Fil.KeepsSub (X.F v) (X.H ψ) A) (v ψ)
    (hv : eStar p (ι n) v = 0) (hψ : FinForm p ψ) (h' : ψ v ≠ 0) :
    Fil.KeepsSub ((X.mapH σ.E.i).F v) ((X.mapH σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, ip (S.src.a.fil (approx p ι m) (Fil.ind A)) (X.F v) = 0 ∧
      ip (S.src.a.fil (approx p ι m) (Fil.ind A)) (X.H ψ) = 0 := by
    filter_upwards [approx_form ι (finForm_eStar (p := p) n)] with m hm
    rw [inner_act_left_eq_inner_act_inv, inner_act_left_eq_inner_act_inv, X.F_g _ _ ne, X.H_g _ _ hψ]
    refine X.inner_indicator_eq_zero (.inr (finForm_eStar n)) h ?_ (hψ.coact _) ?_
    · rw [← extendForm_dualBasis, ← hm] at hv
      exact hv
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [Fil.KeepsSub, ← mapFiltration_ind _ (σ.E'.i.lg Unit), Member.mapEquivariant_F, Member.mapEquivariant_H]
  exact (congrArg₂ (· + ·) (σ.inner_source _ _ 0 (zero.mono fun _ e => e.1))
    (σ.inner_source _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end Shift
def EquivariantHom.undual {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} (i : EquivariantHom (a.comp (tau p)) b) :
    EquivariantHom a (b.comp (tau p)) where
  hom := i.hom
  lg := i.lg
  equi g ι _ S := by
    have h := i.equi (tau p g) ι S
    simp only [Act.comp, tau_tau] at h
    exact h
def Ext.undual {S T : Stage K (FinitaryGL p)} (E : Ext (S.res (tau p)) T) : Ext S (T.res (tau p)) :=
  ⟨E.i.undual, E.i'.undual, E.comm⟩
theorem exists_equivariant_grAlong (O : Obj K G) (V : O.M.F) (hV : ∀ g, O.a.fil g V = V) :
    ∃ (O' : Obj K G) (c : EDegen O.a O'.a) (V' : O'.M.F),
      FiniteLengthSystem.IsGrAlong c.toDegen V V' ∧ ∀ g, O'.a.fil g V' = V' := GradedCuts.exists_equivariant_grAlong_of_invariant O V hV
theorem grAlong_opp {M N : FiniteLengthSystem.{0} K} {c : FiniteLengthSystem.Degen M N} {V V'} (h : FiniteLengthSystem.IsGrAlong c V V') {x x' : M.F}
    (ho : Fil.Opp x x') (hk : Fil.Keeps x x' V) : Fil.Opp (c.fil x) (c.fil x') ∧
      Fil.Keeps (c.fil x) (c.fil x') (c.fil V) ∧ Fil.Keeps (c.fil x) (c.fil x') V' := GradedCuts.grAlong_opp h ho hk
theorem exists_inAlong (S : Stage K G) (b b' : S.src.M.F) (h : Fil.Opp (S.d.fil b) (S.d.fil b'))
    (hb : ∀ g, S.src.a.fil g b = b) (hb' : ∀ g, S.src.a.fil g b' = b') :
    ∃ (T : Stage K G) (E : Ext S T) (c : EDegen S.src.a T.src.a), FiniteLengthSystem.IsGrAlong c.toDegen b (E.i.fil b') ∧
      (∀ x, Fil.Keeps b b' x → c.fil x = E.i.fil x) ∧
      ∀ x, ip (S.d.fil x) (S.d.fil b) ≤ ip x b → Fil.Keeps (S.d.fil b) (S.d.fil b') (S.d.fil x) →
        T.d.fil (c.fil x) = E.i'.fil (S.d.fil x) := GradedCuts.exists_inAlong S b b' h hb hb'
theorem exists_chain (O : ℕ → Obj K G) (d : ∀ n, EDegen (O n).a (O (n + 1)).a) :
    ∃ (Ω : Obj K G) (l : ∀ n, EDegen (O n).a Ω.a), (∀ n x, (l (n + 1)).fil ((d n).fil x) = (l n).fil x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).fil (x m) ∧ y (m + 1) = (d m).fil (y m) ∧ ip (x m) (y m) = t) →
        ip ((l n).fil (x n)) ((l n).fil (y n)) = t := Ultralimits.exists_chain O d
theorem exists_ext_chain (S : ℕ → Stage K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : Stage K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  Ultralimits.exists_ext_chain S E

end AbcFoundations.JetTheory
