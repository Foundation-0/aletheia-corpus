module

public import AbcConjecture.Foundations.JetTheory.Bands.Opposites
public import AbcConjecture.Foundations.JetTheory.Bands.MonotoneSystem
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames
import AbcConjecture.Foundations.JetTheory.Bands.HalfMember.Positivity
import AbcConjecture.Foundations.JetTheory.Bands.HalfMember.Half
import AbcConjecture.Foundations.JetTheory.Bands.ExtensionChain.Halves
import AbcConjecture.Foundations.JetTheory.Bands.ExtensionChain.Chain

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open Member
namespace BandedDegeneration
variable (σ : BandedDegeneration K p)
def Early (G : Member σ.S.src.a) : Prop := ∃ (γ : BoundedBorelProfile (p := p)) (C : ℝ≥0), σ.Has G γ ∧ MemberLe G (C • σ.X)
theorem early_base : σ.Early σ.X :=
  ⟨.const 1, 1, by simpa only [Member.one_smul] using σ.has_smul 1, by rw [Member.one_smul]; exact MemberLe.refl _⟩
theorem Early.push {σ : BandedDegeneration K p} {G} (h : σ.Early G) {T} (E : Ext σ.S T) : (σ.push E).Early (G.mapH E.i) :=
  let ⟨γ, C, has, le⟩ := h
  ⟨γ, C, has.push E, mapEquivariant_smul E.i C σ.X ▸ le.mapH E.i⟩
theorem Early.dual {σ : BandedDegeneration K p} {G} (h : σ.Early G) : σ.dual.Early G.dual :=
  let ⟨γ, C, has, le⟩ := h
  ⟨γ, C, has.dual, smul_dual C σ.X ▸ le.dual⟩
omit [IsAlgClosed K] in
private theorem Early.compat {σ : BandedDegeneration K p} {G} (h : σ.Early G) : Compat σ.X G :=
  let ⟨_, _, has, _⟩ := h
  has.compat
private theorem exists_fib {l : ℝ≥0} (hl : NoAtom p σ.B.m l) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T) (Φ : Fib (l • σ.X.mapH E.i) 0), Φ.Good E.i ∧
      T.d.fil Φ.bl = (σ.push E).B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0 ∧
      ∀ G, σ.Early G → Φ.KeptBy (G.mapH E.i) 0 := by
  obtain ⟨T, E, Φ, good, lev⟩ := σ.exists_fib_lev hl
  refine ⟨T, E, ?_⟩
  rw [← mapEquivariant_smul]
  exact ⟨Φ, good, lev, fun G ⟨_, _, has, le⟩ => σ.keptBy hl has le E.i Φ good⟩
theorem exists_dual_planeBarycenter {l : ℝ≥0} (hl : NoAtom p σ.B.m l) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.fil u = (σ.push E).B.lev (BoundedBorelProfile.const l).omP (BoundedBorelProfile.const l).omM 0 ∧
      (∀ g, T.src.a.fil (reidx p shE g) u = u) ∧ (σ.X.mapH E.i).KeepsAt 0 u ∧
      (∀ G, σ.Early G → (G.mapH E.i).KeepsAt 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, eStar p 2 v = 0 → FinForm p ψ → ψ v ≠ 0 → Fil.KeepsSub (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ ip (Fil.ind (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, lev, kept⟩ := σ.dual.exists_fib (l := l) (by rwa [BandSystem.dual_m])
  have f_eq : ∀ (G : Member σ.S.src.a) i, (G.dual.mapH E.i).f i = (G.mapH E.undual.i).h i :=
    fun G i => congrArg E.i.fil (G.dual_f i)
  have h_eq : ∀ (G : Member σ.S.src.a) i, (G.dual.mapH E.i).h i = (G.mapH E.undual.i).f i :=
    fun G i => congrArg E.i.fil (G.dual_h i)
  refine ⟨T.res (tau p), E.undual, Φ.bl, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine lev.trans ((box_comm _ _).trans ?_)
    simp only [BandSystem.lev, BandSystem.map_profile_eq_mapH, BandSystem.dual_profile_eq_dual]
    exact congrArg₂ _ (congrArg E.i'.fil (dual_h _ 0)) (congrArg E.i'.fil (dual_f _ 0))
  · exact (congrArg (T.src.a.fil · Φ.bl) (tau_reidx shE g)).trans (Φ.fil_reindex_bl_eq _)
  · have o := FlatFamily.opp_at (σ.X.dual.mapH E.i) 0
    have h := o.keeps_box (Fib.KeptBy.keeps_b Φ (kept _ σ.early_base.dual)).1
      (o.keeps_smul (o.keeps_smul o.keeps_right l) (((p : ℝ≥0) + 1) / 2))
    rw [KeepsAt, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : Compat (l • σ.X.dual.mapH E.i) (G.dual.mapH E.i) := by
      simpa only [Member.one_smul] using ((compat_mapEquivariant_iff E.i).2 hG.dual.compat).smul l 1
    rw [KeepsAt, ← f_eq, ← h_eq]
    exact (Φ.keeps_b_far hc (kept _ hG.dual 2 le_rfl) 0).2.symm
  · have h := OnObject.inner_planeBarycenter_nonneg Φ good (z := Fil.ind A) ?_ fun v hv h₂ => ?_
    · rwa [EquivariantHom.fil, mapFiltration_ind] at h
    · rw [Member.h, smul_H, coneInner_smul_right, mapEquivariant_H, EquivariantHom.fil, EquivariantHom.fil, inner_mapFiltration₂, ← Member.h, dual_h,
        (OnObject.inner_indicator_F_H_eq_zero σ.X hA (e_ne_zero 0) (by simp)).1, mul_zero]
    · rw [smul_F, coneInner_smul_right, mapEquivariant_F, EquivariantHom.fil, EquivariantHom.fil, inner_mapFiltration₂, dual_F, (OnObject.inner_indicator_F_H_eq_zero σ.X hA hv h₂).2,
        mul_zero]
theorem exists_half {l : ℝ≥0} (hl : NoAtom p σ.B.m l) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T) (Q : Half T.src.a),
      (∀ v ≠ 0, T.d.fil (Q.F v) = ((σ.push E).B.prof (BoundedBorelProfile.const l).ceil).F v) ∧
      (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ sR (fun s => Q.F (vecAt s)) ^ 2 ∧
      (∀ G, σ.Early G → Q.KeptBy (G.mapH E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, eStar p 1 v = 0 → FinForm p ψ → ψ v ≠ 0 → Fil.KeepsSub (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ ip (Fil.ind (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := exists_shift shE σ.S
  obtain ⟨T₁, E₁, u, bq, fixed, kX, kG, pos⟩ := (σ.push sh.E).exists_dual_planeBarycenter (l := l) (by rwa [BandSystem.map_m])
  obtain ⟨T₂, E₂, Φ, good, bl, kept⟩ := ((σ.push sh.E).push E₁).exists_fib (l := l)
    (by rwa [BandSystem.map_m, BandSystem.map_m])
  have link : OnObject.Link (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.fil u) := by
    refine ⟨by rwa [BandSystem.map_m, BandSystem.map_m, BandSystem.map_m], bl, ?_, fun g => ?_,
      (keeps_mapFiltration_iff _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ bq).trans ((mapFiltration_box₂ _ _ _ _).trans ?_))
      simp only [BandSystem.lev, BandSystem.map_profile_eq_mapH]
      rfl
    · exact (E₂.i.fil_act _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.exists_half
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).res _)).trans E₃, Q, fun v hv => ?_, star, fun G early => ?_,
    fun A hA => ?_⟩
  · rw [line v hv]
    simp only [BandSystem.map_profile_eq_mapH]
    exact congrArg (fun x => E₃.i'.fil (E₂.i'.fil (E₁.i'.fil x))) ((sh.eqv' _).F hv).symm
  · have early₁ := (early.push sh.E).push E₁
    have h := hG _ (early₁.push E₂).compat (kept _ early₁) ((keeps_mapFiltration_iff _ _).2 (kG _ (early.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.fil (E₂.i.fil (E₁.i.fil x))
    have move (z) : Fil.Keeps (j ((G.mapH sh.E'.i).f 0)) (j ((G.mapH sh.E'.i).h 0)) z =
        Fil.Keeps (j (((G.mapH sh.E.i).res shE).f 0)) (j (((G.mapH sh.E.i).res shE).h 0)) z := by
      rw [(sh.eqv G).1, (sh.eqv G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.keepsSub σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v hv h₂ => OnObject.inner_indicator_F_H_eq_zero (σ.X.mapH sh.E.i) hA₀ (v := v) hv h₂
    have hF : ∀ v ≠ 0, eStar p 2 v = 0 → ip (E₂.i.fil (E₁.i.fil (Fil.ind A₀)))
        ((l • ((σ.X.mapH sh.E.i).mapH E₁.i).mapH E₂.i).F v) = 0 := fun v hv h₂ => by
      rw [smul_F, coneInner_smul_right, mapEquivariant_F, mapEquivariant_F]
      simp only [EquivariantHom.fil, inner_mapFiltration₂]
      rw [(zero v hv h₂).1, mul_zero]
    have hH : ip (E₂.i.fil (E₁.i.fil (Fil.ind A₀))) ((l • ((σ.X.mapH sh.E.i).mapH E₁.i).mapH E₂.i).h 0) = 0 := by
      rw [Member.h, smul_H, coneInner_smul_right, mapEquivariant_H, mapEquivariant_H]
      simp only [EquivariantHom.fil, inner_mapFiltration₂]
      rw [← toForm_e, (zero _ (e_ne_zero 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (e_ne_zero 0) (by simp)) hH (OnObject.pos_H Φ good hH hF zero_ne_one) (OnObject.inner_planeBarycenter_nonneg Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((inner_mapFiltration₂ _ _ _ _).trans (congrArg (ip · u) (mapFiltration_ind _ _ A₀))).symm)
    simp only [EquivariantHom.fil, mapFiltration_ind] at h
    exact h
theorem exists_P {l : ℝ≥0} (hl : NoAtom p σ.B.m l) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T) (P : Member T.src.a), (σ.push E).Has P (BoundedBorelProfile.const l).ceil ∧
      IsUnstablePart (l • σ.X.mapH E.i) P ∧ ∀ G, σ.Early G → Compat (G.mapH E.i) P := by
  set c : BoundedBorelProfile (p := p) := (BoundedBorelProfile.const l).ceil
  obtain ⟨T₁, E₁, R, lineR, -, keptR, -⟩ := σ.dual.exists_half (l := l) (by rwa [BandSystem.dual_m])
  obtain ⟨T, E₂, Q, lineQ, star, keptQ, pos⟩ := (σ.push E₁.undual).exists_half (l := l) (by rwa [BandSystem.map_m])
  obtain ⟨Q', hQ'⟩ := OnObject.exists_half_map R E₂.i.undual
  set τ := σ.push (E₁.undual.trans E₂)
  have prof : τ.B.prof c = ((σ.B.prof c).mapH E₁.undual.i').mapH E₂.i' := (OnObject.over_push σ _).prof c
  have lineQ₀ : T.d.fil (Q.F (e p 0)) = (τ.B.prof c).f 0 := by
    rw [lineQ _ (e_ne_zero 0), prof]
    simp only [BandSystem.map_profile_eq_mapH]
    rfl
  have lineQ' : ∀ i, T.d.fil (Q'.F (e p i)) = (τ.B.prof c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (lineR _ (e_ne_zero i))).trans ?_))
    simp only [prof, BandSystem.map_profile_eq_mapH, BandSystem.dual_profile_eq_dual]
    exact congrArg (fun x => E₂.i'.fil (E₁.i'.fil x)) (dual_f _ i)
  have keptR' : ∀ G, σ.Early G → ∀ i ≤ 1, (G.mapH E₁.undual.i).KeepsAt 0 (R.F (e p i)) := fun G hG i hi => by
    have h := keptR _ hG.dual
    rw [Half.KeptBy, KeepsAt, KeepsAt, f, Member.h, mapEquivariant_F, mapEquivariant_H, ← f, ← Member.h, dual_f, dual_h] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have opp : Fil.Opp (Q.F (e p 0)) (Q'.F (e p 0)) :=
    opp_of_degen T.d.toDegen (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ Fil.Opp lineQ₀ (lineQ' 0)).mpr (τ.B.prof c).opp)
  have orth : ip (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((inner_le_inner_degen T.d.toDegen _ _).trans_eq ?_) ?_
    · exact (congrArg₂ ip lineQ₀ (lineQ' 1)).trans (τ.B.prof c).inner_F_H_eq_zero
    · rw [coneInner_comm, hQ']
      exact OnObject.inner_nonneg_of_mean_zero_of_steps Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ hv hψ h =>
        OnObject.keeps_of_fixed _ (OnObject.half_fixed R) (keptR' _ σ.early_base 1 le_rfl) hv hψ h t
  obtain ⟨P, hF, hH⟩ := exists_of_halves Q Q' opp orth
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [Member.h, hH _ (finForm_eStar i), toVec_eStar]
  have compat : ∀ G, σ.Early G → Compat (G.mapH (E₁.undual.trans E₂).i) P := fun G hG => by
    refine (of_keptBy (fun i => hF _) hh (keptQ _ (hG.push E₁.undual)) ?_).symm
    rw [Half.KeptBy, KeepsAt, KeepsAt, dual_f, dual_h, hQ', hQ']
    exact ⟨((keeps_mapFiltration_iff _ _).2 (keptR' G hG 0 zero_le_one)).symm, ((keeps_mapFiltration_iff _ _).2 (keptR' G hG 1 le_rfl)).symm⟩
  have has : τ.Has P c := ⟨compat _ σ.early_base, by rw [← lineQ₀, f, hF], by rw [← lineQ', hh]⟩
  refine ⟨T, E₁.undual.trans E₂, P, has, OnObject.isP_of_isP_prof (τ.has_smul l) has ?_ ?_ (τ.B.isP_prof_ceil T.tgt.one _), compat⟩
  · simpa only [Member.one_smul] using has.compat.smul l 1
  · refine unstable_of_theta T.src.one ?_
    simpa only [theta, lineStar, f, hF, sR] using star
omit [IsAlgClosed K] in
private theorem Early.over {σ τ : BandedDegeneration K p} {E : Ext σ.S τ.S} (o : OnObject.Over σ τ E) {G} (h : σ.Early G) :
    τ.Early (G.mapH E.i) :=
  let ⟨γ, C, has, le⟩ := h
  ⟨γ, C, o.has has, o.X ▸ mapEquivariant_smul E.i C σ.X ▸ le.mapH E.i⟩
private theorem exists_P_chain (l : ℕ → ℝ≥0) (hl : ∀ n, NoAtom p σ.B.m (l n)) :
    ∃ (s : ℕ → BandedDegeneration K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, Member (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, OnObject.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).Has (P n) (BoundedBorelProfile.const (l n)).ceil ∧
        IsUnstablePart (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).Early G → Compat (G.mapH (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : BandedDegeneration K p // τ.B.m = σ.B.m}) => τ.1.exists_P (τ.2 ▸ hl n)
  let s : ℕ → {τ : BandedDegeneration K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.map_m τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨OnObject.over_push _ _, hP n (s n)⟩⟩
private theorem exists_P_seq (l : ℕ → ℝ≥0) (hl : ∀ n, NoAtom p σ.B.m (l n)) :
    ∃ (Ω : BandedDegeneration K p) (E : Ext σ.S Ω.S) (P : ℕ → Member Ω.S.src.a), OnObject.Over σ Ω E ∧
      (∀ n, Ω.Has (P n) (BoundedBorelProfile.const (l n)).ceil ∧ IsUnstablePart (l n • Ω.X) (P n)) ∧ ∀ m n, Compat (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.exists_P_chain l hl
  obtain ⟨Ω, L, lim, comm⟩ := OnObject.exists_over_chain s E fun n => (h n).1
  have early : ∀ m n, m + 1 ≤ n → ∃ G, (s n).Early G ∧ G.mapH (L n).i = (P m).mapH (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        Member.smul_smul p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have later : ∀ m n, m < n → Compat ((P m).mapH (L (m + 1)).i) ((P n).mapH (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := early m n hn
    rw [← e, ← comm]
    exact (compat_mapEquivariant_iff _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).mapH (L (n + 1)).i, lim 0, fun n => ⟨(lim _).has (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← mapEquivariant_smul]
    exact (h n).2.2.1.carries (s (n + 1)).S.src.one (carries_mapEquivariant _ _) (carries_mapEquivariant _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [later m n hn, compatible_self _, (later n m hn).symm]
theorem exists_ext_nonempty_pSystem : ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T), Nonempty (PSystem (σ.X.mapH E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := OnObject.exists_dense_noAtom (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exists_P_seq l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (OnObject.isP_of_isP_prof (h _).1 (h _).1 (compat _ _) (h _).2.unstable₂ ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.isP_ceil_const_ceil_const Ω.S.tgt.one h₀ h₁ h₂
end BandedDegeneration

end AbcFoundations.JetTheory
