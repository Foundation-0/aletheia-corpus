module

public import AbcConjecture.Foundations.JetTheory.DigitChart.UniformFamilyDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev lowDigits₂ (i : ℕ) (E : σ → NameSampleSpace → ZMod (p ^ n)) : NameSampleSpace → σ → ZMod (p ^ i) := fun ω α => red p i (E α ω)
abbrev highDigits (i : ℕ) (E : σ → NameSampleSpace → ZMod (p ^ n)) : NameSampleSpace → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => dig p a.1.2 (E a.1.1 ω)

structure IsDigitCone (D : Digits W) (E : σ → NameSampleSpace → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : FlatCone 𝒦
  band : ∀ {γ}, IsBoundedBorelProfile p γ → ∀ α, ∀ i < n, D.band γ (dig p i ∘ E α) ∈ 𝒦
  inN : ∀ x ∈ 𝒦, InInvariantPolarCone x
  fix : ∀ x ∈ 𝒦, Fix (fun ω α => E α ω) x
  partitionCondition : ∀ {Δ : Type} (Z : NameSampleSpace → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → dig p i (E α ω) = dig p i (E α ω')) → FZ W Z ∈ 𝒦

namespace IsDigitCone
variable {D : Digits W} {E : σ → NameSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : IsDigitCone D E 𝒦)
include h
omit [Fintype σ] in
theorem red (α : σ) {i : ℕ} (hi : i ≤ n) : FZ W (red p i ∘ E α) ∈ 𝒦 :=
  h.partitionCondition _ (fun β k => β = α ∧ k < i) fun _ _ => (red_eq_iff_digit_eq hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : FZ W (lowDigits₂ i E) ∈ 𝒦 :=
  h.partitionCondition _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (red_eq_iff_digit_eq hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : FZ W (highDigits i E) ∈ 𝒦 :=
  h.partitionCondition _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem xi (α : σ) : ResidueFiltrationSum W n (E α) ∈ 𝒦 := h.flat.finsetBoxSum_mem fun _ hi => h.red α (Finset.mem_range.1 hi).le
theorem xiV : XiV W n E ∈ 𝒦 := h.flat.finsetBoxSum_mem fun α _ => h.xi α
omit [Fintype σ] in
theorem digitSum {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (α : σ) : digitSum D n γ (E α) ∈ 𝒦 :=
  h.flat.finsetBoxSum_mem fun i hi => h.band (hγ i) α i (Finset.mem_range.1 hi)
end IsDigitCone

variable [W.IsDense] [DecidableEq σ] {E L : σ → NameSampleSpace → ZMod (p ^ n)}
theorem exists_digitCone (D : Digits W) (hE : Unif fun ω α => E α ω) : ∃ 𝒦, IsDigitCone D E 𝒦 := by
  classical
  have hd := unif_digits hE
  obtain ⟨𝒦, flat, band, mem, -⟩ := D.flat (E := fun a : σ × Fin n => dig p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => band _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (dig p a.2) (congrFun e a.1), fun Z P hZ => ?_⟩
  rw [variableFiltration_coords hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (hZ ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.finsetBoxSum_mem fun a _ => ?_
  rw [← D.one _ ((unif_pi_iff.1 hd).1 a)]
  exact band _ a (IsBoundedBorelProfile.const 1)

omit [W.IsDense] in
theorem uniform_lowDigits (hE : Unif fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Unif (lowDigits₂ i E) := by
  have := hE.comp (balanced_hom ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact red_eq_cast hi _

theorem residueRay_eq_finsetBox (hE : Unif fun ω α => E α ω) : XiV W n E = finsetBoxSum (Finset.range n) fun i => FZ W (lowDigits₂ i E) := by
  obtain ⟨D⟩ := exists_digits (W := W)
  obtain ⟨𝒦, h⟩ := exists_digitCone D hE
  refine (h.flat.finsetBoxSum_comm fun α _ i hi => h.red α (Finset.mem_range.1 hi).le).trans (finsetBoxSum_congr₃ fun i hi => ?_)
  exact (variableFiltration_coords (e := fun α => red p i ∘ E α) (uniform_lowDigits hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem SameLow.variableFiltration_lowDigits (h : SameLow E L) {i : ℕ} (hi : i ≤ n) : FZ W (lowDigits₂ i L) = FZ W (lowDigits₂ i E) :=
  varFiltration_congr (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem SameLow.xiV (h : SameLow E L) (hE : Unif fun ω α => E α ω) : XiV W n L = XiV W n E := by
  rw [residueRay_eq_finsetBox hE, residueRay_eq_finsetBox (h.unif hE)]
  exact finsetBoxSum_congr₃ fun i hi => h.variableFiltration_lowDigits (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_low_high (hE : Unif fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (lowDigits₂ i E) (highDigits i E) :=
  indep_coords (unif_digits hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (red_eq_iff_digit_eq hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem variableFiltration_lowDigits_highDigits {i : ℕ} (hi : i ≤ n) : FZ W (pair (lowDigits₂ i E) (highDigits i E)) = FZ W fun ω α => E α ω := by
  refine varFiltration_congr (fun ω ω' e => Prod.ext (funext fun α => congrArg (red p i) (congrFun e α))
    (funext fun a => congrArg (dig p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (bijective_digits n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (red_eq_iff_digit_eq hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem cmp_smul {B : Blk} {x xc : W.M.F} (hxc : InInvariantPolarCone xc ∧ B.LivesOnBlock xc) (hx : B.LivesOnBlock x) {ϱ : ℝ≥0}
    (h : x ⊞₂ xc = ϱ • B.top W) : Fil.Opp x (xc ⊞₂ ϱ • B.neg W) ∧ InInvariantPolarCone (xc ⊞₂ ϱ • B.neg W) ∧
      B.LivesOnBlock (xc ⊞₂ ϱ • B.neg W) ∧
      ∀ u, B.LivesOnBlock u → ϱ * ip u (B.top W) ≤ ip u x + ip u xc → Fil.Keeps x (xc ⊞₂ ϱ • B.neg W) u := by
  have opp : ϱ • B.neg W ⊞₂ ϱ • B.top W = 0 := opp_smul ((box_comm _ _).trans B.opp) ϱ
  have par : ∀ u : W.M.F, B.LivesOnBlock u → HCone.Par (ϱ • B.neg W) (ϱ • B.top W) u := fun u hu =>
    (HCone.Par.symm ((B.opp.keeps_iff u).1 (Blk.keeps_on hu))).smul_left ϱ
  have opp' : Fil.Opp x (xc ⊞₂ ϱ • B.neg W) := by
    rw [Fil.Opp, ← HCone.Par.assoc opp (par x hx) (par xc hxc.2), h, box_comm]
    exact opp
  refine ⟨opp', (N'_shift B.opp ⟨B.inN.1, B.on_top.1.onFin⟩ ⟨B.inN.2, B.on_top.2.onFin⟩ hxc.1
    (Blk.keeps_on hxc.2) ϱ).2, (cone_on B).1.box _ hxc.2 _ ((cone_on B).1.smul _ _ B.on_top.2), fun u hu e => ?_⟩
  have h₁ := coneInner_box_superadditive u x xc
  have h₂ : ip u (ϱ • B.neg W) + ip u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [opp'.keeps_iff, HCone.Par.inner_box_of_parallel opp (par xc hxc.2) (par u hu)]
  rw [coneInner_smul_right _ u (B.top W)] at h₁ h₂
  linarith

theorem exists_residueRay_opposite_highDigits (hE : Unif fun ω α => E α ω) {B : Blk} (hB : B.GeneratesBlock fun ω α => E α ω) :
    ∃ Ξ', Fil.Opp (XiV W n E) Ξ' ∧ (InInvariantPolarCone (XiV W n E) ∧ B.LivesOnBlock (XiV W n E)) ∧
      (InInvariantPolarCone Ξ' ∧ B.LivesOnBlock Ξ') ∧ (∀ y, B.Off W y → Fil.Keeps (XiV W n E) Ξ' y) ∧
      ∀ i < n, ∀ y, Fix (fun ω α => dig p i (E α ω)) y → Fil.Keeps (XiV W n E) Ξ' y := by
  obtain ⟨D⟩ := exists_digits (W := W)
  obtain ⟨𝒦, h⟩ := exists_digitCone D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, InInvariantPolarCone x ∧ B.LivesOnBlock x := fun x hx => ⟨h.inN x hx, (h.fix x hx).on hB.ge⟩
  have high : (finsetBoxSum (Finset.range n) fun i => FZ W (highDigits i E)) ∈ 𝒦 := h.flat.finsetBoxSum_mem fun i _ => h.high i
  have sum : XiV W n E ⊞₂ (finsetBoxSum (Finset.range n) fun i => FZ W (highDigits i E)) = (n : ℝ≥0) • B.top W := by
    rw [residueRay_eq_finsetBox hE, ← h.flat.finsetBoxSum_box₂ (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      finsetBoxSum_congr₃ fun i hi => (varFiltration_pair (indep_low_high hE (le i hi))).1.symm.trans (variableFiltration_lowDigits_highDigits (le i hi)),
      finsetBoxSum_const, Finset.card_range, hB.top]
  obtain ⟨opp, inN, on', keeps⟩ := cmp_smul (on _ high) (on _ h.xiV).2 sum
  refine ⟨_, opp, on _ h.xiV, ⟨inN, on'⟩, fun y hy => (N'_keeps opp (on _ h.xiV) ⟨inN, on'⟩ hy).1, fun i hi y hy => ?_⟩
  refine keeps y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have each : ∀ k ∈ Finset.range n, ip y (B.top W) = ip y (FZ W (lowDigits₂ k E)) + ip y (FZ W (highDigits k E)) := by
    intro k hk
    have ind := indep_low_high hE (le k hk)
    rw [hB.top, ← variableFiltration_lowDigits_highDigits (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := inner_FZ_pair_of_indep ind (hy.mono fun ω ω' e => funext fun α =>
        (red_eq_iff_digit_eq (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := inner_FZ_pair_of_indep ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (varFiltration_congr (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [residueRay_eq_finsetBox hE]
  refine le_trans (le_of_eq ?_) (add_le_add (inner_finsetBoxSum y _ _) (inner_finsetBoxSum y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl each]
  simp

end AbcFoundations.JetTheory
