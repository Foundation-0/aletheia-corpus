module

public import AbcConjecture.Foundations.Heights.PlaceIncrements.SquarefreePlace
import AbcConjecture.Foundations.Places.FiltrationHeights

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations
open HCone

theorem Degree.colInf_le {A : Arith} (d : Degree A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).vol (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (fy : A.Fin' y) (fz : A.Fin' z) (hy : HarderNarasimhan.IsIntegerLabel y ρ) (hz : HarderNarasimhan.IsIntegerLabel z ρ) :
    d.colInf y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := mesh_iff_intLab.2 hy
  have mz := mesh_iff_intLab.2 hz
  have part := (d.summable_col one_pos fy fz my mz).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Arith.col_nonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.col_at one_pos fy fz my mz ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace Heights

def LimitPlaceIndex.primes : LimitPlaceIndex → ℕ → Finset Nat.Primes
  | .fin u, i => Setup.supp (u i)
  | .inf _, _ => ∅
def LimitPlaceIndex.finWt : LimitPlaceIndex → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem LimitPlaceIndex.Disj.disjoint_primes {R : Regime} : ∀ {𝔭 𝔮 : LimitPlaceIndex}, 𝔭.Disj R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.primes i) (𝔮.primes i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (Setup.mem_supp_iff.1 h₁) (Setup.mem_supp_iff.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace Setup
variable {R : Regime} (S : Setup R)

theorem exists_pts : ∀ {𝔭 : LimitPlaceIndex}, 𝔭.IsAdmissiblePlace R → ∀ p : (S.place 𝔭).B, ∃ n : S.Pts,
    (∀ i ℓ, (S.A.pl ℓ).vol (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.Rep y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.primes i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finWt * (𝔭.depth R * (S.place 𝔭).auxiliaryFunction₃ x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finLink h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [LimitPlaceIndex.finWt, one_mul]
    exact S.tendsto_rescale h ((S.finLink h).busemann_pt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => Chain.o, fun _ ℓ => (S.A.pl ℓ).vol_o, fun x y _ => by simp [LimitPlaceIndex.primes, LimitPlaceIndex.finWt]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem nonneg_of_colInf_le (hy : S.Rep y x.1) (hy' : S.Rep y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, HarderNarasimhan.IsIntegerLabel (y i) (c * S.lam i)) (int' : ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.colInf (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendsto_J
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.one_le_scales] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (mesh_iff_intLab.2 (int i))
    (mesh_iff_intLab.2 (int' i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have margin := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem real_le_of_colInf_le {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) {u} (hu : 𝔭 = .inf u) (p : (S.place 𝔭).B)
    (hy : S.Rep y x.1) (hy' : S.Rep y' z.1)
    (int : ∀ i, HarderNarasimhan.IsIntegerLabel (y i) (c * S.lam i)) (int' : ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.colInf (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.place 𝔭).auxiliaryFunction₃ x p + (S.place 𝔭).auxiliaryFunction₃ z p - (S.place 𝔭).auxiliaryFunction₃ (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' he' => ?_
  have ev := (S.tendsto_unscale h hd he).eventually_lt_const he'
  subst hu
  have col := (S.infLink h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.log_pos, S.one_le_scales] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, int' i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_of_real {ι : Type} [Fintype ι] {𝔭 : ι → LimitPlaceIndex} (hd : Pairwise fun a a' => (𝔭 a).Disj R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finWt * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, LimitPlaceIndex.finWt, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').Disj R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [LimitPlaceIndex.finWt, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [LimitPlaceIndex.finWt, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → LimitPlaceIndex} (h : ∀ a, (𝔭 a).IsAdmissiblePlace R)
  (hd : Pairwise fun a a' => (𝔭 a).Disj R (𝔭 a')) (p : ∀ a, (S.place (𝔭 a)).B)
include h hd

theorem col_bdd {a₀ : ℝ≥0} (hx : x ∈ S.bdd a₀) (hz : z ∈ S.bdd a₀) :
    ∑ a, (𝔭 a).depth R * ((S.place _).auxiliaryFunction₃ x (p a) + (S.place _).auxiliaryFunction₃ z (p a) - (S.place _).auxiliaryFunction₃ (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := exists_standard_nat hx hc
  obtain ⟨y', hy', ht', int'⟩ := exists_standard_nat hz hc
  have hw : S.Rep (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n vol lim using fun a => S.exists_pts (h a) (p a)
  have disj : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).primes i) ((𝔭 a').primes i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).disjoint_primes
  have hE := disj.mono fun i hi =>
    S.d.colInf_le hi (fun a => n a i) (fun a => vol a i) (hy.1.fin i) (hy'.1.fin i) (int i) (int' i)
  have he := ((((Adm.tendsto_ht hy.1).1.add (Adm.tendsto_ht hy'.1).1).sub (Adm.tendsto_ht hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_of_real hd _ (nonneg_of_colInf_le hy hy' (Nat.le_add_left _ _) int int' hE he)
    fun a u ha => real_le_of_colInf_le (h a) ha (p a) hy hy' int int' hE he
  linarith [S.D_le_ht hw]

theorem col_all (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.place _).auxiliaryFunction₃ x (p a) + (S.place _).auxiliaryFunction₃ z (p a) - (S.place _).auxiliaryFunction₃ (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.clip A x ⊞ S.clip A z) atTop (𝓝 (x ⊞ z)) :=
    (BoxCone.continuous_box.tendsto (x, z)).comp (f := fun A => (S.clip A x, S.clip A z))
      ((S.tendsto_clip_atTop x).prodMk_nhds (S.tendsto_clip_atTop z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.laws (h a)).tendsto_place_busemann (S.tendsto_clip_atTop x) (tendsto_const_nhds (x := p a))).add
      ((S.laws (h a)).tendsto_place_busemann (S.tendsto_clip_atTop z) (tendsto_const_nhds (x := p a)))).sub
      ((S.laws (h a)).tendsto_place_busemann box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.D_lowerSemicontinuous _ r hr)] with A hA
  linarith [col_bdd h hd p (clip_mem_bounded A x) (clip_mem_bounded A z), S.clip_D_le A x, S.clip_D_le A z]

end Setup
end Heights
end AbcFoundations
