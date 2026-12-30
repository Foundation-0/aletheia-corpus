module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeOfCurves
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace CurveLattice
open ValLat
variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem at_pull (𝔟 : Subbundle₂ M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [Subbundle₂.at, Subbundle₂.at, Subbundle₂.pull_fib _ _ _ (pt_ne_zero _), ← Lev.pt_up, Lev.root_succ]

theorem exists_near_of_le {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ} (h : Near Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, Near Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_rank_degree Λ).2.1.2 hc.1, fun s => (at_pull 𝔠 _).symm ▸ hc.2 s⟩

theorem exists_near_pair (x y : Cv Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, Near Λ x.1 f 𝔞 ε ∧ Near Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨𝔞', ha'⟩ := exists_near_of_le ha (le_max_left f g)
  obtain ⟨𝔟', hb'⟩ := exists_near_of_le hb (le_max_right f g)
  exact ⟨_, 𝔞', 𝔟', ha', hb'⟩

theorem val_at (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.rk := 𝔟.length_fiber_eq_rank (pt_ne_zero _)

theorem val_ev (x : Cv Λ M) (s : OnePoint K) : val (x.1 s) = x.rk := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_val_sub_le _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_val_sub_le _ _).trans (hb.2 OnePoint.infty))
  rw [val_at] at h₁ h₂
  rw [Cv.rk, ← FiniteLengthSystem.val_eq_length, abs_le]
  constructor <;> linarith

theorem isCurve_of_approx {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : Cv Λ M, ∀ s, d1 (g s) (c.1 s) ≤ ε) :
    IsCurvePoint Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [d1_triangle (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem exists_unif_lim (c : ℕ → Cv Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, d1 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : Cv Λ M, ∀ n s, d1 (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => d1 ((c n).1 s) b) atTop (𝓝 0) := fun s => exists_lim _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have near : ∀ n s, d1 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [d1_triangle (b s) ((c m).1 s) ((c n).1 s), d1_comm (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, isCurve_of_approx fun ε hε => ?_⟩, near⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (near n s).trans hn.le⟩

theorem d1_inf_inf_le {L : Type*} [Lattice L] [ValLat L] (a b a' b' : L) :
    d1 (a ⊓ a') (b ⊓ b') ≤ d1 a b + d1 a' b' := by
  linarith [d1_sup_sup_add_d1_inf_inf_le a b a' b', d1_nonneg (a ⊔ a') (b ⊔ b')]

theorem d1_sup_sup_le {L : Type*} [Lattice L] [ValLat L] (a b a' b' : L) :
    d1 (a ⊔ a') (b ⊔ b') ≤ d1 a b + d1 a' b' := by
  linarith [d1_sup_sup_add_d1_inf_inf_le a b a' b', d1_nonneg (a ⊓ a') (b ⊓ b')]

theorem tendsto_root (f : ℕ) : Tendsto (Λ.root f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.up_root f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_val_inf_at {𝔞 𝔟 : Subbundle₂ M} (ha : 𝔞.FinDeg) (hb : 𝔟.FinDeg) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.inf 𝔟).rk) :=
  (Subbundle₂.tendsto_inf ha hb).comp (tendsto_root f)

theorem le_val_inf_of_eventually (x y : Cv Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_near_pair x y (ε := ε / 4) (by positivity)
  have near : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_val_sub_le (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      d1_inf_inf_le (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.inf 𝔟).rk :=
    ge_of_tendsto (tendsto_val_inf_at (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (near t)).2])
  have h₂ : (𝔞.inf 𝔟).rk ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := Subbundle₂.rk_inf_le 𝔞 𝔟 (pt_ne_zero _)
  linarith [(abs_le.1 (near s)).1]

theorem rel_le_of_eventually (x y : Cv Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, val_ev, sub_le_comm] at h ⊢
  exact le_val_inf_of_eventually x y h s

theorem d1_le_of_eventually (x y : Cv Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, d1 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : d1 (x.1 s) (y.1 s) ≤ ε := by
  simp only [d1_eq_add_sub, val_ev] at h ⊢
  linarith [le_val_inf_of_eventually x y (c := (x.rk + y.rk - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem le_of_tendsto_rel {x y : Cv Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    rel_le_of_eventually x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem exists_generic {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : Cv Λ M, ∀ᶠ s in cofinite, d1 (c.1 s) (g s) ≤ ε) :
    ∃ c : Cv Λ M, Tendsto (fun s => d1 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := exists_unif_lim c lim fun m n => d1_le_of_eventually _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [d1_triangle ((c m).1 s) (g s) ((c n).1 s), d1_comm (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (d1_nonneg _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [d1_triangle (b.1 s) ((c n).1 s) (g s), hb n s]

end CurveLattice
end HarderNarasimhan
end AbcFoundations
