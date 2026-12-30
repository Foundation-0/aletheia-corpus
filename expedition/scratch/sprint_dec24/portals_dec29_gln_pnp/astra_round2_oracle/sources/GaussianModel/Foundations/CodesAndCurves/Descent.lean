import GaussianModel.Foundations.CodesAndCurves.RichnessConsequences
import GaussianModel.Foundations.CodesAndCurves.Growth.Image
import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Sites.Main
import GaussianModel.Foundations.Classes.Main

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub Equiv Growth
variable {Z : Flow} {L K : Lin} [World L] [World K] {ι : Type} [Finite ι] {P : Class L} {S : Set Site} {V : L.Div}

theorem exists_rates {γ a : ℝ} (p : 0 ≤ γ) (l : γ < a) : ∃ x θ ε : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < ε ∧ 8 * ε ≤ θ ∧
    x ^ (-θ) * (γ + ε + x) ≤ a ∧ 2 * (8 * ε / θ) ^ (θ / 4) ≤ a ^ 2 := by
  obtain ⟨x, x0, x1, hx⟩ := ((eventually_le_nhds one_pos).and (eventually_lt_nhds (sub_pos.2 l))).exists_gt
  have c : Continuous fun θ : ℝ => x ^ (-θ) * (γ + x) := by fun_prop (disch := positivity)
  obtain ⟨θ, θ0, θ1, hθ⟩ := ((eventually_le_nhds one_pos).and ((c.tendsto 0).eventually_lt_const (u := a) (by simp; linarith))).exists_gt
  have c : Continuous fun ε : ℝ => x ^ (-θ) * (γ + ε + x) := by fun_prop
  have c' : Continuous fun ε : ℝ => 2 * (8 * ε / θ) ^ (θ / 4) := by fun_prop (disch := positivity)
  obtain ⟨ε, ε0, ε1, h, h'⟩ := ((eventually_le_nhds (by positivity : 0 < θ / 8)).and (((c.tendsto 0).eventually_le_const (u := a) (by simpa)).and
    ((c'.tendsto 0).eventually_le_const (u := a ^ 2) (by simpa [θ0.ne'] using pow_pos (p.trans_lt l) 2)))).exists_gt
  exact ⟨x, θ, ε, x0, x1, θ0, θ1, ε0, by linarith, h, h'⟩

def Probed (S : Set Site) (P : Class L) (B : L.Sub ι) : Prop := ∀ ε > 0, ∀ T, ∃ (n : ℕ) (V : Fin n → L.Div) (Y : Fin n → L.Sub ι),
  Pairwise (fun i j => V i ⊓ V j = 0) ∧ T < ∑ i, ddeg (V i) ∧ ∀ i, PosDiv (V i) ∧ Neutral (Y i) ∧ P (Y i) ∧ On S (Y i) ∧ distAt (V i) B (Y i) ≤ ε

theorem Probed.exists_equations {B X : L.Sub Unit} (h : Probed S P B) (hP : ∀ g (Y : L.Sub Unit), P Y → P (perm g Y)) (bB : Bdl B) (oB : On S B)
    (nX : Neutral X) (oX : On S X) {g : ℕ → Perm Site} (hg : Pairwise fun k l => Disjoint (g k '' S) (g l '' S)) {a : ℝ} (l : exc X B < a) :
    ∃ C : ℝ, ∀ s : Finset ℕ, ∃ E, P E ∧ exc (s.inf fun k => perm (g k) X) E ≤ C * a ^ s.card ∧
      exc E (s.sup fun k => perm (g k) B) ≤ (a ^ 2) ^ s.card := by
  obtain ⟨x, θ, ε, x0, x1, θ0, θ1, ε0, ε1, h₁, h₂⟩ := exists_rates (exc_nonneg ..) l
  obtain ⟨n, V, Y, d, T, H⟩ := h ε ε0 (ht B / ε)
  choose pV nY pY oY con using H
  have near i : exc X (Y i) ≤ exc X B + ε := by
    have := (redNeutral (V i)).exc_apply_apply nX (nY i)
    simp only [redNeutral_apply] at this
    linarith [excess_triangle₄ (red (V i) X) (red (V i) B) (red (V i) (Y i)), (red (V i)).excess_spec_le X B, excess_le_dist₂ (red (V i) B) (red (V i) (Y i)),
      distAt_eq (pV i) B (Y i), con i]
  have := exc_nonneg X B
  refine ⟨n, fun s => ⟨tensors s (fun i k => perm (g k) (Y i)) ⌈θ * s.card⌉₊, mem_tensors P (fun i k _ => hP _ _ (pY i)) _, ?_, ?_⟩⟩
  · refine (Growth.excess_finsetInf_le_sum₇ ..).trans ((Finset.sum_le_sum (g := fun _ => a ^ s.card) fun i _ => ?_).trans (by simp))
    exact (excess_atLeast_le hg (fun k => On.image oX _) (fun k => On.image (oY i) _) s x0 x1 θ0.le fun k _ => (Emb.excess_hom_eq ..).trans_le (near i)).trans
      (pow_le_pow_left₀ (by positivity) h₁ _)
  · refine (exc_tensors_sup_le_pow hg s (fun k => On.image oB _) (by simpa) (fun i k => On.image (oY i) _) (by simpa) (fun i => (pV i).1) d
      ((div_nonneg (ht_nonneg bB) ε0.le).trans_lt T) θ0 θ1 ε0 ε1 (fun k _ => (ht_perm _ bB).trans_le ((div_le_iff₀' ε0).1 T.le))
      fun k _ => ?_).trans (pow_le_pow_left₀ (by positivity) h₂ _)
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simpa using con i) (pV i).2.le

theorem Probed.excess_image_le_excess {B X : L.Sub Unit} (h : Probed S P B) (hP : ∀ g (Y : L.Sub Unit), P Y → P (perm g Y)) (bB : Bdl B) (oB : On S B)
    (nX : Neutral X) (oX : On S X) (cS : S.Countable) (ψ : Emb L K) (hψ : ∀ g, ψ (perm g X) = perm g (ψ X)) {Q : Class L} (τ : PartialRankEmbedding Q K)
    (hτ : ∀ E R : L.Sub Unit, P E → Q R → ∀ ρ > 0, exc E R ≤ ρ ^ 2 → exc (ψ E) (τ R) ≤ 4 * ρ)
    (qB : ∀ g, Q (perm g B)) {B'} (hB : ∀ g, τ (perm g B) = perm g B') :
    exc (ψ X) B' ≤ exc X B := by
  by_contra! n
  obtain ⟨a, a₁, a₂⟩ := exists_between n
  have a0 := (exc_nonneg ..).trans_lt a₁
  obtain ⟨g, ⟨-, -, hg⟩, -⟩ := exists_copies ℕ Set.countable_empty cS Set.countable_empty (by simp)
  obtain ⟨C, H⟩ := h.exists_equations hP bB oB nX oX hg a₁
  have oX' : On S (ψ X) := (on_iff cS).2 fun g e => by rw [← hψ, On.fixed oX e]
  have oB' : On S B' := (on_iff cS).2 fun g e => by simpa [← hB, On.fixed oB e] using (by simpa using hB 1 : τ B = B')
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C + 4) ((one_lt_div a0).2 a₂)
  obtain ⟨E, pE, h₁, h₂⟩ := H (.range m)
  rw [← ψ.excess_hom_eq, ψ.map_finsetInf] at h₁
  replace h₂ := hτ _ _ pE (Q.finsetSup fun _ _ => qB _) _ (by positivity) (h₂.trans_eq (pow_right_comm ..))
  rw [τ.map_finsetSup fun _ _ => qB _] at h₂
  have e := exc_finset_inf_sup_eq_prod hg (fun k => On.image oX' (g k)) (fun k => On.image oB' (g k)) (.range m)
  simp only [hψ, hB, Emb.excess_hom_eq, Finset.prod_const, Finset.card_range] at h₁ h₂ e
  rw [div_pow, lt_div_iff₀ (by positivity), ← e] at hm
  exact hm.not_ge ((excess_triangle₄ _ (ψ E) _).trans (by linarith))

theorem distAt_pack_le {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) (p : PosDiv V) {X Y : L.Sub ι} (i : Indep X Φ) (j : Indep Y Φ) :
    distAt V (pack Φ X) (pack Φ Y) ≤ distAt V X Y := by
  have e X : pack Φ X = Φ.relImage (X ⊓ (packBase Φ).pow ι) := by rw [← h.packs.pack_inf_base, pack, relImage, inf_comm]
  have m (X : L.Sub ι) : X ⊓ (packBase Φ).pow ι ∈ Set.Icc (Φ.comap .inl) (Φ.map .fst) :=
    ⟨fun x hx => by rw [(h.packs.zero_iff (x := x) (y := 0) (by simpa using hx)).2 rfl]; exact zero_mem _, h.packs.map_fst ▸ inf_le_right⟩
  rw [e, e, distAt_relImage p n (m X) (m Y), distAt_inf_pow p i.base j.base]
  exact mul_le_of_le_one_right (distAt_nonneg p ..) (rk_le_one _)

theorem Probed.pack {B : L.Sub ι} (h : Probed S P B) (oB : On S B) {Φ : L.Sub (ι ⊕ Unit)} (hΦ : IsPacking Φ) (n : Neutral Φ) (p : P Φ)
    (o : On Sᶜ Φ) {T : Set Site} (l : S ⊆ T) (oT : On T Φ) : Probed T P (pack Φ B) := fun ε e t =>
  have ⟨k, V, Y, d, t, H⟩ := h ε e t
  ⟨k, V, fun i => GaussianFoundations.pack Φ (Y i), d, t, fun i => have ⟨v, nY, pY, oY, c⟩ := H i
    ⟨v, Neutral.pack n nY, P.pack p pY, (On T).pack oT (On.mono oY l), (distAt_pack_le hΦ n v (On.indep_compl oB o) (On.indep_compl oY o)).trans c⟩⟩

structure Roomy (P : Class L) : Prop where
  perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : P X → P (perm g X)
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ

abbrev members {n : ℕ} (A : Z → L.Sub Unit) (g : Fin n → Perm Site) (z : Fin n → Z) : L.Sub (Fin n × Unit) := pi fun k => perm (g k) (A (z k))

variable {b : Bounds Z} {A : Z → L.Sub Unit} {A' : Z → K.Sub Unit} {n : ℕ} {ψ : Emb L K}

theorem Rich.probed (h : Rich b P A) (hP : Roomy P) (g : Fin n → Perm Site) (z : Fin n → Z) : Probed (⋃ k, g k '' b.sites) P (members A g z) := by
  intro ε e T
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt e n
  obtain ⟨c, c0, H⟩ := h.exists_congruences η0
  obtain ⟨t, t0, ht⟩ := exists_le_exp z
  obtain ⟨m, hm⟩ := exists_lt_nsmul (mul_pos t0 c0) T
  obtain ⟨V, Y, d, H⟩ := H m
  choose V0 l f H using H
  have p i := (PosDiv.mk (V0 i) (c0.trans_le (l i))).smul t0
  refine ⟨m, fun i => t • V i, fun i => members (Y i) g z, fun i j e => smul_inf_smul t0.le t0.le (d e), hm.trans_le ?_, fun i =>
    ⟨p i, Neutral.pi fun k => by simpa using (f i).neutral _, P.pi fun k => hP.perm _ _ (H i _).1,
      (On _).pi fun k => On.mono (On.image ((f i).on _) _) (Set.subset_iUnion (g · '' b.sites) k), ?_⟩⟩
  · exact le_trans (by simp) (Finset.sum_le_sum (f := fun _ => t * c) fun i _ => by simpa [t0] using l i)
  · rw [distAt_pi_perm (p i)]
    exact (Finset.sum_le_sum fun k _ => (distAt_smul_mono _ _ (V0 i) t0 (ht k)).trans (H i _).2).trans (by simpa using hη.le)

def Equivariant (ψ : Emb L K) : Prop := ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), ψ (perm g X) = perm g (ψ X)

def Twin (ψ : Emb L K) (P : Class L) (A : Z → L.Sub Unit) (A' : Z → K.Sub Unit) : Prop :=
  ∀ (n : ℕ) (g : Fin n → Perm Site) z X, P X → rk (members A' g z ⊓ ψ X) = rk (members A g z ⊓ X)

theorem Twin.rk_le_of_descent (t : Twin ψ P A A') (hψ : Equivariant ψ) {P'} (h : Rich b P' A) (hP : Roomy P) (hP' : Roomy P') (le : P ≤ P')
    (desc : ∀ E R : L.Sub Unit, P' E → P.adjoin (fun p : Perm Site × Z => perm p.1 (A p.2)) R → ∀ ρ > 0, exc E R ≤ ρ ^ 2 →
      ∃ E₀, P E₀ ∧ exc E E₀ + exc E₀ R ≤ 4 * ρ)
    (g : Fin n → Perm Site) (z : Fin n → Z) {X} (nX : Neutral X) : rk (members A g z ⊓ X) ≤ rk (members A' g z ⊓ ψ X) := by
  obtain _ | n := n
  · exact (rk_le_card _).trans (by simp)
  suffices exc (ψ X) (members A' g z) ≤ exc X (members A g z) by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ψ.rk_eq, inf_comm, inf_comm X] at this; linarith
  obtain ⟨τ, hτ, τA⟩ := (SameRanks.of_pi (φ := ψ.toPartialRankEmbedding P) (A := fun p : Perm Site × Z => perm p.1 (A p.2)) (A' := fun p => perm p.1 (A' p.2))
    fun n p => t n (p · |>.1) (p · |>.2)).exists_adjoin
  have l := P.le_adjoin fun p : Perm Site × Z => perm p.1 (A p.2)
  have qA := P.adjoin_self fun p : Perm Site × Z => perm p.1 (A p.2)
  generalize (P.adjoin fun p : Perm Site × Z => perm p.1 (A p.2)) = Q at *
  have cS := Set.countable_iUnion fun k => b.countable.image (g k)
  have oB : On (⋃ k, g k '' b.sites) (members A g z) := (On _).pi fun k => On.mono (On.image (h.on _) _) (Set.subset_iUnion (g · '' b.sites) k)
  obtain ⟨S, cS, sub, oX⟩ := Site.exists_large ((Site.eventually_subset cS).and (eventually_on X))
  obtain ⟨Φ, hΦ, nΦ, pΦ, oΦ⟩ : ∃ Φ : L.Sub (Fin (n + 1) × Unit ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ ∧ On Sᶜ Φ := by
    obtain ⟨Φ, hΦ, nΦ, pΦ⟩ := hP.packing (Fin (n + 1) × Unit)
    obtain ⟨f, o⟩ := exists_on_compl cS Φ
    exact ⟨_, hΦ.perm f, by simpa, hP.perm f _ pΦ, o⟩
  obtain ⟨T, cT, sub', oT⟩ := Site.exists_large ((Site.eventually_subset cS).and (eventually_on Φ))
  have qB f : Q (perm f (members A g z)) := by simpa [perm_mul] using Q.pi fun k => qA (f * g k, z k)
  have τB f : τ (perm f (members A g z)) = perm f (members A' g z) := by
    simp only [Lax.map_pi, ← perm_mul]
    exact (τ.map_pi fun k => qA (f * g k, z k)).trans (by simp only [τA (_, _)])
  have eqn E R (p : P' E) (q : Q R) ρ (r : ρ > 0) (e : exc E R ≤ ρ ^ 2) : exc (ψ E : K.Sub Unit) (τ R) ≤ 4 * ρ := by
    obtain ⟨E₀, p, e⟩ := desc E R p q ρ r e
    rw [← ψ.excess_hom_eq E, ← τ.exc_apply_apply (l p) q, hτ p] at e
    exact (excess_triangle₄ ..).trans e
  have key := ((h.probed hP' g z).pack oB hΦ nΦ (le pΦ) (On.mono oΦ (Set.compl_subset_compl.2 sub)) (sub.trans sub') oT).excess_image_le_excess hP'.perm
    (Bdl.pack nΦ.1 (Bdl.pi fun k => by simpa using h.bdl _)) ((On T).pack oT (On.mono oB (sub.trans sub'))) (Neutral.pack nΦ nX)
    ((On T).pack oT (On.mono oX sub')) cT ψ (hψ · _) τ eqn (fun f => by simpa only [Hom.map_pack] using Q.pack (l (hP.perm f _ pΦ)) (qB f))
    (B' := pack (ψ Φ) (members A' g z)) fun f => by
      have p := hP.perm f _ pΦ
      rw [Hom.map_pack, Hom.map_pack, pack, τ.map_map _ (Q.inf (l p) (Q.comap (qB f))), τ.map_inf (l p) (Q.comap (qB f)), τ.map_comap _ (qB f),
        τB, hτ p, ← hψ]; rfl
  have on {ι : Type} [Finite ι] {S} {X : L.Sub ι} (o : On S X) : On S (ψ X) :=
    have ⟨T, l, c, e⟩ := o; ⟨T, l, c, fun g h => by rw [← hψ, e g h]⟩
  have oB := On.mono oB sub
  have oB' : On S (members A' g z) := (on_iff cS).2 fun f e => by rw [← τB, On.fixed oB e]; simpa only [perm_one] using τB 1
  rwa [Hom.map_pack, (hΦ.hom _).excess_pack_eq_div_card (On.indep_compl (on oX) (on oΦ)) (On.indep_compl oB' (on oΦ)),
    hΦ.excess_pack_eq_div_card (On.indep_compl oX oΦ) (On.indep_compl oB oΦ), div_le_div_iff_of_pos_right (mod_cast Nat.card_pos)] at key

theorem Twin.rk_le (t : Twin ψ P A A') (hψ : Equivariant ψ) (h : Rich b P A) (hP : Roomy P) (g : Fin n → Perm Site) (z : Fin n → Z) {X}
    (nX : Neutral X) : rk (members A g z ⊓ X) ≤ rk (members A' g z ⊓ ψ X) :=
  t.rk_le_of_descent hψ h hP hP le_rfl (fun E R p _ ρ r e => ⟨E, p, by
    rw [excess_self₃]; rcases le_total ρ 1 with l | l <;> nlinarith [excess_le_rk₂ E R, rk_le_one E]⟩) g z nX

end GaussianFoundations.Probe
