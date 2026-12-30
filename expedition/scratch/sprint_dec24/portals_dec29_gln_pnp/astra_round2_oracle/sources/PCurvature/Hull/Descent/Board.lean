import PCurvature.Hull.Descent.Defs

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open Finset Function
open scoped Kronecker

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {σ κ γ α : Type} [Fintype σ] [DecidableEq σ]

theorem Board.exists_frame [Nonempty σ] {M : Width τ} (leg : σ → Frame matrices M) (d : Pairwise fun s s' => Disjoint (leg s).sites (leg s').sites) :
    ∃ (Q : Width τ) (G : Frame matrices Q) (e : ∀ i, Fin (Q i) ≃ (σ → Fin (M i))), G.sites = (⋃ s, (leg s).sites) ∧
      ∀ s a, Entries Adm a → (G.act fun i => (onLeg s (a i)).submatrix (e i) (e i)) = (leg s).act a := by
  have key {S : Finset σ} (h : S.Nonempty) : ∃ (Q : Width τ) (G : Frame matrices Q) (p : ∀ i, Fin (Q i) → σ → Fin (M i)), (∀ i, Q i = M i ^ #S) ∧
      G.sites = (⋃ s ∈ S, (leg s).sites) ∧ (∀ i u v, ∏ l ∈ S, (1 : Matrix _ _ Qbar) (p i u l) (p i v l) = (1 : Matrix _ _ Qbar) u v) ∧
      ∀ s ∈ S, ∀ a, Entries Adm a → ∃ b, Entries Adm b ∧ G.act b = (leg s).act a ∧ ∀ i u v, ∏ l ∈ S, (if l = s then a i else 1) (p i u l) (p i v l) = b i u v := by
    induction h using Nonempty.cons_induction with
    | singleton s => exact ⟨M, leg s, fun _ u _ => u, by simp, by simp, by simp, fun l m a h => ⟨a, h, by simp [mem_singleton.1 m]⟩⟩
    | cons t S n _ ih =>
      obtain ⟨Q, G, p, size, sites, one, act⟩ := ih
      have ne {l} (m : l ∈ S) : l ≠ t := ne_of_mem_of_not_mem m n
      obtain ⟨H, union, prod⟩ := (leg t).exists_kronecker G (by simpa [sites] using fun l m => d (ne m).symm)
      let q i u := update (p i (M.split Q i u).2) t (M.split Q i u).1
      have split i u v (a : σ → Matrix _ _ Qbar) : ∏ l ∈ cons t S n, a l (q i u l) (q i v l) =
          a t (M.split Q i u).1 (M.split Q i v).1 * ∏ l ∈ S, a l (p i (M.split Q i u).2 l) (p i (M.split Q i v).2 l) :=
        (prod_cons n).trans (congrArg₂ _ (by simp [q]) (prod_congr rfl fun l m => by simp [q, ne m]))
      refine ⟨_, H, q, fun i => by rw [card_cons, pow_succ', ← size]; rfl, by simp [union, sites], fun i u v => ?_, fun s m a h => ?_⟩
      · rw [split i u v fun _ => 1, one, ← Matrix.kronecker_apply, Matrix.one_kronecker_one]; simp [Matrix.one_apply]
      obtain rfl | m := mem_cons.1 m
      · refine ⟨_, (h.kronecker .one fun _ _ => Adm.mul).submatrix _ _, (prod a _ h .one).trans (by rw [G.act_one, mul_one]), fun i u v => ?_⟩
        rw [split i u v fun l => if l = s then a i else 1, prod_congr rfl fun l m => by rw [ite_eq_right (ne m)], one]; simp
      obtain ⟨b, k, e, eq⟩ := act s m a h
      refine ⟨_, (Entries.one.kronecker k fun _ _ => Adm.mul).submatrix _ _, (prod _ b .one k).trans (by rw [(leg t).act_one, one_mul, e]), fun i u v => ?_⟩
      rw [split i u v fun l => if l = s then a i else 1, eq]; simp [(ne m).symm]
  obtain ⟨Q, G, p, size, sites, one, act⟩ := key univ_nonempty
  refine ⟨Q, G, fun i => .ofBijective (p i) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun u v e => ?_, by simp [size]⟩), by simpa using sites, fun s a h => ?_⟩
  · simpa [e, Matrix.one_apply, eq_comm (a := (1 : Qbar))] using one i u v
  obtain ⟨b, -, e, eq⟩ := act s (mem_univ s) a h
  exact .trans (congrArg _ (funext fun i => Matrix.ext (eq i))) e

@[reducible] def Board.ofLegs [Nonempty σ] {M : Width τ} [M.Linear] (pos : 0 < M.scale) (leg : σ → Frame matrices M)
    (d : Pairwise fun s s' => Disjoint (leg s).sites (leg s').sites) : Board σ :=
  ⟨M, pos, leg, d, _, _, _, fun s _ => (exists_frame leg d).choose_spec.choose_spec.choose_spec.2 s _⟩

variable (σ) in
omit [DecidableEq σ] in
theorem Board.exists_legs (M : Width τ) {S : Set Site} (c : S.Countable) :
    ∃ leg : σ → Frame matrices M, (Pairwise fun s s' => Disjoint (leg s).sites (leg s').sites) ∧ ∀ s, Disjoint S (leg s).sites := by
  obtain ⟨G, -⟩ := Frame.exists_fresh M matrices c
  obtain ⟨g, copies, d⟩ := GaussianFoundations.exists_copies σ Set.countable_empty G.finite.countable c (by simp)
  exact ⟨fun s => G.move (g s), by simpa only [Frame.sites_move] using ⟨copies.pairwise, d⟩⟩

variable (σ) in
theorem Board.exists_of_ratio [Nonempty σ] {M : τ → ℕ} {t : ℝ} (pos : 0 < t) (r : (Width.N τ).Ratio M t) {S : Set Site} (c : S.Countable) :
    ∃ B : Board σ, B.M.scale = t ∧ (∀ᶠ i in τ.𝒰, B.M i = M i) ∧ Disjoint S B.frame.sites ∧ ∀ s, Disjoint S (B.leg s).sites := by
  have big : Tendsto M τ.𝒰 atTop :=
    tendsto_natCast_atTop_iff.1 ((Tendsto.pos_mul_atTop pos r τ.tendsto_cast).congr fun i => div_mul_cancel₀ _ ((Width.N τ).cast_pos i).ne')
  have e := (big.eventually_ge_atTop 1).mono fun _ => max_eq_left
  have s := (Short.of_ratio r).mono (e.mono fun _ => le_of_eq)
  let Q : Width τ := ⟨fun i => max (M i) 1, by simp, s.elim fun C => ((Maass.Scale.Poly.const C).mul .N).mono, tendsto_atTop_mono (by simp) big⟩
  have : Q.Linear := ⟨s⟩
  have scale : Q.scale = t := (Tendsto.congr' (e.mono fun i (e : Q i = _) => by simp [e]) r).limUnder_eq
  obtain ⟨leg, d, off⟩ := exists_legs σ Q c
  obtain ⟨_, G, f, sites, act⟩ := exists_frame leg d
  exact ⟨⟨Q, scale ▸ pos, leg, d, _, G, f, fun s _ => act s _⟩, scale, e, by simpa [sites], off⟩

variable (σ) in
theorem Fits.exists_board [Nonempty σ] {𝒰 : Filter ℕ} {share : γ → ℝ} {M cut} (h : Fits 𝒰 share M cut) {n : τ → ℕ} (lim : Tendsto n τ.𝒰 𝒰) (r : (Width.N τ).Ratio n 1) :
    ∃ B : Board σ, (∀ᶠ i in τ.𝒰, B.M i = M (n i)) ∧ ∀ c, B.M.Ratio (fun i => cut (n i) c) (share c) := by
  obtain ⟨t, pos, scale⟩ := h.scale
  obtain ⟨B, -, e, -⟩ := Board.exists_of_ratio σ (M := fun i => M (n i)) (mul_pos pos one_pos)
    (((scale.comp lim).mul r).congr' ((Tendsto.eventually_ne r one_ne_zero).mono fun _ k => div_mul_div_cancel₀ (div_ne_zero_iff.1 k).1)) Set.countable_empty
  exact ⟨B, e, fun c => ((h.share c).comp lim).congr' (e.mono fun _ e => by simp [e])⟩

theorem Slight.size {𝒰 : Filter ℕ} {k : ℕ → α → 𝓞 F} (h : Slight 𝒰 k) {n : τ → ℕ} (lim : Tendsto n τ.𝒰 𝒰) (r : (Width.N τ).Ratio n 1) (a) :
    matrices.Size 0 fun i => algebraMap F Qbar (k (n i) a) := by
  have : NumberField (algebraMap F Qbar).fieldRange := .of_ringEquiv F _ (algebraMap F Qbar).rangeRestrictFieldEquiv
  have key {c : ℝ} (p : 0 < c) : matrices.Size (c • matrices.infty) fun i => algebraMap F Qbar (k (n i) a) := .of_conj (algebraMap F Qbar).fieldRange <| by
    filter_upwards [lim.eventually (h a _ (half_pos p)), Tendsto.eventually_le_const one_lt_two r] with i h l
    refine ⟨⟨_, rfl⟩, (k _ a).2.map (algebraMap F Qbar).toIntAlgHom, fun φ => ((norm_embedding_le_house _ (φ.comp _)).trans h).trans (Real.exp_le_exp.2 ?_)⟩
    have : (n i : ℝ) ≤ 2 * τ.N i := (div_le_iff₀ ((Width.N τ).cast_pos i)).1 l
    nlinarith
  refine ⟨(key one_pos).adm, fun z m c p => ?_, fun _ => ⟨0, by simp⟩⟩
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (a := c) p (matrices.infty.1 z)
  exact (key pos).le z m c (by simpa [mul_comm] using small)

theorem Board.width_eq (B : Board σ) (i) : B.width i = B.M i ^ Fintype.card σ := by simpa using Fintype.card_congr (B.equiv i)

@[simp] theorem Board.sub_space [Fintype κ] (B : Board σ) : B.frame.sub (B.space κ) = ⊤ :=
  eq_of_le_of_rk_le le_top (by
    rw [B.frame.rk_sub _ (t := Fintype.card κ * 1) (by simpa [← B.width_eq] using B.width.ratio_mul (Fintype.card κ) B.width.ratio_self)]; simp)

end PCurvatureTheory.Hull
