import GaussianModel.Arakelov.Places.DiagonalTransport
import GaussianModel.Varieties.Pascal.GaloisScaleAction

noncomputable section
namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives.Fields Lin.Sub GaussianVarieties.Pascal Filter Topology RankTwoForms.Planes Real Function
open Arakelov.Places (IsNearBoundedHeight smallHeight_zero_iff neutral_step)
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Sheaf (box)

variable {τ : Scale} {L : Lin} [World L] {σ α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {V : L.Div} {δ δ' ε t : ℝ}

theorem rk_red_inf_le (p : PosDiv V) {X Y : L.Sub ι} : IsNearBoundedHeight δ (δ * ddeg V) X → IsNearBoundedHeight δ' (δ' * ddeg V) Y → rk (red V X ⊓ red V Y) ≤ rk (X ⊓ Y) + 2 * (δ + δ')
  | ⟨A, a, d, h⟩, ⟨B, b, e, k⟩ => by
    have : dist A B - distAt V A B ≤ 2 * (δ + δ') := le_of_mul_le_mul_left (by linarith [distAt_liouville p.1 a b]) p.2
    simp only [rk_inf_eq_dist, Spec.rk_eq]
    linarith [distAt_eq p A B, dist_triangle4 X A B Y, dist_triangle4 (red V A) (red V X) (red V Y) (red V B), (red V).dist_le A X, (red V).dist_le Y B,
      dist_comm X A, dist_comm Y B]

theorem distAt_relImage_le (p : PosDiv V) {B B' : L.Sub ι} {K K' : L.Sub (ι ⊕ κ)} (b : IsNearBoundedHeight δ (δ * ddeg V) B) (k : IsNearBoundedHeight δ (δ * ddeg V) K)
    (db : distAt V B B' ≤ δ) (dk : distAt V K K' ≤ δ) (r : rk (B.comap .fst ⊓ K) = rk (B'.comap .fst ⊓ K'))
    (s : rk (B.comap .fst ⊓ K ⊓ ker .snd) = rk (B'.comap .fst ⊓ K' ⊓ ker .snd)) : distAt V (K.relImage B) (K'.relImage B') ≤ 32 * δ := by
  have onto : map (L := L) (.fst : Mat (ι ⊕ κ) ι) ⊤ = ⊤ := top_unique fun x _ => mem_map_fst.2 ⟨0, trivial⟩
  rw [← distAt_comap (f := (.fst : Mat (ι ⊕ κ) ι)) p (by simp [onto]) (by simp [onto])] at db
  replace b := b.comap (.fst : Mat (ι ⊕ κ) ι)
  rw [distAt_eq p] at *; unfold relImage
  generalize B.comap (.fst : Mat (ι ⊕ κ) ι) = A, B'.comap (.fst : Mat (ι ⊕ κ) ι) = A' at *
  have n : Neutral (ker .snd : L.Sub (ι ⊕ κ)) := Class.comap _ (Class.bot _)
  have l₁ := rk_red_inf_le p b k
  have l₂ := rk_red_inf_le (δ := δ + δ) (δ' := 0) p (by simpa only [add_mul] using b.inf k) (by simpa using IsNearBoundedHeight.neutral n)
  rw [red_comap _ (Class.bot _), Lax.map_bot] at l₂
  have le (A K : L.Sub (ι ⊕ κ)) := dist_of_le ((red V).inf_le A K)
  have le' (T : L.Sub (ι ⊕ κ)) := dist_of_le ((red V).map_le T .snd)
  have d := (dist_inf_inf ..).trans (add_le_add db dk)
  simp only [Spec.rk_eq] at le le'
  have near : dist (red V (A ⊓ K)) (red V (A' ⊓ K')) ≤ 12 * δ := by
    linarith [dist_triangle4_right (red V (A ⊓ K)) (red V (A' ⊓ K')) (red V A ⊓ red V K) (red V A' ⊓ red V K'), le A K, le A' K', abs_le.1 ((abs_rk_sub_le ..).trans d)]
  generalize A ⊓ K = T, A' ⊓ K' = T' at *
  replace near := (dist_map_le (.snd : Mat (ι ⊕ κ) κ) ..).trans near
  have a := rk_exact (.snd : Mat (ι ⊕ κ) κ) (red V T); rw [Spec.rk_eq] at a
  linarith [dist_triangle4_left (map .snd (red V T)) (map .snd (red V T')) (red V (T.map .snd)) (red V (T'.map .snd)), le' T, le' T',
    abs_le.1 ((abs_rk_sub_le ..).trans near), rk_exact .snd T, rk_exact .snd T']

variable (W : AllFields τ L) {M : Width τ}

theorem thick_large (C) (pos : 0 < δ) : ∀ᶠ y in thick W, ∀ t, C * exp t ≤ δ * ddeg (depth y t) := by
  refine (eventually_thick W).2 (eventually_mem_nhdsWithin.mono fun h (h0 : 0 < h) => .of_forall fun n => ?_)
  have deg : 0 < Module.finrank ℚ (layer n) := Module.finrank_pos
  have lim : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite)
  filter_upwards [(lim.const_mul_atTop (r := h * δ / Module.finrank ℚ (layer n)) (by positivity)).eventually_ge_atTop C] with p large 𝔭 φ f t
  have := GaussianVarieties.Pascal.log_prime_pos p
  grw [depth, map_smul, smul_eq_mul, large, ← le_divisorDegree_part]; exact le_of_eq (by ring)

theorem lucas_lemma3 (m : Mark) (pos : 0 < δ) : ∀ᶠ y in thick W, ∀ t {M : Width τ} [M.Linear] (F : Frame W M), M.scale = exp t →
    IsNearBoundedHeight δ (δ * ddeg (depth y t)) (step F.toActs m) := by
  obtain ⟨_ | b, s⟩ := m
  · exact (thick_large W 0 pos).mono fun y l t M _ F _ => (IsNearBoundedHeight.neutral (neutral_step F rfl _)).mono pos.le (by simpa using l t)
  refine (thick_large W (clamp s * ddeg (taylorSize W b)) pos).mono fun y l t M _ F e => .mono (smallHeight_zero_iff.2 ⟨Frame.bdl_frame_kernel _, ?_⟩) pos.le (l t)
  rw [← step_clamp_eq_step]
  exact (Frame.ht_kernel_le _ zero_le_one (clamp_mem s).1).trans_eq (by rw [e]; ring)

theorem thick_step (m : Mark) (pos : 0 < δ) : ∀ᶠ y in thick W, ∀ t {M M' : Width τ} [M.Linear] [M'.Linear] (F : Frame W M) (F' : Frame W M'), M.scale = exp t →
    F.Coarser F'.toActs y.2.1 → distAt (depth y t) (step F.toActs (conj y.2.2.2 m)) (step F'.toActs m) ≤ δ := by
  refine (thick_pos W).mp ((eventually_thick W).2 ?_)
  filter_upwards [Ioc_mem_nhdsGT (half_pos pos)] with θ ⟨θ0, small⟩
  refine (eventually_rel m).mono fun n r => r.mono fun p r 𝔭 φ f div t M M' _ _ F F' e c => ?_
  replace r := r 𝔭 φ f 1; specialize div t
  have h := part_localRing W f.mem
  have := GaussianVarieties.Pascal.log_prime_pos p
  have le : depth (θ, p, W.splitting.part n 𝔭, φ) t ≤ (θ * exp t * log p) • W.splitting.div p := fun z => mul_le_mul_of_nonneg_left (h.le z) (by positivity)
  have := fact_infty div.1 le
  have int x (m : x ∈ localRing 𝔭) : Powers (W.Integral (depth (θ, p, W.splitting.part n 𝔭, φ) t)) x := fun _ s =>
    (h.integral (.pow x s) (.of_forall fun _ => pow_mem m _)).of_le_smul div.1 le_rfl
  obtain ⟨_ | b, s⟩ := m <;> obtain ⟨z, l⟩ := clamp_mem s <;> rw [GaussianVarieties.Pascal.conj, ← step_clamp_eq_step F, ← step_clamp_eq_step F']
  · simp [-AllFields.splitting_part, GaussianVarieties.Pascal.step, c.polys_eq z, distAt_self div, pos.le]
  replace r : Raises (localRing 𝔭) p 1 (φ b) b := by simpa [GaussianVarieties.Pascal.conj] using r
  refine le_trans (le_of_eq_of_le ?_ (dist_step_coarser (by simpa using c.mod (depth (θ, p, W.splitting.part n 𝔭, φ) t)) p.2 r int z l θ0.le
    (F'.kills div (AllFields.vanishes_prime_pow p (M.ratio_N (M.ratio_len θ0.le)) div.1 (by rwa [e]))) (𝒜 := F.mod _))) (by linarith)
  exact (distAt_eq div ..).trans (congrArg₂ _ (Frame.red_kernel _ (int _ r.mem) z l (by simp)) (Frame.red_kernel _ (int _ r.1) z l (by simp)))

variable {W}

def leaves (F : σ → Frame W M) (g : GalQ) (a : σ × Mark) : L.Sub Unit := step (F a.1).toActs (conj g a.2)

def Avoid (S : Set Site) (F : σ → Frame W M) : Prop := (Pairwise fun s s' => Disjoint (F s).sites (F s').sites) ∧ ∀ s, Disjoint S (F s).sites

variable [Sheaves L] [Places L] [Integers.Large L] [Finite σ] {S : Set Site}

theorem exists_type (m : α → σ × Mark) {K : L.Sub α} (k : field W K) (o : On S K) : ∃ r, ∀ t g {M : Width τ} [M.Linear] (F : σ → Frame W M), M.scale = exp t →
    Avoid S F → rk (box (leaves F g <| m ·) ⊓ translate W t g K) = r := by
  obtain ⟨j⟩ : Nonempty (σ ↪ Site) := (nonempty_embedding_nat σ).map (·.trans (Infinite.natEmbedding _))
  refine ⟨meet (fun a => j (m a).1) (fun a => lines W (0, (m a).2)) K, fun t g M _ F e d => ?_⟩
  rw [← meet_eq (l := fun a => j (m a).1) (A := (leaves F g <| m ·)) (·.elim S fun k => ⋃ s ∈ j ⁻¹' {k}, (F s).sites) ?_ (fun a => On.mono (GaussianVarieties.Pascal.on_step ..) (by simp)) ((translate W t g).on k o)]
  · refine (dist_le_zero.1 ((Alike.legs (ε := 0) (B := fun a => shifted W t g (0, (m a).2)) (fun i => ?_) _).trans (by simp))).trans ?_
    · obtain _ | ⟨⟨a, rfl⟩⟩ := isEmpty_or_nonempty {a // j (m a).1 = i}
      · exact .of_dist isEmptyElim
      simp only [shifted, lines, zero_add, Alike.along_right]
      convert (alike_line (F (m a).1) e).comp fun b : {b // j (m b).1 = j (m a).1} => conj g (m b).2 using 2 with b
      rw [leaves, j.injective b.2]
    have b : formulas (constants L) (lines W) (box fun a => leg (j (m a).1) (lines W (0, (m a).2))) := box_mem fun _ => formulas_leg _ _
    refine .trans ?_ ((carry W t g).all.rk_eq (Class.inf _ b k))
    rw [(carry W t g).all.map_inf b (Y := base K) k, Carry.all_base _ k]
    simp [meet, box_eq, Class.pi, Carry.all_leg]
  rintro (_ | a) (_ | b) n <;> simp [d.2, fun s => (d.2 s).symm] at n ⊢
  rintro s rfl s' rfl; exact d.1 (by grind)

theorem thick_expr (e : Expr (field W).toClass (fun _ : σ × Mark => Unit) ι) (o : On S e.K) (pos : 0 < ε) : ∀ᶠ y in thick W,
    ∀ t {M M' : Width τ} [M.Linear] [M'.Linear] (F : σ → Frame W M) (F' : σ → Frame W M'), M.scale = exp t → M'.scale = exp (t + log y.2.1) → Avoid S F → Avoid S F' →
      (∀ s, (F s).Coarser (F' s).toActs y.2.1) →
      distAt (depth y t) (e.eval (translate W t y.2.2.2).toPHom (leaves F y.2.2.2)) (e.eval (translate W (t + log y.2.1) 1).toPHom (leaves F' 1)) ≤ ε := by
  have := Fintype.ofFinite e.α
  obtain ⟨ε, rfl⟩ : ∃ δ, ε = 32 * δ := ⟨ε / 32, by ring⟩
  replace pos : 0 < ε := by linarith
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (Nat.card e.α)
  obtain ⟨C, cheap⟩ := exists_bdl_near_translate_ht_le (W := W) e.const pos
  filter_upwards [thick_pos W, thick_translate (W := W) e.const pos, thick_large W C pos, eventually_all.2 fun a => thick_step W (e.g a).2 δ0,
    eventually_all.2 fun a => eventually_conj (lucas_lemma3 W · δ0) (e.g a).2] with y div near large steps low t M M' _ _ F F' s s' d d' c
  have cut {κ : Type} [Finite κ] t g (f : Mat _ κ) {K : L.Sub ((Σ _ : e.α, Unit) ⊕ ι)} (k : field W K) : translate W t g (K ⊓ ker f) = translate W t g K ⊓ ker f := by
    rw [PHom.map_inf _ k (Class.comap _ (Class.bot _)), PHom.map_comap _ _ (Class.bot _), PHom.map_bot]
  have same {K : L.Sub ((Σ _ : e.α, Unit) ⊕ ι)} (k : field W K) (o : On S K) : ∃ r, ∀ t g {M : Width τ} [M.Linear] (F : σ → Frame W M), M.scale = exp t → Avoid S F →
      rk ((sigma fun a => leaves F g (e.g a)).comap .fst ⊓ translate W t g K) = r := by
    obtain ⟨r, h⟩ := exists_type (fun a : Σ _ : e.α, Unit => e.g a.1) ((field W).map (f := .fst) k) (Class.map _ o)
    have z : field W (K ⊓ ker .fst) := Class.inf _ k (Class.comap _ (Class.bot _))
    refine ⟨rk (K ⊓ ker .fst) + r, fun t g M _ F s d => ?_⟩
    rw [← h t g F s d, inf_comm, ← rk_exact .fst, map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono (L := L) (.fst : Mat ((Σ _ : e.α, Unit) ⊕ ι) _) bot_le), ← (translate W t g).rk_eq z, inf_comm (box _)]
    rw [cut _ _ _ k, PHom.map_map _ _ k]
    congr 3; ext; simp [Sigma.forall, Unique.forall_iff]
  refine distAt_relImage_le (div t) ((IsNearBoundedHeight.inter fun a => (low a _ t (F _) s).comap _).mono small.le ?_) (IsNearBoundedHeight.mono (cheap t _) le_rfl (large t)) ?_
    (by simpa using near t 1) ((same e.const o).elim fun _ h => (h _ _ F s d).trans (h _ _ F' s' d').symm) ?_
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small.le (div t).2.le
  · rw [distAt_sigma (div t)]
    exact (Finset.sum_le_sum (g := fun _ => δ) fun a _ => by simpa [leaves] using steps a t _ _ s (c _)).trans (by simpa using small.le)
  obtain ⟨r, h⟩ := same (K := e.K ⊓ ker .snd) (Class.inf _ e.const (Class.comap _ (Class.bot _))) (Class.inf _ o (Class.comap _ (Class.bot _)))
  simpa only [cut _ _ _ e.const, inf_assoc] using (h _ y.2.2.2 F s d).trans (h _ 1 F' s' d').symm

end PCurvatureTheory.Hull.Lucas
