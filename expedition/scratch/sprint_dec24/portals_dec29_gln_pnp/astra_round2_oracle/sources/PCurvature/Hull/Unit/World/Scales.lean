import PCurvature.Hull.Unit.World.Copies

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open Maass Maass.HardSubspace₂ GaussianFoundations Filter

def SomeWorld (K : Type) [Field K] [NumberField K] (p : ∀ (L : Lin) [World L], Prop) : Prop :=
  ∃ (L : Lin) (_ : World L) (𝓦 : Wide AnyUnit.scale K L), 𝓦.unit = 1 ∧ (Neutral : Class L).HasSwaps ∧ p L

def WorldFlag (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] (T : Letters ι) (D : ℝ) : Prop :=
  SomeWorld K fun L _ => ∃ y : GaussianFoundations.Flag (L.Sub ι), (∀ t, Neutral (y t)) ∧ IsFar T D y

class HasFlags : Prop where
  out : ∃ c > (0 : ℝ), ∀ Z : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Letters (Bits (2 ^ j) × ι)), T.mass ≤ Z → T.Spans → WorldFlag K T (c * 2 ^ j)

end

section
open Maass Maass.HardSubspace₂
namespace Condition
open Maass.HardSubspace₂.Condition GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Equiv Filter
open GaussianFoundations.Motives.Split (End Size DivHom size_iff exists_ofEnd)
open scoped Nat
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem hasUnits {Γ : TestsBoundedBy.Rules} (mat : Large K →+* Γ.R) (mor : ∀ a : Large K, SizeLe a.1 0 → Γ.mor (mat a) 0)
    (same : ∀ a b : Large K, (∀ᶠ n in atTop, a.1 n = b.1 n) → mat a = mat b) : Γ.HasUnits := fun ι _ _ _ => by
  have ex (n : ℕ) : ∃ E : ι → ι → Matrix (Fin (AnyUnit.N n)) (Fin (AnyUnit.N n)) K, (∀ i j x y, E i j x y = 0 ∨ E i j x y = 1) ∧
      (Fintype.card ι ∣ AnyUnit.N n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0) := by
    by_cases l : Fintype.card ι ∣ AnyUnit.N n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := l
    have e : ι × Fin m ≃ Fin (AnyUnit.N n) := Fintype.equivOfCardEq (by simp [h])
    obtain ⟨f, h⟩ : ∃ f : Matrix ι ι K →+* Matrix (Fin (AnyUnit.N n)) (Fin (AnyUnit.N n)) K,
        ∀ a x y, f a x y = if (e.symm x).2 = (e.symm y).2 then a (e.symm x).1 (e.symm y).1 else 0 :=
      ⟨(Matrix.reindexAlgEquiv K K e).toRingHom.comp ((Matrix.blockDiagonalRingHom ι (Fin m) K).comp (Pi.constRingHom _ _)), fun _ _ _ => rfl⟩
    refine ⟨fun i j => f (.single i j 1), fun i j x y => by simp only [h, Matrix.single_apply]; split_ifs <;> simp,
      fun _ => ⟨by rw [← map_sum, Matrix.sum_single_one, map_one], fun i j k l => ?_⟩⟩
    rw [← map_mul]; split <;> simp [*]
  choose E z h using ex
  let F i j : Large K := ⟨(E · i j), .of_zero_one (z · i j)⟩
  refine ⟨fun i j => mat (F i j), fun i j => ?_, ?_, fun i j k l => ?_⟩
  · exact mor (F i j) fun v c (l : 0 < c) => .of_forall fun n x y =>
      le_trans (by obtain h | h := z n i j x y <;> simp [F, h]) (Real.one_le_exp (by positivity))
  · rw [← map_sum, ← mat.map_one]; exact same _ _ ((AnyUnit.dvd (Fintype.card_pos (α := ι))).mono fun n m => by simpa using (h n m).1)
  · rw [← map_mul, ← mat.map_zero, ← apply_ite]
    exact same _ _ ((AnyUnit.dvd (Fintype.card_pos (α := ι))).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl))

variable {L : Lin} [Ranked L] [Degrees L]
variable {H : Heights K L} {T : Letters ι} {D : ℝ} (C : Copies H T D) {I J : Finset Site}

def exchange : finitary →* ends (Neutral : Class L) where
  toFun σ := ⟨H.act (fun _ => .index σ) * C.θ σ, mul_mem
    (mor_zero.1 (show IsMorphism _ _ by simpa only [LinearMap.map_zero] using H.act_morphism (.index σ.2.choose_spec) (small_index _))) (mor_zero.1 (C.θ_morphism σ))⟩
  map_one' := Subtype.ext (by simp [H.act_one])
  map_mul' σ τ := Subtype.ext <| by
    simp only [Subgroup.coe_mul, map_mul, Ker.index_mul, ← H.mul (.index σ.2.choose_spec) (.index τ.2.choose_spec)]
    exact (C.θ_act σ (.index τ.2.choose_spec)).symm.mul_mul_mul_comm ..

theorem exchange_act (σ : finitary) {k} (h : Good I k) : SemiconjBy (exchange C σ).1 (H.act k) (H.act fun n => (k n).move σ) :=
  .mul_left (H.conj σ.2.choose_spec h) (C.θ_act σ h)

def germ : Germ L where
  gen I := {a | (∃ k, Good I k ∧ H.act k = a) ∨ ∃ σ : finitary, (∀ s ∉ I, σ.1 s = s) ∧ C.θ σ = a}
  mono _ _ l _ := Or.imp (.imp fun _ => .imp_left (·.mono l)) (.imp fun _ => .imp_left fun h s m => h s (mt (@l s) m))
  comm d := by
    rintro (⟨k, h, rfl⟩ | ⟨σ, h, rfl⟩) (⟨l, h', rfl⟩ | ⟨τ, h', rfl⟩)
    exacts [H.comm h h' d, (C.θ_act τ h).symm, C.θ_act σ h', Commute.map (x := σ) (y := τ) (Subtype.ext (Perm.Disjoint.commute fun s =>
      (not_or_of_imp (Finset.disjoint_left.1 d ·)).imp (h s) (h' s))) C.θ]
  mor := by rintro _ _ (⟨k, h, rfl⟩ | ⟨σ, -, rfl⟩); exacts [⟨_, H.act_morphism h (exists_small h.adm).choose_spec⟩, ⟨_, C.θ_morphism σ⟩]
  θ := (exchange C).toHomUnits
  θ_mem h := mul_mem (Subring.subset_closure (.inl ⟨_, .index h, rfl⟩)) (Subring.subset_closure (.inr ⟨_, h, rfl⟩))
  conj σ := by
    rintro (⟨k, h, rfl⟩ | ⟨τ, h, rfl⟩)
    · exact ⟨_, .inl ⟨_, h.move σ, rfl⟩, exchange_act C σ h⟩
    exact ⟨_, .inr ⟨σ * τ * σ⁻¹, fun s m => by simp [h (σ.1.symm s) fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)], rfl⟩,
      SemiconjBy.mul_left (C.θ_act _ (.index σ.2.choose_spec)).symm ((SemiconjBy.conj_mk σ τ).map C.θ)⟩

theorem emb_z (σ s u) : ((germ C).θ σ).emb (C.z s u) = C.z (σ.1 s) u := by
  have k σ s : ((germ C).θ σ).emb (C.z s u) ≤ C.z (σ.1 s) u :=
    (Auto.emb_le _).2 fun x m => (C.const _ u).keeps (.index σ.2.choose_spec) _ (C.θ_z σ s u x m)
  exact eq_of_le_of_rk_le (k σ s) (by simpa using rk_mono (k σ⁻¹ (σ.1 s)))

def start : Start L where
  toGerm := germ C
  κ := ι
  T := T
  B := C.bounded.choose
  z := C.z
  neutral s u := ⟨(C.const s u).bdl, (C.const s u).ht_eq⟩
  scores s := Flag.lawSupportedIn_Icc_iff.2 ((C.bounded.choose_spec s).imp_right fun h _ l => bot_unique (((C.z s).antitone l.le).trans h.le))
  obeys := C.obeys
  semistable s := .of_unit (C.mean s) (C.semistable s)
  orthogonal := C.orthogonal
  lives s u := Germ.lives_iff.2 <| by
    rintro J d _ (⟨k, h, rfl⟩ | ⟨σ, h, rfl⟩) x m
    exacts [(C.const s u).keeps h x m, h s (by simpa using d) ▸ C.θ_z σ s u x m]
  emb_z := emb_z C

include C in
theorem worldFlag [Nonempty ι] : WorldFlag K T D := by
  have site (a : Large K) := Good.kernel (.site AnyUnit.scale base) (Admissible.wide a.2)
  have units : ((germ C).rules 0 0).HasUnits := hasUnits ((H.large base).codRestrict (germ C).ring fun a => (germ C).gen_mem (.inl ⟨_, site a, rfl⟩))
    (fun a h => show IsMorphism (H.act _) _ by simpa only [LinearMap.map_zero] using H.act_morphism (site a) ((among_kernel _ _).small (SizeLe.wide h)))
    fun a b h => Subtype.ext (H.act_congr (site a) (site b) (AnyUnit.le_atTop (h.mono fun n e => by ext; simp only [Chart.kernel, e])))
  obtain ⟨L', w, A, (y : GaussianFoundations.Flag (L'.Sub ι)), neutral, scores, obeys, semi, le⟩ := (start C).exists_model_with_semistable_flag units
  obtain ⟨d, ρ, swaps, o, size, conj⟩ := exists_ends (germ C) A
  have mem {I k} (h : Good I k) : H.act k ∈ (germ C).ring := (germ C).gen_mem (.inl ⟨k, h, rfl⟩)
  obtain ⟨f, e⟩ : ∃ f : AddMonoid.End L.M → End L', ∀ {a} m, f a = ρ ⟨a, m⟩ := ⟨_, fun m => Subtype.val_injective.extend_apply ρ 0 ⟨_, m⟩⟩
  let π : Kernels K (End L') := ⟨fun k => f (H.act k), by rw [H.act_one, e (one_mem _)]; exact ρ.map_one, fun x y h => congrArg f (H.act_congr x y h),
    fun x y => by rw [H.act_add x y, e (mem x), e (mem y), e (add_mem (mem x) (mem y)), ← map_add]; rfl,
    fun x y => by rw [H.act_comp x y, e (mem x), e (mem y), e (mul_mem (mem x) (mem y)), ← map_mul]; rfl⟩
  have z {I k D} (h : Good I k) (s : Small (fun n => .of (k n)) D) : Size (f (H.act k)) (Finsupp.linearCombination ℝ (d.div ∘ H.div) D) := by
    rw [e (mem h), ← Finsupp.apply_linearCombination]; exact size _ _ (H.act_morphism h s)
  refine ⟨L', w, {
    toMatrices := π.matrices (fun h => by simpa only [π, e (mem h)] using o _ _ (.inl ⟨_, h, rfl⟩))
      fun s t h => by simpa only [π, e (mem h), e (mem (h.move _))] using conj s t ⟨_, mem h⟩ ⟨_, mem (h.move _)⟩ (exchange_act C _ h)
    div := d.div ∘ H.div
    div_nonneg v := inf_eq_left.1 (by simpa [H.div_nonneg] using (d.div_inf 0 (H.div v)).symm)
    unit := 1
    unit_pos := one_pos
    divisorDegree_div v := (d.divisorDegree_div _).trans (H.divisorDegree_div v)
    div_inf h := by simp only [Function.comp_apply, ← d.div_inf, H.div_inf h, map_zero]
    bdl_graph R _ h := (z (.kernel R h) (exists_small (Good.kernel R h).adm).choose_spec).bundle_graph₃
    deg_graph R a _ h s := (z (.kernel R h) ((among_kernel R a).small s)).deg_eq.trans (by simp) }, rfl, swaps, y, neutral, ?_, obeys, ?_⟩
  · obtain ⟨a, b⟩ := Flag.lawSupportedIn_Icc_iff.1 scores
    exact ⟨_, top_unique (a.ge.trans (y.antitone (by simp))), b _ (lt_add_one _)⟩
  · have a := (C.norm base).trans le
    have b := Semistable.far (ι := ι) semi
    rw [Nat.card_eq_fintype_card] at b
    exact le_of_mul_le_mul_right (a.trans ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans b)) (by simp [Fintype.card_pos])

instance [HasVolumes] [HasViews] [HasOrthogonal] : HasFlags := ⟨by
  obtain ⟨c, p, h⟩ := HasVolumes.out
  refine ⟨c / 100, by positivity, fun Z => (h Z).mono fun j h K ι _ _ _ _ _ T m s => ?_⟩
  obtain ⟨L, _, _, _, H, ⟨C⟩⟩ := HasOrthogonal.out K _ T (c * 2 ^ j) s (by positivity) fun N q =>
    HasViews.out K _ (T.power N) _ (s.power N) (by positivity) fun A P _ _ Φ v k => h K A P ι Φ v T k m s N q
  exact div_mul_eq_mul_div c 100 _ ▸ worldFlag C⟩

end Condition
end

section
open Maass Maass.HardSubspace₂ GaussianFoundations Equiv
open scoped symmDiff
variable {L : Lin} [Ranked L]

class HasScales : Prop where
  out : ∃ c > (0 : ℝ), ∃ (C : ℝ) (j₀ : ℕ), ∀ (K : Type) [Field K] [NumberField K] (R : Finset Request) (n : ℕ), ∀ ε > (0 : ℝ),
    SomeWorld K fun L _ => Nonempty (NearCube (Neutral : Class L) n C ε) ∧ ∀ r ∈ R, j₀ ≤ r.level → ∃ X : L.Sub _, Neutral X ∧ r.IsSeparatingSubspace c X

end

section
open Maass Maass.HardSubspace₂
namespace Scales
open Maass.HardSubspace₂.Scales GaussianFoundations Set Lin.Sub Filter Letters
variable {L : Lin} [Ranked L] {β ρ : Type} [Finite β] [Finite ρ] {l m : ℝ}
variable [DecidableEq ρ]

theorem _root_.PCurvatureTheory.Hull.AnyWorld.SomeWorld.imp' {K : Type} [Field K] [NumberField K] {p q : ∀ (L : Lin) [World L], Prop} (h : SomeWorld K p)
    (k : ∀ (L : Lin) [World L], (Neutral : Class L).HasSwaps → p L → q L) : SomeWorld K q :=
  let ⟨L, w, W, u, s, h⟩ := h; ⟨L, w, W, u, s, k L s h⟩

theorem exists_far [H : HasFlags] : ∃ c > (0 : ℝ), ∀ (ρ : Type) [Finite ρ] [Nonempty ρ], ∀ᶠ J : ℕ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (g : ρ → ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))), SomeWorld K fun L _ =>
      ∀ r, ∃ y : SubspaceFlag₂ L _, (∀ t, Neutral (y t)) ∧ Bounded y ∧ c * √2 ^ J ≤ whole y ∧ ∀ j, Lowers y (g r j) (j + 3) := by
  classical
  obtain ⟨c, p, H⟩ := H.out
  refine ⟨√c / 2, by positivity, fun ρ _ _ => ?_⟩
  have := Fintype.ofFinite ρ
  filter_upwards [H 4, eventually_le_root (Fintype.card (ρ × ρ) + 2 : ℕ) (c := √c / 4) (by positivity)] with J H big K _ _ g
  obtain ⟨T, sub, span, mass⟩ := exists_spans (Z := 2) <| mass_le_two <| (weight_union ..).trans <|
    (add_le_add (weight_seq (fun j => Matrix.blockDiagonal fun r => .of fun a b => (g r j).row a b) 2)
      (weight_finite (fun r : ρ × ρ => .of fun a b => if b = (a.1, r.2) then if a.2 = r.1 then 1 else 0 else 0) 2)).trans_eq <| by
        rw [sq, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  refine (H K ρ T mass span).imp' fun L _ _ ⟨y, n, f⟩ r => ⟨y.map (fibre r), fun t => Neutral.comap (n t), Bounded.map f.bounded _, ?_, fun j t v m => ?_⟩
  · have k := close_fibre (y := y) (l := (Fintype.card (ρ × ρ) + 2 : ℕ)) (fun r s t v m => by simpa using f.obeys _ (sub (.inr ⟨(r, s), rfl⟩)) t v m) r
    have : whole y ≤ whole _ + _ := (k.map _).measureRootMeanSquare_le_add (k.map _)
    have far : √c * √2 ^ J ≤ whole y := le_of_sq_le_sq (by rw [mul_pow, sq_root, Real.sq_sqrt p.le, ← displacement_eq]; exact f.far) (measureRootMeanSquare_nonneg _)
    rw [whole_spread] at this; linarith [show (0 : ℝ) ≤ J * (Fintype.card (ρ × ρ) + 2 : ℕ) by positivity]
  have := f.obeys _ (sub (.inl ⟨j, rfl⟩)) t _ (mem_fibre.1 m)
  push_cast at this; refine mem_fibre.2 ?_; convert this using 2 with a
  obtain ⟨a, s⟩ := a
  by_cases e : s = r <;> simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply, e, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

end Scales
end

section
open Maass Maass.HardSubspace₂
namespace Scales
open Maass.HardSubspace₂.Scales GaussianFoundations Set Lin.Sub Filter Function
variable {L : Lin} [World L] {M J i a m : ℕ} {c l : ℝ}

theorem exists_long [HasFlags] : ∃ c > (0 : ℝ), ∀ (ρ : Type) [Finite ρ] [Nonempty ρ], ∀ᶠ J : ℕ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (g : ρ → ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))), SomeWorld K fun L _ => ∀ r, ∃ y : SubspaceFlag₂ L _, Long c (g r) y := by
  obtain ⟨c, p, H⟩ := exists_far
  refine ⟨c, p, fun ρ _ _ => (H ρ).mono fun J H K _ _ g => ?_⟩
  choose s h using fun r => exists_interleave fun i => Sum.elim
    (fun a : Bool × Bool => .of fun v u => if u 0 = a.1 then v (update u 0 a.2) else 0) fun b => cond b (g r i) (.pull (· ∘ blockSwap (2 ^ i) (2 ^ i)))
  refine (H K s).imp' fun L _ _ H r => (H r).imp fun y ⟨n, b, f, k⟩ => ?_
  choose j o e using h r
  replace k (i : ℕ) f := e i f ▸ (k (j i f)).mono (m := (i + 1) * 9) (by have := o i f; norm_num at this; linarith [i.cast_nonneg (α := ℝ)])
  exact ⟨n, b, whole_eq y ▸ f, close_of_units fun a b => by simpa [Lowers] using k 0 (.inl (a, b)), fun i => (k i (.inr false)).close, fun i => k i (.inr true)⟩

end Scales
end

section
open Maass Maass.HardSubspace₂
namespace Scales
open Maass.HardSubspace₂.Scales GaussianFoundations Filter

instance hasScales [HasFlags] : HasScales where
  out := by
    obtain ⟨c, p, long⟩ := exists_long
    obtain ⟨c', p', j₀, met⟩ := exists_neutral_met p
    refine ⟨c', p', (218736 / c) ^ 5, j₀, fun K _ _ R n ε e => ?_⟩
    obtain ⟨J, long, ⟨g, cube⟩, big⟩ := ((long (Option R)).and ((exists_cube p n e).and (R.eventually_all.2 fun r _ => eventually_gt_atTop r.level))).exists
    refine (long K (·.elim g fun r => letters r J)).imp' fun L _ s h => ?_
    choose y h using h
    exact ⟨cube L _ (h none), fun r m o => met L r J _ s (h (some ⟨r, m⟩)) o (big r m)⟩

end Scales
end

end PCurvatureTheory.Hull.AnyWorld
