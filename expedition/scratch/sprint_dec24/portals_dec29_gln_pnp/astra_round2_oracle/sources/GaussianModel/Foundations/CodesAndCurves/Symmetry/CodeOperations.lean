import GaussianModel.Foundations.CodesAndCurves.Symmetry.Liouville
import GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Galois Symmetry
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes}
  {θ : Classes D Z} {θ' : Classes D Z'} {A A' : Z → L.Sub ι} {B : Z → L.Sub κ} {K : L.Sub ι} {h ε : ℝ}

namespace Symmetry

theorem window_le_of_most {ℓ} {S T : Set (PrimePlace L)} (e : 0 < ε) (H : ∀ᶠ P in atTop, window D ℓ P S ≤ .ofReal (ε / 2))
    (m : ∀ᶠ x in most D, x ∈ T → x ∈ S) : ∀ᶠ P in atTop, window D ℓ P T ≤ .ofReal ε := by
  filter_upwards [H, ENNReal.tendsto_nhds_zero.1 (most_iff.2 m ℓ) (.ofReal (ε / 2)) (by simpa)] with P a b
  rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono fun x => by simp; tauto).trans ((measure_union_le ..).trans (add_le_add a b))

theorem thickDist_mono (x : PrimePlace L) (X Y : L.Sub ι) (l : h ≤ ε) : thickDist D x h X Y ≤ thickDist D x ε X Y :=
  monotone_locDist _ X Y (mul_le_mul_of_nonneg_right l (mul_nonneg (weight_pos _).le (order_nonneg ..)))

structure Moved (θ : Classes D Z) (i : Z' →ₜ* Z) (θ' : Classes D Z') : Prop where
  pos (u) : Z.pos (i u) = Z'.pos u
  given : θ'.given = θ.given
  length : θ'.length = θ.length
  near : ∀ ε > 0, ∀ᶠ x in most D, x ∈ θ.given → dist (i (θ'.cls x)) (θ.cls x) < ε

theorem Moved.exp {i} (m : Moved θ i θ') (u) : Z.exp (i u) = Z'.exp u := congrArg Real.exp (m.pos u)

theorem Moved.thickDist_le {i} (m : Moved θ i θ') (c : UniformContinuous A) (e : 0 < ε) : ∀ᶠ x in most D, x ∈ θ.given → ∀ h X z u,
    thickDist D x h X (A (z * i (u * (θ'.cls x)⁻¹))) ≤ thickDist D x h X (A (z * i u * (θ.cls x)⁻¹)) + ε := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 c ε e
  filter_upwards [m.near δ d] with x l g h X z u
  refine (locDist_le_add _ _ _ _ X _).trans (add_le_add le_rfl ?_)
  rw [dist_self, zero_add]; exact (H (by simpa [mul_assoc] using l g)).le

end Symmetry

namespace Classes.IsCode

theorem tendsto_loss (c : θ.IsCode A) (p : 0 < h) (k : Neutral K) (z) : Tendsto (fun x : PrimePlace L =>
    locLoss x.2 (h * depth D x) (A z) K + locLoss x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) K) (most D) (𝓝 0) := by
  simpa using (Symmetry.tendsto_loss D p (A z) k.1).add (tendsto_loss_low D c.1 c.cheap p k θ z)

theorem op (c : θ.IsCode A) (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X)
    (k : Neutral K) (l : ∀ v X Y, ∀ a > 0, locDist v a (F X) (F Y) ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K)) :
    θ.IsCode fun z => F (A z) := by
  refine ⟨(LipschitzWith.mk_one d).uniformContinuous.comp c.1, fun ε e => (c.cheap ε e).imp fun C H z =>
    have ⟨X, x, n, t⟩ := H z; ⟨F X, (b X x).1, (d ..).trans n, (b X x).2.trans t⟩, fun ε e => ?_⟩
  obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
  refine ⟨h, p, fun z => window_le_of_most e (H z) ?_⟩
  have p := mul_pos p (Z.exp_pos z)
  filter_upwards [most_depth_pos D, (c.tendsto_loss p k z).eventually_le_const (half_pos e)] with x q s ⟨g, m⟩
  exact ⟨g, by unfold thickDist at *; linarith [l x.2 (A z) (A (z * (θ.cls x)⁻¹)) _ (mul_pos p q)]⟩

protected theorem map (c : θ.IsCode A) (f : Mat ι κ) : θ.IsCode fun z => (A z).map f :=
  c.op _ (dist_map_le f) (fun _ x => ⟨Bdl.map x, ht_map_le f x⟩) (by in_class) fun v X Y _ p => locDist_map_le v X Y p f

protected theorem comap (c : θ.IsCode A) (f : Mat κ ι) : θ.IsCode fun z => (A z).comap f :=
  c.op _ (dist_comap_le f) (fun _ x => ⟨Bdl.comap x, ht_comap_le f x⟩) (by in_class) fun v X Y _ p => locDist_comap_le v X Y p f

protected theorem perm (c : θ.IsCode A) (g) : θ.IsCode fun z => perm g (A z) :=
  c.op (perm g ·) (by simp) (by simp +contextual [ht_perm]) (Class.top _) (by simp [add_nonneg, locLoss_nonneg])

theorem const (k : Neutral K) : θ.IsCode fun _ => K :=
  ⟨uniformContinuous_const, fun ε e => ⟨0, fun _ => ⟨K, k.1, by simp [e.le, k.2]⟩⟩, fun ε e => ⟨1, one_pos, fun z => .of_forall fun P => by
    simp [thickDist, fun v a => ((locDist_le v a K K).trans ((dist_self K).trans_le e.le)).not_gt]⟩⟩

protected theorem prod (c : θ.IsCode A) (c' : θ.IsCode B) : θ.IsCode fun z => (A z).prod (B z) := by
  refine ⟨Metric.uniformContinuous_iff.2 fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 (c.1.prodMk c'.1) _ (half_pos e)
    exact ⟨δ, d, fun z z' l => by have := max_lt_iff.1 (H l); rw [dist_prod]; linarith [this.1, this.2]⟩
  · obtain ⟨C, H⟩ := c.cheap _ (half_pos e)
    obtain ⟨C', H'⟩ := c'.cheap _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, _, _⟩ := H z
    obtain ⟨Y, y, _, _⟩ := H' z
    exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [ht_prod x y]; linarith⟩
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    obtain ⟨h', p', H'⟩ := c'.crosses _ (half_pos e)
    refine ⟨min h h', lt_min p p', fun z => ?_⟩
    filter_upwards [H z, H' z] with P a b
    have s := (measure_union_le ..).trans (add_le_add a b)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at s
    refine s.trans' (measure_mono ?_)
    rintro x ⟨g, m⟩
    have := m.trans_le <| (locDist_prod ..).trans_le <| add_le_add (thickDist_mono (D := D) x _ _ (mul_le_mul_of_nonneg_right (min_le_left h h')
      (Z.exp_pos z).le)) (thickDist_mono (D := D) x _ _ (mul_le_mul_of_nonneg_right (min_le_right h h') (Z.exp_pos z).le))
    simp only [Set.mem_union, Set.mem_ofPred_eq, g, true_and]
    by_contra! n; linarith [n.1, n.2]

protected theorem inf (c : θ.IsCode A) (c' : θ.IsCode A') : θ.IsCode fun z => A z ⊓ A' z := by
  have := (c.prod c').comap (.pair (1 : Mat ι ι) 1)
  convert this using 2; ext; simp

protected theorem pi {A : α → Z → L.Sub ι} (c : ∀ a, θ.IsCode (A a)) : θ.IsCode fun z => pi fun a => A a z := by
  suffices ∀ s : Finset α, θ.IsCode fun z => s.inf fun a => (A a z).comap (.pull (a, ·)) from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact const (Class.top _)
  | cons a s _ ih => simpa only [Finset.inf_cons] using ((c a).comap _).inf ih

theorem of_near (H : ∀ ε > 0, ∃ A', θ.IsCode A' ∧ ∀ z, dist (A z) (A' z) ≤ ε) : θ.IsCode A := by
  refine ⟨Metric.uniformContinuous_iff.2 fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩ <;> obtain ⟨A', c, d⟩ := H (ε / 4) (by positivity)
  · obtain ⟨δ, p, H⟩ := Metric.uniformContinuous_iff.1 c.1 _ (half_pos e)
    exact ⟨δ, p, fun z z' l => by linarith [H l, d z, d z', dist_triangle4_right (A z) (A z') (A' z) (A' z')]⟩
  · refine (c.cheap _ (half_pos e)).imp fun C H z => (H z).imp fun X ⟨x, l, t⟩ => ⟨x, ?_, t⟩
    linarith [d z, dist_triangle_right X (A z) (A' z)]
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    refine ⟨h, p, fun z => window_le_of_most e (H z) (.of_forall fun x ⟨g, m⟩ => ⟨g, ?_⟩)⟩
    unfold thickDist; linarith [m.trans_le (locDist_le_add _ _ _ _ (A' z) (A' (z * (θ.cls x)⁻¹))), d z, d (z * (θ.cls x)⁻¹)]

theorem moved (c : θ.IsCode A) {i} (m : Moved θ i θ') (z) : θ'.IsCode fun u => A (z * i u) := by
  refine ⟨c.1.comp ((uniformContinuous_monoidHom_of_continuous (f := i) i.continuous).const_mul z), fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨C, H⟩ := c.cheap ε e
    exact ⟨C * Z.exp z, fun u => by simpa [m.exp, mul_assoc] using H (z * i u)⟩
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    rw [m.given, m.length]
    refine ⟨h * Z.exp z, mul_pos p (Z.exp_pos z), fun u => window_le_of_most e (H (z * i u)) ?_⟩
    filter_upwards [m.thickDist_le c.1 (half_pos e)] with x l ⟨g, k⟩
    exact ⟨g, by rw [Z.exp_mul, m.exp, ← mul_assoc]; linarith [k.trans_le (l g ..)]⟩

theorem translate (c : θ.IsCode A) (z) : θ.IsCode fun u => A (z * u) :=
  c.moved (i := .id Z) ⟨fun _ => rfl, rfl, rfl, fun ε e => .of_forall fun _ _ => (dist_self _).trans_lt e⟩ z

end Classes.IsCode

def Acts.codes {F : SubField L} (ρ : Acts Z F) (θ : Classes D Z) : SubField L where
  __ := F.toClass.sep (fun X => θ.IsCode fun u => ρ u X) (by simpa using .const (Class.top _))
    (fun X Y x y c c' => by simpa only [(ρ _).map_inf x y] using c.inf c') (fun f X x c => by simpa only [(ρ _).map_map f x] using c.map f)
    fun f X x c => by simpa only [(ρ _).map_comap f x] using c.comap f
  closed ι _ := closure_subset_iff_isClosed.1 fun X h =>
    have x : F X := closure_minimal (fun _ h => h.1) (F.closed ι) h
    ⟨x, .of_near fun ε e =>
      have ⟨Y, ⟨y, c⟩, d⟩ := (Metric.mem_closure_iff (s := {Y | F Y ∧ θ.IsCode fun u => ρ u Y})).1 h ε e
      ⟨_, c, fun u => ((ρ u).dist_eq x y).trans_le d.le⟩⟩
  perm_mem g X h := ⟨F.perm_mem g h.1, by simpa only [(ρ _).map_perm g h.1] using h.2.perm g⟩

theorem Acts.isCode {I : Type} {A : I → L.Sub ι} {F : SubField L} (ρ : Acts Z F) (h : ∀ z, F (A z) ∧ θ.IsCode fun u => ρ u (A z)) {B : L.Sub κ}
    (b : fieldOf A B) : θ.IsCode fun u => ρ u B :=
  (fieldOf_le (F := ρ.codes θ) |>.2 ⟨fun _ _ X n => ⟨ρ.constants_le n, by simpa only [ρ.const _ n] using .const n⟩, h⟩ b).2

end GaussianFoundations.Integers
