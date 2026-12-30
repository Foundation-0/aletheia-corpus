import GaussianModel.AllRanks.ModeratePlaces.FibreLemma
import GaussianModel.AllRanks.ModeratePlaces.Exceptional
import GaussianModel.AllRanks.Heights.FarHeight.Dilation
import GaussianModel.AllRanks.ShtukaLowerBound.Main
import GaussianModel.AllRanks.HodgeSign.Defs
import GaussianModel.AllRanks.Defs.Shtukas

noncomputable section

namespace Grand.Place

open GaussianFoundations Maass Filter Topology MeasureTheory Toric Finset FarHeightComposite
open Lower (cube)
open Chow (of)

theorem edge_pos {E : Type} [AddCommGroup E] {m d : ℕ} (Y : Numbers E m) (dim : m = d + 1) {e : Fin m → E} (pos : 0 < Volume.vol Y (cube e)) (j) :
    0 < Y.num (of (seg (e j)) * of (cube e) ^ d) := by
  subst dim
  have nil (s : Finset _) : (∑ i ∈ s, of (seg (e i))) ^ (#s + 1) = 0 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => exact sum_cons (M := Chow E) _ ▸ (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Chow.of_posPart_sq _) h (by rw [card_cons]; omega)
  have eq : of (cube e) - ∑ i ∈ univ.erase j, of (seg (e i)) = of (seg (e j)) := by simp [cube, Chow.of_sum]
  obtain ⟨w, u, q⟩ := (Under.refl (of_mem_nef (Lower.isPolytope_cube e))).pow_sub (x' := ∑ i ∈ univ.erase j, of (seg (e i)))
    ⟨sum_mem fun _ _ => of_mem_nef (isPolytope_seg _), eq ▸ of_mem_nef (isPolytope_seg _)⟩ d
  rw [eq, pow_eq_zero_of_le (by simp) (nil _), sub_zero] at q
  have l := u.le Y (seg_nonneg (e j))
  rw [← q, mul_smul_comm, map_nsmul, nsmul_eq_mul] at l
  exact pos_of_mul_pos_right (((div_pos_iff_of_pos_right (by positivity)).1 pos).trans_le l) (by positivity)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

theorem eventually_le_gauge (C : ℝ) (i : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ ψ : Exponent n, C * ψ.gauge i ≤ j * ψ.gauge j := by
  filter_upwards [eventually_ge_atTop i, tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with j a b ψ
  exact mul_le_mul b (ψ.val.gauge_mono a) (Test.gauge_nonneg ..) (by simp)

theorem gauge_ratCast_smul (j : ℕ) (t : ℚ) (ψ : Exponent n) : (t • ψ).gauge j ≤ |(t : ℝ)| * ψ.gauge j := (ψ.val.gauge_smul (t : ℝ) j).le

variable [NeZero n] (𝓖 : Setting L n)

def HasChains : Prop := ∀ (S : ModeratePlaces (listed (heights 𝓖.sights)) (hyperfilter ℕ)) (s : Set (Exponent n)), s.Countable →
  ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ ∀ ψ ∈ s, c.val ψ = S.order (𝓖.u ψ) x

def numbers : Numbers (Exponent n) (2 * frank n) := 𝓖.numbers.comap (-.id _)

theorem numbers_act [HasFarUnits (matrices L) n] (two : 2 ≤ frank n) (h : linearGL n) (Δ : Fin (2 * frank n) → Val (Exponent n) → ℝ) (p : ∀ i, IsPolytope (Δ i)) :
    (numbers 𝓖).num (∏ i, of fun G => Δ i (G.comp (DistribSMul.toAddMonoidHom (Exponent n) h.1))) = 𝔸.absDet h.1 ^ frank n * (numbers 𝓖).num (∏ i, of (Δ i)) := by
  simp only [← Chow.map_of _ (p _).toric, ← map_prod, numbers, Numbers.comap_num, ← 𝓖.num_map two h.2, ← AlgHom.comp_apply, ← Chow.map_comp]
  exact congrArg (fun f => 𝓖.numbers.num (Chow.map f _)) (AddMonoidHom.ext (by simp))

theorem hasPowers_numbers (h : Sign.HasPowers 𝓖.numbers) : Sign.HasPowers (numbers 𝓖) := fun s => by
  obtain ⟨E, _, f, g, e, p⟩ := h s
  refine ⟨E, _, -f, -g, by simpa, ?_⟩
  convert p using 5
  refine Numbers.ext (LinearMap.ext fun x => ?_)
  simp only [numbers, Numbers.comap_num, ← AlgHom.comp_apply, ← Chow.map_comp]
  congr 3; ext1; simp

variable {𝓖} (values : HasChains 𝓖)
include values

theorem eventually_hasPlaces {d : ℕ} (dim : 2 * frank n = d + 1) :
    ∀ᶠ j : ℕ in atTop, HasPlaces 𝓖.numbers d (cube 𝓖.edge) (fun ψ => j * ψ.gauge j) fun c : {c : Chain n // c.IsFixed} => -c.1.val := by
  obtain ⟨M, p, h⟩ := hasPlaces_units 𝓖.isUnits 𝓖.stable dim (Lower.isPolytope_cube _) (Lower.cube_nonneg _) (one_pos.trans_eq 𝓖.vol_cube.symm)
    (val := fun c : {c : Chain n // c.IsFixed} => -c.1.val) (by simpa only [AddMonoidHom.neg_apply, neg_inj, HasChains, Subtype.exists, exists_prop] using values)
  have size : ∀ s ∈ heights 𝓖.sights, ∀ᶠ j : ℕ in atTop, ∀ ψ, s.matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) (j * ψ.gauge j / M) := forall_heights.2 fun s m => by
    obtain ⟨i, C, -, w⟩ := s.ρ.size_of_gauge
    exact (eventually_le_gauge (M * C) i).mono fun j l ψ ε e => Nat.hyperfilter_le_atTop <|
      (𝓖.tracks ψ).within m (fun _ => (w _).mono ((le_div_iff₀' p).2 (mul_assoc M .. ▸ l ψ)) le_rfl) ε e
  filter_upwards [(eventually_all_finset _).2 size] with j w
  exact h _ (fun _ => mul_nonneg (by simp) (Test.gauge_nonneg ..)) fun ψ i => w _ (listed_mem i) ψ

theorem seesChains : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → (numbers 𝓖).SeesChains φ := by
  refine (eventually_hasPlaces values (d := 2 * frank n - 1) (by have := fieldRank_pos n; omega)).exists.imp fun j B φ s =>
    (B.sees_chains (s.mul_left _)).imp fun C h ε D Δ p a q l => ?_
  simpa only [numbers, Numbers.comap_num, map_mul, map_prod, Chow.map_of _ a, Chow.map_of _ (q _).toric] using
    h ε _ _ p (a.comp (-.id _)) (fun i => (q i).comp (-.id _)) fun c u s => by simpa using l c.1 u c.2 (by simpa [Chain.HasMajorant] using s)

theorem seesChain {H : FarHeight (matrices L) n} (X : FarChains H) (fixed : ∀ x, (X.chain x).IsFixed) (mem : second H ∈ 𝓖.sights) {i} {χ : Test (Fin n) ℝ} (mass : ∫ x, χ x = 0)
    (edge : (𝓖.edge i).val = Chain.shrink 2 χ - χ) : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) →
      ∃ (c : Chain n) (m : ℝ), c.IsFixed ∧ c.HasMajorant φ m ∧ c.InTube ∧ (numbers 𝓖).SeesChain φ c := by
  have dim : 2 * frank n = 2 * frank n - 2 + 2 := by have := fieldRank_pos n; omega
  obtain ⟨ζ, χ, sign, mass, edge, pos⟩ : ∃ (ζ : Exponent n) (χ : Test (Fin n) ℝ), 0 ≤ χ 0 ∧ ∫ x, χ x = 0 ∧ ζ.val = Chain.shrink 2 χ - χ ∧
      0 < 𝓖.numbers.num (of (seg ζ) * of (cube 𝓖.edge) ^ (2 * frank n - 2 + 1)) := by
    have pos := edge_pos _ dim (one_pos.trans_eq 𝓖.vol_cube.symm) i
    refine (le_total 0 (χ 0)).elim (fun l => ⟨_, χ, l, mass, edge, pos⟩) fun l => ⟨-𝓖.edge i, -χ, by simpa, by simpa [integral_neg], by simp [edge, neg_add_eq_sub], ?_⟩
    rwa [seg_neg, Chow.of_sub (isToric_seg _) (isToric_lin _), of_lin, sub_zero]
  have leg (c : Chain n) : seg ζ (-c.val) = χ 0 * Real.log 2 * c.z := by
    rw [Chain.z, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_max_of_nonneg _ _ sign]
    simp [seg, edge, c.G_shrink two_ne_zero, mass]
  obtain ⟨j₁, C₁, -, size⟩ := H.scalars.size_of_gauge
  obtain ⟨j₂, C₂, bound⟩ := X.le_gauge
  refine ((eventually_hasPlaces values dim).and ((eventually_le_gauge (n := n) C₁ j₁).and (eventually_le_gauge (n := n) C₂ j₂))).exists.imp fun j ⟨B, l₁, l₂⟩ φ s => ?_
  replace bound (x ψ) : |(-(X.chain x).val) ψ| ≤ j * ψ.gauge j := (abs_neg _).trans_le ((bound x ψ).trans (l₂ ψ))
  let ρ : Central H.world (Exponent n) := ⟨(H.scalar 0 ·.val), fun _ => H.origin.on_scalar _, fun _ _ => H.origin.scalar_add .., H.rich_farHeight_constants⟩
  have tilt {ψ : Exponent n} {s} (h : (H.rho 0 ψ.val).Size s 0) : tiltHt 1 (ρ.auto ψ).1.graph ≤ s := by simpa using (InvertibleMatrixClass.size_matrixClass.1 h).tiltHt_le zero_le_one
  have far := seesFar 𝓖.isUnits 𝓖.stable ρ (e := H.emb) (second H).height.neutral (mem_heights mem) (fun {ψ a} h => by
      refine squeeze_zero (fun _ => disc_nonneg ..) (fun i => disc_triangle _ (InvertibleMatrixClass.emb H.emb (𝓖.u ψ i)) _) ?_
      have := (Lower.agree_of_sizes (h _ (mem_heights mem)))
      rw [← add_zero 0]
      refine .add (Tendsto.congr (fun i => ?_) this) ((𝓖.agrees mem ψ).mono_left Nat.hyperfilter_le_atTop)
      rw [Volume.tiltedCostHeight_eq zero_le_one, disc, ← Lower.emb_div]
      conv_rhs => rw [← InvertibleMatrixClass.matrixClass_rep (_ / _), InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.tilt_matrixClass, Auto.val_hom, ← Hom.map_graph]
      rfl)
    (ζ := ζ) (far := fun x => -(X.chain x).val)
    (fun ψ t => (tilt (size _)).trans ((l₁ _).trans (by grw [gauge_ratCast_smul, mul_left_comm])))
    (fun t => tilt ((H.origin.rhoHt_le_iff _).1 (by
      rw [show (t • ζ).val = (t : ℝ) • ζ.val from rfl, edge, smul_sub, H.rhoHt_dilate two_ne_zero (by simp [Chain.shrink_apply]) (by simp [integral_const_mul, mass]), mul_zero])))
    bound (fun x => by rw [leg, X.sharp, mul_zero])
    (X.rank_le.imp fun M h _ _ _ _ χ σ e _ _ _ l => h χ σ e (by simpa using l))
  let _ := X.space
  have := X.compact
  obtain ⟨x, u, sum, zero⟩ := exists_far_chain (κ := fun x => (⟨X.chain x, fixed x⟩ : {c : Chain n // c.IsFixed})) B (Eq.subst (motive := (SeesFar _ · _ _ _)) dim far) pos
    (fun _ => mul_nonneg (by simp) (Test.gauge_nonneg ..)) (s.mul_left _) (fun ψ => (X.continuous ψ).neg) bound
  refine ⟨_, u, fixed x, by simpa [Chain.HasMajorant] using sum, X.inTube x, fun F D p a near lim => zero (F ·.1) ⟨(p ·.1), _, fun j => (a j).comp (-.id _), fun ε e => ?_, fun P q => ?_⟩⟩
  · exact (near ε e).mono fun j l c u s => by simpa using l c.1 u c.2 (by simpa [Chain.HasMajorant] using s)
  · have z := (isPolytope_seg ζ).comp (-.id _)
    have := lim _ (χ 0 * Real.log 2) _ z (fun c => by simpa using leg c) fun _ => q.comp (-.id _)
    simp only [numbers, Numbers.comap_num, map_mul, map_prod, Chow.map_of _ (a _), Chow.map_of _ z.toric, Chow.map_of _ (q.comp _).toric] at this
    simpa using this

end Grand.Place
