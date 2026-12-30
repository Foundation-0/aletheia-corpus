import PCurvature.Hull.Unit.World.Large
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
open GaussianFoundations Maass Filter AnyUnit
variable [U : AnyUnit] (d : ℕ+)

@[instance_reducible] def divided : AnyUnit where
  𝒰 := 𝒰
  le_atTop := le_atTop
  N n := N n / (N n).gcd d
  pos n := Nat.div_gcd_pos_of_pos_left _ (pos n)
  dvd p := (dvd (mul_pos d.pos p)).mono fun _ h => Nat.dvd_div_of_mul_dvd ((mul_dvd_mul_right (Nat.gcd_dvd_right ..) _).trans h)

theorem divided_mul (n) : (divided d).N n * (N n).gcd d = N n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem divided_eq : ∀ᶠ n : ℕ in 𝒰, (N n : ℝ) = d * (divided d).N n := le_atTop <| (dvd d.pos).mono fun n h => by
  rw [← divided_mul d n, Nat.gcd_eq_right h, Nat.cast_mul, mul_comm]

def dividedEquiv (n) : Fin ((divided d).N n) × Fin ((N n).gcd d) ≃ Fin (N n) := finProdFinEquiv.trans (finCongr (divided_mul d n))

@[simps sites] def dividedChart (s : Site) : Chart (σ := scale) fun n => Fin ((divided d).N n) :=
  ⟨{s}, fun n => Fin ((N n).gcd d), fun n u c _ => dividedEquiv d n (u, c), fun h => Prod.mk.inj (Equiv.injective _ (@h s (by simp)))⟩

variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {ι : ℕ → Type} {a : ∀ n, Matrix (ι n) (ι n) K}

omit [NumberField K] in
theorem dividedChart_one (s) : (dividedChart d s).kernel (A := K) (fun _ => 1) = (Chart.unit scale).kernel fun _ => 1 := by
  ext n x y
  obtain ⟨p, e⟩ := (dividedEquiv d n).surjective (x s)
  have a : ∃ u c, Set.EqOn x ((dividedChart d s).emb n u c) (dividedChart d s).sites :=
    ⟨p.1, p.2, fun t m => by cases Finset.mem_singleton.1 m; exact e.symm⟩
  have b : ∃ u c, Set.EqOn x ((Chart.unit scale).emb n u c) (Chart.unit scale).sites := ⟨(), (), by simp⟩
  rw [Chart.kernel_one, Chart.kernel_one]; congr 1; exact propext (and_congr_right' (iff_of_true a b))

variable {d}

theorem Admissible.of_divided (h : @Admissible (divided d) _ _ _ _ _ a) : Adic.Admissible (τ := scale) a :=
  let ⟨D, h⟩ := h
  ⟨(d : ℝ)⁻¹ • D, (divided_eq d).mono fun n e v x y => (h v n x y).trans_eq (congrArg _ (by
    change _ = (d : ℝ)⁻¹ * D v * N n; rw [e]; field_simp))⟩

theorem SizeLe.of_divided {D} (h : @SizeLe (divided d) _ _ _ _ _ a D) : Adic.SizeLe (τ := scale) a ((d : ℝ)⁻¹ • D) := fun v c l => by
  filter_upwards [divided_eq d, le_atTop (h v (c * d) ((inv_mul_lt_iff₀' (by positivity)).1 l))] with n e h
  change ∀ x y, _ ≤ Real.exp (c * N n); rwa [e, ← mul_assoc]

def dividedMatrices (𝓦 : Wide scale K L) (unit : 𝓦.unit = d) (s : Site) : @LargeMatrices (divided d) K _ _ L _ _ :=
  let R := dividedChart d s
  have adm (a : @Large (divided d) K _ _) := Admissible.of_divided a.2
  @LargeMatrices.mk (divided d) K _ _ L _ _
    { div v := (d : ℝ)⁻¹ • 𝓦.div v
      div_nonneg v x := mul_nonneg (by positivity) (𝓦.div_nonneg v x)
      divisorDegree_div v := by simp [𝓦.divisorDegree_div, unit]
      div_inf h := Subtype.ext <| funext fun x =>
        (mul_min_of_nonneg _ _ (show 0 ≤ (d : ℝ)⁻¹ by positivity)).symm.trans (mul_eq_zero_of_right _ congr($(𝓦.div_inf h).1 x)) } s
    (.mk' ⟨⟨fun a => AddMonoidHom.mk' (fun u => 𝓦.act (R.kernel a.1) (fun _ => u) ()) fun _ _ => congrFun (map_add (𝓦.act _) _ _) (),
      AddMonoidHom.ext fun u => congr($((congrArg 𝓦.act (dividedChart_one d s)).trans 𝓦.act_unit) (fun _ => u) ())⟩,
      fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_mul R (adm a) (adm b)) (fun _ => u) ())⟩
      fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_add R (adm a) (adm b)) (fun _ => u) ()))
    (fun a => (𝓦.act (R.kernel a.1)).graph)
    (fun _ _ => Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩)
    (fun a => by simpa [Class.HasMap, R] using 𝓦.on_act R (adm a))
    (fun a => 𝓦.bdl_graph _ (adm a))
    (fun {a b} h => AddMonoidHom.ext fun u => congr($(𝓦.act_congr R (adm a) (adm b) (le_atTop h)) (fun _ => u) ()))
    fun {a D} h => by
      convert 𝓦.deg_graph R (adm a) (SizeLe.of_divided h) using 4
      rw [map_smul]; simp only [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm (d : ℝ)⁻¹]

end PCurvatureTheory.Hull.AnyWorld
