import PCurvature.Hull.Unit.World.Large
import GaussianModel.MaassForms.HardSubspace.Main

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open GaussianFoundations GaussianFoundations.Cube NumberField IsDedekindDomain Filter GaussianFoundations.Cost Matrix
open scoped Nat
variable {K s β : Type} [Field K] [Fintype s] [DecidableEq s] [Fintype β] [DecidableEq β]
variable [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

variable (s) in
def Cube.Adm : Subring (∀ n, Matrix (s → Fin (AnyUnit.N n)) (s → Fin (AnyUnit.N n)) K) where
  carrier := {a | Admissible a ∧ ∀ n i j, a n i j ∈ outside S}
  zero_mem' := ⟨.of_zero_one (by simp), by simp⟩
  one_mem' := ⟨.of_zero_one fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp,
    fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp⟩
  neg_mem' h := ⟨h.1.neg, fun n i j => neg_mem (h.2 n i j)⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun n i j => add_mem (h.2 n i j) (h'.2 n i j)⟩
  mul_mem' h h' := ⟨h.1.mul h'.1 (Fintype.card s) fun n => by
      rw [Real.exp_nat_mul]; simp; gcongr; linarith [Real.add_one_le_exp (AnyUnit.N n)],
    fun n i j => sum_mem fun k _ => mul_mem (h.2 n i k) (h'.2 n k j)⟩

variable (s) in
def coeffs : Coeffs K (Cube.Adm s S) where
  U := AnyUnit.𝒰
  N := AnyUnit.N
  tendsto := AnyUnit.tendsto.mono_left AnyUnit.le_atTop
  I n := s → Fin (AnyUnit.N n)
  card := ⟨Fintype.card s, .of_forall fun n => by simpa using Nat.one_le_pow _ _ (AnyUnit.pos n)⟩
  val a := a.1
  val_one := .of_forall fun _ => rfl
  val_add _ _ := .of_forall fun _ => rfl
  val_mul _ _ := .of_forall fun _ => rfl

theorem small {a : Cube.Adm s S} {D : Spot K →₀ ℝ} (h : SizeLe a.1 D) (p) :
    (coeffs s S).Small (places S p) a (part S p D) := fun b hb => by
  refine AnyUnit.le_atTop ?_
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

theorem covers : (coeffs s S).Covers (places S) where
  nonempty := inferInstance
  bounded p a := let ⟨D, h⟩ := a.2.1
    ⟨_, small S (D := D) (fun v c l => .of_forall fun n i j => (h v n i j).trans (by gcongr)) p⟩
  integral := ⟨outside S, fun _ => one_le_prod S, fun a => .of_forall a.2.2⟩

end

section
open Maass Filter GaussianFoundations GaussianFoundations.Motives
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K}

theorem Admissible.wide (h : Admissible a) : Adic.Admissible (τ := AnyUnit.scale) a := h.imp fun _ h => .of_forall fun n v => h v n

theorem SizeLe.wide {D} (h : SizeLe a D) : Adic.SizeLe (τ := AnyUnit.scale) a D := fun v c l => AnyUnit.le_atTop (h v c l)

@[simps site div graph] def Wide.large (𝓦 : Wide AnyUnit.scale K L) (one : 𝓦.unit = 1) (s : Site) : LargeMatrices K L where
  __ := 𝓦
  divisorDegree_div v := (𝓦.divisorDegree_div v).trans one
  site := s
  act := .mk' ⟨⟨fun a => AddMonoidHom.mk' (fun u => 𝓦.act ((Chart.site _ s).kernel a.1) (fun _ => u) ()) fun _ _ => congrFun (map_add (𝓦.act _) _ _) (),
      AddMonoidHom.ext fun u => congr($((congrArg 𝓦.act (Chart.kernel_site_one s)).trans 𝓦.act_unit) (fun _ => u) ())⟩,
    fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_mul (.site _ s) (Admissible.wide a.2) (Admissible.wide b.2)) (fun _ => u) ())⟩
    fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_add (.site _ s) (Admissible.wide a.2) (Admissible.wide b.2)) (fun _ => u) ())
  graph a := (𝓦.act ((Chart.site _ s).kernel a.1)).graph
  mem_graph _ _ := Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩
  on_graph a := by simpa [Class.HasMap] using 𝓦.on_act (.site _ s) (Admissible.wide a.2)
  bdl_graph a := 𝓦.bdl_graph _ (Admissible.wide a.2)
  act_congr {a b} h := AddMonoidHom.ext fun u =>
    congr($(𝓦.act_congr (.site _ s) (Admissible.wide a.2) (Admissible.wide b.2) (AnyUnit.le_atTop h)) (fun _ => u) ())
  deg_graph {a _} h := 𝓦.deg_graph _ (Admissible.wide a.2) (SizeLe.wide h)

end

section
open Maass Maass.First GaussianFoundations Filter Function Equiv Matrix
open scoped Nat
variable {K R : Type} [Field K] [NumberField K] [Ring R] {ι κ ι' κ' : ℕ → Type} {I J : Finset Site} {D : Spot K →₀ ℝ}

abbrev Adm (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := Adic.Admissible (τ := AnyUnit.scale) a

abbrev Small (a : ∀ n, Matrix (ι n) (κ n) K) (D : Spot K →₀ ℝ) : Prop := Adic.SizeLe (τ := AnyUnit.scale) a D

def Among (b : ∀ n, Matrix (ι' n) (κ' n) K) (a : ∀ n, Matrix (ι n) (κ n) K) : Prop :=
  ∀ᶠ n in AnyUnit.𝒰, ∀ x y, b n x y = 0 ∨ ∃ u v, b n x y = a n u v

section
variable {a a' : ∀ n, Matrix (ι n) (κ n) K} {b : ∀ n, Matrix (ι' n) (κ' n) K}

theorem Among.of_eq (e : ∀ᶠ n in AnyUnit.𝒰, a n = a' n) : Among a a' := e.mono fun _ e x y => .inr ⟨x, y, by rw [e]⟩

theorem Among.adm (e : Among b a) (h : Adm a) : Adm b := h.imp fun _ h => (h.and e).mono fun n h v x y => by
  obtain e | ⟨_, _, e⟩ := h.2 x y <;> rw [e]; exacts [by simp [Real.exp_nonneg], h.1 ..]

theorem Among.small (e : Among b a) (h : Small a D) : Small b D := fun v c l => ((h v c l).and e).mono fun n h x y => by
  obtain e | ⟨_, _, e⟩ := h.2 x y <;> rw [e]; exacts [by simp [Real.exp_nonneg], h.1 ..]

theorem exists_small (h : Adm a) : ∃ D, Small a D := h.imp fun _ h v _ l => h.mono fun _ h x y => (h v x y).trans (by gcongr)

theorem exists_found (h : Adm a) : ∃ b, Admissible b ∧ (∀ᶠ n in AnyUnit.𝒰, b n = a n) ∧ ∀ᶠ S in atTop, ∀ n x y, b n x y ∈ Cube.outside S := by
  obtain ⟨D, h⟩ := h
  obtain ⟨b, l, e⟩ : ∃ b : ∀ n, Matrix (ι n) (κ n) K, (∀ v n x y, Spot.abs v (b n x y) ≤ Real.exp (D v * (AnyUnit.N n))) ∧ ∀ᶠ n in AnyUnit.𝒰, b n = a n := by
    classical
    refine ⟨fun n => if ∀ v x y, Spot.abs v (a n x y) ≤ Real.exp (D v * (AnyUnit.N n)) then a n else 0, fun v n x y => ?_, h.mono fun _ h => ite_eq_left h⟩
    dsimp only; split_ifs with h; exacts [h .., by simp [Real.exp_nonneg]]
  exact ⟨b, ⟨D, l⟩, e, (eventually_ge_atTop D.support.eraseNone).mono fun S s n x y p m =>
    (l (some p) ..).trans (by simp [show D (some p) = 0 by simpa using mt (@s p) m])⟩

end

variable (K) in
abbrev Kernel := ∀ n, Ker (Fin (AnyUnit.N n)) K

abbrev Kernel.res (k : Kernel K) (I : Finset Site) (n : ℕ) := (k n).res (fun _ => ⟨0, (AnyUnit.pos n)⟩) I

structure Good (I : Finset Site) (k : Kernel K) : Prop where
  loc (n) : (k n).Local I
  adm : Adm fun n => of (k n)

theorem among_res (k : Kernel K) (I) : Among (k.res I) fun n => of (k n) := .of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem among_kernel (C : Chart (σ := AnyUnit.scale) ι) (a : ∀ n, Matrix (ι n) (ι n) K) : Among (fun n => of (C.kernel a n)) a :=
  .of_forall fun n x y => by simp only [of_apply, Chart.kernel]; split; exacts [.inr ⟨_, _, rfl⟩, .inl rfl]

theorem small_index (g) : Small (fun n => of (.index g : Ker (Fin (AnyUnit.N n)) K)) 0 :=
  fun v c (l : 0 < c) => .of_forall fun n x y => by simp only [Ker.index, of_apply]; split <;> simp <;> positivity

namespace Good
variable {k l : Kernel K}

theorem kernel (C : Chart (σ := AnyUnit.scale) ι) {a : ∀ n, Matrix (ι n) (ι n) K} (h : Adm a) : Good C.sites (C.kernel a) :=
  ⟨local_kernel C a, (among_kernel C a).adm h⟩

theorem index {g : Perm Site} (h : ∀ s ∉ I, g s = s) : Good (K := K) I fun _ => .index g :=
  ⟨fun _ => Ker.local_index h, Admissible.wide (.of_zero_one fun n x y => by simp only [Ker.index, of_apply]; split <;> simp)⟩

theorem mono (h : Good I k) (le : I ⊆ J) : Good J k := ⟨fun n => (h.loc n).mono le, h.adm⟩

theorem move (h : Good I k) (g : Perm Site) : Good (I.image g) fun n => (k n).move g :=
  ⟨fun n => (h.loc n).move g, Among.adm (.of_forall fun _ x y => .inr ⟨x ∘ g, y ∘ g, by rfl⟩) h.adm⟩

theorem add (h : Good I k) (h' : Good I l) : Good I fun n => k n + l n := by
  obtain ⟨⟨a, x, e, -⟩, b, y, f, -⟩ := And.intro (exists_found h.adm) (exists_found h'.adm)
  exact ⟨fun n => (h.loc n).add (h'.loc n), Among.adm (.of_eq ((e.and f).mono fun n h => by simp [h])) (Admissible.wide (x.add y))⟩

theorem eventually (h : Good I k) : ∀ᶠ S in atTop, ∀ T : Finset Site, ∃ c : Cube.Adm T S, ∀ᶠ n in AnyUnit.𝒰, c.1 n = k.res T n := by
  obtain ⟨a, x, e, o⟩ := exists_found h.adm
  exact o.mono fun S o T => ⟨⟨Kernel.res (fun n => of.symm (a n)) T, x.imp fun _ h v n _ _ => h v n _ _, fun n _ _ => o n _ _⟩, e.mono fun n e => by simp [Kernel.res, e]⟩

theorem comp (h : Good I k) (h' : Good I l) : Good I fun n => (k n).comp (l n) := by
  obtain ⟨S, a, b⟩ := (h.eventually.and h'.eventually).exists
  obtain ⟨⟨a, e⟩, b, f⟩ := And.intro (a I) (b I)
  have o n := (h.loc n).comp (h'.loc n)
  refine ⟨o, Among.adm ((e.and f).mono fun n e x y => ?_) (Admissible.wide (a * b).2.1)⟩
  by_cases! z : ∃ s ∉ I, x s ≠ y s
  · obtain ⟨s, m, z⟩ := z; exact .inl ((o n).off s m z)
  refine .inr ⟨(x ·), (y ·), ?_⟩
  rw [Subring.coe_mul, Pi.mul_apply, e.1, e.2, ← (h.loc n).res_comp]
  apply (o n).same <;> simp +contextual [updateFinset, z]

end Good

variable (K R) in
structure Kernels where
  act : Kernel K → R
  act_one : act (fun _ => .index 1) = 1
  act_congr {I : Finset Site} {k l} : Good I k → Good I l → (∀ᶠ n in AnyUnit.𝒰, k n = l n) → act k = act l
  act_add {I : Finset Site} {k l} : Good I k → Good I l → act (fun n => k n + l n) = act k + act l
  act_comp {I : Finset Site} {k l} : Good I k → Good I l → act (fun n => (k n).comp (l n)) = act k * act l

namespace Kernels
variable (ρ : Kernels K R) {k l : Kernel K}

theorem mul (h : Good I k) (h' : Good J l) : ρ.act k * ρ.act l = ρ.act fun n => (k n).comp (l n) :=
  (ρ.act_comp (h.mono Finset.subset_union_left) (h'.mono Finset.subset_union_right)).symm

theorem comm (h : Good I k) (h' : Good J l) (d : Disjoint I J) : Commute (ρ.act k) (ρ.act l) := by
  simp only [commute_iff_eq, ρ.mul h h', ρ.mul h' h, (h.loc _).comm (h'.loc _) d]

theorem conj {g : Perm Site} (f : ∀ s ∉ J, g s = s) (h : Good I k) : SemiconjBy (ρ.act fun _ => .index g) (ρ.act k) (ρ.act fun n => (k n).move g) := by
  simp only [SemiconjBy, ρ.mul (.index f) h, ρ.mul (h.move g) (.index f), Ker.index_move]

theorem add_kernel (C : Chart (σ := AnyUnit.scale) ι) {a b} (h : Adm a) (h' : Adm b) : ρ.act (C.kernel fun n => a n + b n) = ρ.act (C.kernel a) + ρ.act (C.kernel b) :=
  (congrArg _ (kernel_add C a b)).trans (ρ.act_add (.kernel C h) (.kernel C h'))

theorem mul_kernel [∀ n, Fintype (ι n)] (C : Chart (σ := AnyUnit.scale) ι) {a b} (h : Adm a) (h' : Adm b) :
    ρ.act (C.kernel fun n => a n * b n) = ρ.act (C.kernel a) * ρ.act (C.kernel b) := (congrArg _ (kernel_mul C a b)).trans (ρ.act_comp (.kernel C h) (.kernel C h'))

def large (s : Site) : Large K →+* R :=
  .mk' ⟨⟨fun a => ρ.act ((Chart.site AnyUnit.scale s).kernel a.1), (congrArg _ ((Chart.kernel_site_one (τ := AnyUnit.scale) s).trans kernel_unit)).trans ρ.act_one⟩,
    fun a b => ρ.mul_kernel _ (Admissible.wide a.2) (Admissible.wide b.2)⟩ fun a b => ρ.add_kernel _ (Admissible.wide a.2) (Admissible.wide b.2)

end Kernels
end

section
open Maass Maass.First GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv
open GaussianFoundations.Motives.Split (End Size)
variable {K : Type} [Field K] [NumberField K] {L : Lin}

def Kernels.matrices [Sited L] (ρ : Kernels K (End L)) (o : ∀ {I k}, Good I k → On I (ρ.act k).graph)
    (e : ∀ {I k} (s t), Good I k → perm (swap s t) (ρ.act k).graph = (ρ.act fun n => (k n).move (swap s t)).graph) : Matrices AnyUnit.scale K Adic.Admissible L where
  act := ρ.act
  act_unit := (congrArg _ (kernel_unit (σ := AnyUnit.scale))).trans ρ.act_one
  act_congr R _ _ a b h := ρ.act_congr (.kernel R a) (.kernel R b) (h.mono fun n e => by ext; simp only [Chart.kernel, e])
  act_add R _ _ := ρ.add_kernel R
  act_mul R _ _ := ρ.mul_kernel R
  act_tens R R' d a b x y := (congrArg _ (kernel_tens R R' a d b)).trans (ρ.mul (.kernel R x) (.kernel R' y)).symm
  perm_act R g a x := by
    have x := Good.kernel R x
    obtain ⟨h, p, k⟩ := exists_swaps g (fun h => perm h (ρ.act (R.kernel a)).graph = (ρ.act fun n => Ker.move h (R.kernel a n)).graph) (perm_one _)
      (fun s t h _ _ p => by rw [perm_mul, p, e s t (x.move h)]; rfl) R.sites
    have k s m := k s (.inl m)
    rw [← On.congr (o x) k, p, kernel_move]; simp only [(x.loc _).move_congr k]

end

section
open Maass Maass.First GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit NumberField IsDedekindDomain Filter Lin.Sub
variable {K : Type} [Field K] [NumberField K] (s : Type) [Fintype s] [DecidableEq s] (S : Finset (HeightOneSpectrum (𝓞 K))) (C D : ℝ)
variable {s S C D}

theorem small_part {a : Cube.Adm s S} {E} (h : Small a.1 E) (p) : (coeffs s S).Small (places S p) a (part S p E) := fun b hb => by
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

end

end PCurvatureTheory.Hull.AnyWorld
