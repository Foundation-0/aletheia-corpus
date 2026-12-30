import GaussianModel.AllRanks.ShtukaField.LatticeLinearDirections
import GaussianModel.AllRanks.ShtukaField.Formula
import GaussianModel.AllRanks.AmbientModel.MonomialModel
import GaussianModel.Foundations.Statement.Codes

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L Ω : Lin} [World L] (W : AllFields τ L) {n : ℕ} {ι : Type} [Finite ι]

namespace Far

abbrev Pos := {w : ℝ // 0 < w}

variable (n) in
abbrev Cond := ContinuousProfile n × ℝ

variable (L) in
abbrev Const : Lin := (constants L).lin

def levels : Levels W := (Levels.exists_fresh W Set.countable_empty).choose

@[simps] def Pos.exp (ξ : ℝ) : Pos := ⟨Real.exp ξ, Real.exp_pos ξ⟩
@[simps] def Pos.det (h : GL (Fin n) 𝔸) : Pos := ⟨absDet h, absDet_pos h⟩

@[simps] def Cond.move (h : GL (Fin n) 𝔸) (l : Cond n) : Cond n := (l.1.move h, absDet h * l.2)

end Far

variable (Ω n) in
abbrev FarModel := Pos → Cond n → Ω.Sub Unit

variable (L n) in
abbrev FarTest := RankTest (Const L) Pos (Cond n)

variable (L n ι) in
abbrev FarFormula := Formula (Const L) Pos (Cond n) ι

def FarModel.scale (ξ : ℝ) (T : FarModel Ω n) : FarModel Ω n := fun w l => T (.exp ξ * w) (Real.exp ξ • l)

def FarModel.act (h : GL (Fin n) 𝔸) (T : FarModel Ω n) : FarModel Ω n := fun w l => T (.det h * w) (l.move h)

namespace FarModel
variable {Ω : Lin} (T : FarModel Ω n)

@[simp] theorem scale_zero : T.scale 0 = T := by funext w l; unfold scale; congr 1 <;> ext <;> simp
@[simp] theorem act_one : T.act 1 = T := by funext w l; unfold act; congr 1 <;> ext <;> simp

theorem scale_scale (a b : ℝ) : (T.scale a).scale b = T.scale (a + b) := by
  funext w l; unfold scale; congr 1 <;> ext <;> simp [Real.exp_add, mul_assoc]

theorem act_act (g h : GL (Fin n) 𝔸) : (T.act g).act h = T.act (g * h) := by
  funext w l; unfold act; congr 1 <;> ext <;> simp [mul_assoc, -coe_units_inv]

theorem act_scale (ξ : ℝ) (h : GL (Fin n) 𝔸) : (T.act h).scale ξ = (T.scale ξ).act h := by
  funext w l; unfold act scale; apply congrArg₂ <;> ext <;> simp [mul_left_comm]

end FarModel

abbrev RankTest.scale (ξ : ℝ) (t : FarTest L n) : FarTest L n := t.relabel (Pos.exp ξ * ·) fun _ l => Real.exp ξ • l
abbrev RankTest.act (h : GL (Fin n) 𝔸) (t : FarTest L n) : FarTest L n := t.relabel (Pos.det h * ·) fun _ => Cond.move h
abbrev Formula.scale (ξ : ℝ) (e : FarFormula L n ι) : FarFormula L n ι := e.relabel (Pos.exp ξ * ·) fun _ l => Real.exp ξ • l
abbrev Formula.act (h : GL (Fin n) 𝔸) (e : FarFormula L n ι) : FarFormula L n ι := e.relabel (Pos.det h * ·) fun _ => Cond.move h

section
variable [Sited Ω] (t : FarTest L n) (e : FarFormula L n ι) (j : SitedFieldEmbedding (Const L) Ω) (T : FarModel Ω n)

theorem RankTest.value_scale (ξ) : (t.scale ξ).value j T = t.value j (T.scale ξ) := t.value_relabel ..
theorem RankTest.value_act (h) : (t.act h).value j T = t.value j (T.act h) := t.value_relabel ..
theorem Formula.gap_scale (ξ) : (e.scale ξ).gap j T = e.gap j (T.scale ξ) := e.gap_relabel ..
theorem Formula.gap_act (h) : (e.act h).gap j T = e.gap j (T.act h) := e.gap_relabel ..

end

variable (n) in
@[ext] structure FarPoint where
  g : GL (Fin n) 𝔸
  α : Fin n → Qbar

namespace FarPoint
variable (x : FarPoint n)

def site (t : Fin n → ℚ) : Qbar := ∑ i, t i * x.α i

def frame {Q : Width τ} {R : (τ → Qbar) → Prop} (𝒜 : RankTwoForms.Planes.Acts Q R Ω) (w : ℝ) (l : Cond n) : Ω.Sub Unit :=
  𝒜.model (l.2 / w) (vectors x.g l.1) x.site fun t => l.1 (address x.g t) / (w * density x.g)

def model : FarModel L n := fun w => x.frame ((levels W).frame (w * density x.g)).toActs w

def count (t : FarTest L n) : ℝ := t.value (constants L).incl (x.model W)

end FarPoint

variable [HasField n]

structure FarPoint.IsLinear (x : FarPoint n) : Prop where
  stable : Far.IsStable x.g
  mem : x.α ∈ linearAt x.g

def leastCount (t : FarTest L n) (g : GL (Fin n) 𝔸) : ℝ := ⨅ α : linearAt g, FarPoint.count W ⟨g, α⟩ t

def genericCount (t : FarTest L n) : ℝ := limUnder (stableRecedingFilter n) (leastCount W t)

variable (n) in
def Far.generic : Filter (FarPoint n) := comap FarPoint.g (recedingFilter n) ⊓ 𝓟 {x | x.IsLinear} ⊓
  (⨅ K ∈ {K | IsCompact K}, 𝓟 {x | Set.InjOn x.site (address x.g ⁻¹' K)}) ⊓ ⨅ t, comap (·.count W t) (𝓝 (genericCount W t))

namespace Far

theorem tendsto_lattice : Tendsto FarPoint.g (generic W n) (recedingFilter n) := tendsto_comap.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_left))

theorem eventually_isLinear : ∀ᶠ x in generic W n, x.IsLinear := le_principal_iff.1 (inf_le_left.trans (inf_le_left.trans inf_le_right))

theorem tendsto_fieldLattice : Tendsto FarPoint.g (generic W n) (stableRecedingFilter n) := tendsto_stableRecedingFilter.2 ⟨tendsto_lattice W, (eventually_isLinear W).mono fun _ h => h.1⟩

theorem eventually_injOn {K : Set (Fin n → 𝔸)} (c : IsCompact K) : ∀ᶠ x in generic W n, Set.InjOn x.site (address x.g ⁻¹' K) :=
  le_principal_iff.1 (inf_le_left.trans (inf_le_right.trans (iInf₂_le K c)))

theorem tendsto_count (t : FarTest L n) : Tendsto (·.count W t) (generic W n) (𝓝 (genericCount W t)) :=
  tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ t))

end Far

end Grand
