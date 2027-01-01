import Continuum.ChooseProgram
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y
local notation "Σ₀" => states seat M X A Y
open CanonicalContinuum.Matrix
local notation "H₀" => scripts seat M X A Y
local notation "Req" => Weak.request Σ₀ X H₀
variable {z₀ : ℕ → Z} {n₀ : ℕ}

theorem projection_mem (m : ModelsZF M) (b : B ∈ M) (v : h ∈ B) (u : H ∈ M)
    (t : seqZ z₀ ∈ M) {f : ℕ → Z} (p : ∀ n, f n ∈ B) (c : ∀ n, Link B h H (z₀ n) (f n)) :
    seqZ f ∈ M := by
  let L := pair B (pair h H)
  have l : L ∈ M := m.ordered b (m.ordered (m.trans _ b v) u)
  let Q := fun y => ∃ i ∈ w₀, ∃ s ∈ B, y = pair i s ∧
    ((pair i o₀ ∈ seqZ z₀ ∧ s = h) ∨ ∃ z ∈ M, pair i z ∈ seqZ z₀ ∧ z = pair L s)
  have eq : seqZ f = (prod w₀ B).sep Q := by
    ext y
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨n,rfl⟩ := mem_range.mp k
      refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,p n⟩,_,natZ_in_omega n,_,p n,rfl,?_⟩
      rcases c n with ⟨e,a⟩|e
      · exact .inl ⟨(seqZ_apply _ _ _).mpr e,a⟩
      have g := (seqZ_apply z₀ n _).mpr rfl
      exact .inr ⟨_,snd_in m.trans (m.trans _ t g),g,e⟩
    rintro ⟨_,i,a,s,_,rfl,g⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    apply (seqZ_apply f n _).mpr
    apply link_unique (c n)
    rcases g with ⟨k,j⟩|⟨z,_,k,j⟩
    · exact .inl ⟨(seqZ_apply _ _ _).mp k,j⟩
    exact .inr (((seqZ_apply _ _ _).mp k).trans j)
  rw [eq]
  have e : Expressible (fun M (v : Option (Fin 6) → Z) =>
    ∃ i ∈ v (some 0), ∃ s ∈ v (some 1), v none = pair i s ∧
    ((pair i (v (some 2)) ∈ v (some 3) ∧ s = v (some 4)) ∨
      ∃ z ∈ M, pair i z ∈ v (some 3) ∧ z = pair (v (some 5)) s)) := by firstOrder
  exact e.sep m (m.product m.omega_mem b) ![w₀,B,o₀,seqZ z₀,h,L] (by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact b
    · exact natZ_mem m 0
    · exact t
    · exact m.trans _ b v
    exact l)

theorem legal_win (m : ModelsZF M) (v : X ∈ M) (l : Y ∈ M)
    (x : playZ x₁ ∈ M) (t : seqZ z₀ ∈ M) (a : Legal seat M X A Y x₁ z₀) :
    Weak.Outcome seat (playZ x₁) A := by
  obtain ⟨B,b,h,y,H,k,g,r,w⟩ := select_program m l a
  have b₀ := m.trans _ l b
  have k₀ := m.trans _ l k
  choose f p c using r
  let d : Weak.Program M X := ⟨B,⟨h,y⟩,H,b₀,k₀,(total_iff m b₀ v).mp g.1⟩
  let z : Play (Letter d.state) := fun n => ⟨f n,p n⟩
  apply (valid_iff m v d).mp g x₁ x z (projection_mem m b₀ y k₀ t p c)
  refine ⟨Subtype.ext (link_unique (c 0) (.inl ⟨a.start,rfl⟩)),?_⟩
  intro n
  constructor
  · intro j
    obtain ⟨r,_,s,_,e,i,q⟩ := w n j
    have u := link_unique e (c n)
    have u' := link_unique i (c (n+1))
    subst r s
    exact (message_iff m b₀ v (p _) (x₁ n).property).mp q
  intro j
  have i := c (n+1)
  rw [a.skip n j] at i
  exact Subtype.ext (link_unique i (c n))

theorem joined_wins (m : ModelsZF M) (v : Def M ZFSet.IsOrdinal X) (a : Def M ZFSet.IsOrdinal A)
    (u : Def M ZFSet.IsOrdinal Y) (e : Pool) : (Joined m v a u e).Wins seat A := by
  intro x k z t d
  exact legal_win (seat := seat) (A := A) (z₀ := fun i => (z i).val) m v.1 u.1 k t
    ⟨congrArg Subtype.val d.1,fun n => (d.2 n).1,fun n i => congrArg Subtype.val ((d.2 n).2 i)⟩

end
end CanonicalContinuum.Referee
