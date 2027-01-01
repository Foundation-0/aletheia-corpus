import Continuum.RestorationBasis
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {φ : Form (Fin 1)} {S₁ : Stages.Series} {i₁ j₁ : UniversalDet.Ord}
open UniversalDet.Stages

/-- A formula may request a starting level. A failed or ambiguous request
defaults to the first uncountable ordinal. This makes the recursion total
on every ZF + DC basis, including ones other than the intended ground. -/
def requested (φ : Form (Fin 1)) (M K : Z) :=
  Holds M φ (fun _ => K) ∧ ∃ w ∈ M, Seed.Omega w ∧ Rows.Test M w K

def selected (φ : Form (Fin 1)) (M K : Z) :=
  requested φ M K ∧ ∀ Y ∈ M, requested φ M Y → Y = K

def startAt (φ : Form (Fin 1)) (M K : Z) := selected φ M K ∨
  ((¬ ∃ Y ∈ M, selected φ M Y) ∧ ∃ w ∈ M, Seed.Omega w ∧ Rows.NextTest M w K)

theorem request_code (φ : Form (Fin 1)) (k : ι) :
    Expressible (fun M v => requested φ M (v k)) := by
  unfold requested
  apply Expressible.conj (pure_expr φ (fun _ => k))
  apply Expressible.bound
  exact (Seed.omega_code _).conj (Rows.test_code _ _)

theorem selected_code (φ : Form (Fin 1)) (k : ι) :
    Expressible (fun M v => selected φ M (v k)) := by
  unfold selected
  apply Expressible.conj (request_code _ _)
  apply Expressible.univ
  exact (request_code _ _).impl (Expressible.eq _ _)

theorem start_code (φ : Form (Fin 1)) (k : ι) :
    Expressible (fun M v => startAt φ M (v k)) := by
  unfold startAt
  apply Expressible.disj (selected_code _ _)
  apply Expressible.conj
  · apply Expressible.neg
    apply Expressible.bound
    apply selected_code
  apply Expressible.bound
  exact (Seed.omega_code _).conj (Rows.next_code _ _)

theorem requested_level (m : ModelsZF M) (k : K ∈ M) (r : requested φ M K) :
    K.rank.toZFSet = K ∧ Rows.Level M K.rank := by
  obtain ⟨_,w,_,s,z⟩ := r
  obtain rfl := Seed.omega_iff.mp s
  have eq := (Listing.ordinal_iff.mp z.1).toZFSet_rank_eq
  exact ⟨eq,(Rows.test_iff m (m.rankOrdinal k)).mp (by rwa [eq])⟩

theorem chosen_level (a : K ∈ M) (x : selected φ M K) (y : Y ∈ M) :
    startAt φ M Y ↔ Y = K := by
  constructor
  · rintro (h|h)
    · exact x.2 _ y h.1
    exact (h.1 ⟨K,a,x⟩).elim
  rintro rfl
  exact Or.inl x

theorem level_specified (m : ModelsZF M) (d : Specifies φ M Λ)
    (l : Rows.Level M κ) (y : Y ∈ M) : startAt φ M Y ↔ Y = Λ := by
  apply chosen_level d.1 _ y
  exact ⟨⟨(d.2 _ d.1).mpr rfl,_,m.omega_mem,Seed.omega_iff.mpr rfl,
    (Rows.test_iff m d.1).mpr l⟩,fun _ h r => (d.2 _ h).mp r.1⟩

theorem level_exists (φ : Form (Fin 1)) (m : ModelsZF M) (dc : Forcing.DC M) :
    ∃ κ : UniversalDet.Ord, Rows.Level M κ ∧ ∀ Y ∈ M, startAt φ M Y ↔ Y = κ.toZFSet := by
  by_cases h : ∃ Y ∈ M, selected φ M Y
  · obtain ⟨K,k,r⟩ := h
    obtain ⟨e,l⟩ := requested_level m k r.1
    exact ⟨K.rank,l,fun _ y => by rw [e]; exact chosen_level k r y⟩
  obtain ⟨κ,n,l⟩ := Rows.base m dc
  refine ⟨κ,l,?_⟩
  intro Y y
  constructor
  · rintro (b|⟨_,w,_,s,t⟩)
    · exact (h ⟨_,y,b⟩).elim
    obtain rfl := Seed.omega_iff.mp s
    have e := (Listing.ordinal_iff.mp t.1).toZFSet_rank_eq
    have g : Next M Ω₀ Y.rank := (Rows.next_iff (m.rankOrdinal y)).mp (by rwa [e])
    exact e.symm.trans (congrArg Ordinal.toZFSet (Rows.next_unique g n))
  rintro rfl
  exact Or.inr ⟨h,_,m.omega_mem,Seed.omega_iff.mpr rfl,(Rows.next_iff n.mem).mpr n⟩
end
end CanonicalContinuum.Long
