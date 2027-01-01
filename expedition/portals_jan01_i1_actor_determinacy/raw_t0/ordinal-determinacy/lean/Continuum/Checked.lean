import Continuum.Isomorphic
import UniversalDet.GroundCapture
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z : Z}
variable {f : Z → Z}
variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet

local notation "A₀" => prod I K₀
local notation "L₀" => order I R K₀
local notation "U₀" => prod I C
local notation "P₀" => poset M I R K₀ I
local notation "S₀" => inclusion P₀
local notation "F₀" => graphOn A₀ (cellMap f)
local notation "σ" => impose A₀ U₀ F₀ B

variable {P t : Z} {α : Type}

def Decides (M P R t G : Z) :=
  ∀ {α : Type} [Fintype α] (φ : Form α) (v : Env α), InModel M v →
    (Forcing.top M P R t φ v ↔ Holds (extension M G) φ v)

theorem decides_of_move (b : Base M P R) (h : IsTop P R t) (g : Generic M P R G)
    (s : ∀ p ∈ P, ∃ H, Generic M P R H ∧ p ∈ H ∧ extension M H = extension M G) :
    Decides M P R t G := by
  intro α _ φ v hv
  have u : InModel M (check t ∘ v) := fun i => check_mem b.model (b.point h.1) (hv i)
  have e (H) (w : Generic M P R H) : val H ∘ check t ∘ v = v :=
    funext fun i => val_check (h.member w) (v i)
  constructor
  · rintro ⟨p,a,k⟩
    obtain ⟨H,w,l,r⟩ := s p a
    have j := b.sound w l φ _ u k
    rwa [e _ w,r] at j
  intro a
  have tr := b.truth g φ _ u
  rw [e _ g] at tr
  obtain ⟨p,r,k⟩ := tr.mp a
  exact ⟨p,g.cond _ r,k⟩

theorem decides_of_homogeneous (b : Base M P R) (h : IsTop P R t)
    (r : RelativeHomogeneous M P R {t}) (g : Generic M P R G) :
    Decides M P R t G :=
  by intro α _ φ v hv; exact top_iff b h r g (eval_extension M G) φ v hv

theorem decides (a : Arena M I R κ) (g : Generic M P₀ S₀ G) :
    Decides M P₀ S₀ (space M A₀) G :=
  decides_of_move (a.forcing a.toBoard.all.1) a.greatest g (fun _ h => move a g h)

theorem checked (a : Arena M I R κ) (n : (M : Set Z).Countable) (g : Generic M P₀ S₀ G)
    [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    forces M P₀ S₀ (space M A₀) φ (check (space M A₀) ∘ v) ↔ Holds (extension M G) φ v := by
  have b := a.forcing a.toBoard.all.1
  have t := a.greatest
  have h : InModel M (check (space M A₀) ∘ v) :=
    fun i => check_mem b.model (b.point t.1) (hv i)
  rw [← decides a g φ v hv]
  refine ⟨fun k => ⟨_,t.1,k⟩,?_⟩
  intro k
  apply (b.semantics n t.1 φ _ h).mpr
  intro H w _
  have eq : val H ∘ check (space M A₀) ∘ v = v := funext fun i => val_check (t.member w) _
  rw [eq]
  exact (decides a w φ v hv).mp k

end
end CanonicalContinuum.Cone
