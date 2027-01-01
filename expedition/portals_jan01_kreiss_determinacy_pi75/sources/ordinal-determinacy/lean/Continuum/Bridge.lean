import Continuum.Paper
import Continuum.Fusion
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {P S : Z}

theorem arena_of_order (m : ModelsZFC M) (a : GroundOrder M I R) (n : I.Nonempty)
    (asymm : ∀ {i j}, relates R i j → relates R j i → i = j) (k : Omega.Big M κ) :
    Arena M I R κ :=
  ⟨⟨⟨m.1,a⟩,n,asymm,k.card.1,isOrdinal_toZFSet κ⟩,m,k⟩

theorem coding_second (m : ModelsZFC B) (n : (B : Set Z).Countable)
    (a : GroundOrder B P S) (h : IsTop P S t) (cl : LiteralClosed B P S)
    (f : Generic B P S F) (d : Arena (extension B F) I R κ)
    (g : Generic (extension B F) (poset (extension B F) I R λ₀ I)
      (inclusion (poset (extension B F) I R λ₀ I)) G) :
    Shared B (extension (extension B F) G) :=
  two_step m n a h cl f (d.forcing d.toBoard.all.1).order d.greatest d.countably_closed g

theorem coding_through (m : ModelsZFC B) (n : (B : Set Z).Countable)
    (a : GroundOrder B P S) (h : IsTop P S t) (cl : LiteralClosed B P S)
    (f : Generic B P S F) (d : Arena (extension B F) I R κ)
    (hp : p ∈ poset (extension B F) I R λ₀ I) :
    ∃ G, Generic (extension B F) (poset (extension B F) I R λ₀ I)
      (inclusion (poset (extension B F) I R λ₀ I)) G ∧ p ∈ G ∧
        Shared B (extension (extension B F) G) := by
  obtain ⟨G,g,k⟩ := (d.forcing d.toBoard.all.1).through (extension_countable n F) hp
  exact ⟨G,g,k,coding_second m n a h cl f d g⟩


end
end CanonicalContinuum.Coding
