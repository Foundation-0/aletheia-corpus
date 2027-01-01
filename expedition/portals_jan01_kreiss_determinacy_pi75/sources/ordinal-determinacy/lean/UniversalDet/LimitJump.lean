import UniversalDet.SeedPull
import UniversalDet.LimitEstimates

/-!
# Families of rank embeddings for the restoration

Choose one critical point above each bound. Every such point works
for every source height by using a higher good cut as source. Only
ordinary sets, in particular the bounded restriction graph in the
particular ground, need to be named in the subsequent hull.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

variable {Ω : Cardinal.{0}} {E : Ord → Z} {K Θ : Ord} {φ : Rule}
    {A : ℕ → Ord → Z} {F : Ord → Ord} {B : Ord → Prop} {D : Z}

def RankLinks (Θ : Ord) (D : Z) (B : Ord → Prop) : Prop :=
  ∀ a < Θ, ∃ δ > a, δ < Θ ∧ B δ ∧ ∀ η < Θ,
    ∃ b > η, ∃ c d, δ < b ∧ b < c ∧ c < d ∧ d < Θ ∧ B b ∧ B c ∧ B d ∧
      ∃ j, Seed.Link D (rankIn D b) (rankIn D d) δ c j

theorem rank_links (v : Vopenka Ω) (r : Ready Ω E K) (hk : K < Ω.ord)
    (build : Build E φ K) (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Iteration.Direct (E K))) (P : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord) :
    RankLinks Ω.ord (E K) (Good Ω E K A F) := by
  intro a ha
  obtain ⟨δ,hδ,k⟩ := choose_cut v r hk pre P small ha
  refine ⟨δ,hδ,k.1.upper,k.1,?_⟩
  intro η hη
  obtain ⟨b,hb,s⟩ := choose_cut v r hk pre P small (max_lt k.1.upper hη)
  obtain ⟨x,_,y,j,w⟩ := k.maps r build start pre ranks s.1
    (max_lt_iff.mp hb).1 s.1.upper
  have link := Seed.of_map w (r.stage K le_rfl)
  have cd : up j δ < up j b := by
    have t := link.high
    rw [rankIn_iff,Ordinal.rank_toZFSet] at t
    exact t.2
  exact ⟨b,(max_lt_iff.mp hb).2,_,_,w.critical,w.padded.trans w.jump,cd,w.target.upper,
    w.cut,w.moved,w.target,j,link⟩

structure Jump (Θ : Ord) (D : Z) (B : Ord → Prop) (δ : Ord) where
  b : Ord
  c : Ord
  d : Ord
  j : Z → Z
  source : δ < b
  jumped : b < c
  inside : c < d
  high : d < Θ
  first : B b
  second : B c
  last : B d
  link : Seed.Link D (rankIn D b) (rankIn D d) δ c j

structure Ladder (Θ : Ord) (D : Z) (B : Ord → Prop) where
  δ : Ord
  high : δ < Θ
  good : B δ
  jump : Ord → Jump Θ D B δ
  cofinal : ∀ i < Θ, i < (jump i).b

theorem RankLinks.ladders (h : RankLinks Θ D B) (pos : 0 < Θ) :
    ∃ L : Ord → Ladder Θ D B, ∀ i < Θ, i < (L i).δ := by
  classical
  have atPoint (a) (ha : a < Θ) : ∃ l : Ladder Θ D B, a < l.δ := by
    obtain ⟨δ,lt,hd,good,u⟩ := h a ha
    have next (i) (hi : i < Θ) : ∃ j : Jump Θ D B δ, i < j.b := by
      obtain ⟨b,p,c,d,q,r,s,t,x,y,z,j,l⟩ := u i hi
      exact ⟨⟨b,c,d,j,q,r,s,t,x,y,z,l⟩,p⟩
    let J (i : Ord) := if hi : i < Θ then (next i hi).choose else (next 0 pos).choose
    refine ⟨⟨δ,hd,good,J,?_⟩,lt⟩
    intro i hi
    unfold J
    rw [dite_eq_left hi]
    exact (next i hi).choose_spec
  let L (i : Ord) := if hi : i < Θ then (atPoint i hi).choose else (atPoint 0 pos).choose
  refine ⟨L,?_⟩
  intro i hi
  unfold L
  rw [dite_eq_left hi]
  exact (atPoint i hi).choose_spec

def double (Θ : Ord) (f : Ord → Ord → Z) := table Θ (fun i => table Θ (f i))

def ladderNames (L : Ord → Ladder Θ D B) : Set Z :=
  {table Θ (fun i => (L i).δ.toZFSet),
    double Θ (fun i k => ((L i).jump k).b.toZFSet),
    double Θ (fun i k => ((L i).jump k).c.toZFSet),
    double Θ (fun i k => ((L i).jump k).d.toZFSet),
    double Θ (fun i k => graphOn (rankIn D ((L i).jump k).b) ((L i).jump k).j)}

theorem ladderNames_countable (L : Ord → Ladder Θ D B) :
    (ladderNames L).Countable :=
  ((((Set.countable_singleton _).insert _).insert _).insert _).insert _

theorem Height.read_double {M N : Z} {π : Z → Z} {θ a b : Ord}
    (e : Height M N π θ Θ) {f : Ord → Ord → Z} (h : Named M π (double Θ f))
    (ha : a < θ) (hb : b < θ) : Named M π (f (up π a) (up π b)) :=
  e.read_table (E := f (up π a))
    (e.read_table (E := fun i => table Θ (f i)) h ha) hb

end
end UniversalDet.Limit
