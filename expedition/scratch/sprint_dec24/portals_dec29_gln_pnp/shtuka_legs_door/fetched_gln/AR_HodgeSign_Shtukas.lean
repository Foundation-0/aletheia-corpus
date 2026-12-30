import GaussianModel.AllRanks.HodgeSign.Variety
import GaussianModel.AllRanks.Variety.Shtukas

namespace Grand
open GaussianFoundations Maass

theorem Setting.hasPowers {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) : Sign.HasPowers 𝓖.numbers :=
  Sign.hasPowers (K := Sht.Ground L n) fun s =>
    let ⟨E, _, _, f, X, sub, e⟩ := 𝓖.exists_variety s
    ⟨E, _, _, f, X, sub, 1, one_ne_zero, by rw [e, one_smul]⟩

end Grand
