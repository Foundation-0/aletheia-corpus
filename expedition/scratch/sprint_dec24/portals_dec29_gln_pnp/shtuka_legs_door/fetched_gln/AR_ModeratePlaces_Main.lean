import GaussianModel.AllRanks.Values.Main
import GaussianModel.AllRanks.Units.Main
import GaussianModel.AllRanks.AmbientModel.Existence
import GaussianModel.AllRanks.HodgeSign.Main02
import GaussianModel.AllRanks.HodgeSign.ShtukaNumbers
import GaussianModel.AllRanks.HodgeSign.Shtukas

namespace Grand

open GaussianFoundations Place

theorem nonempty_shtukas {n : ℕ} [HasField n] (two : 2 ≤ frank n) : Nonempty (Shtukas n) := by
  have := HasField.neZero n
  obtain ⟨L, _, ⟨_⟩⟩ := exists_arith
  obtain ⟨H, C, e, inj⟩ := exists_small (matrices L) n
  obtain ⟨X⟩ := H.nonempty_farChains e inj
  obtain ⟨𝓖, mem⟩ := Setting.exists_large two {.second H}
  obtain ⟨j, χ, mass, edge⟩ := 𝓖.leg
  have values := Value.hasChains 𝓖
  exact ⟨numbers 𝓖, Sign.signed (fieldRank_pos n) (hasPowers_numbers 𝓖 𝓖.hasPowers) (Sign.isSteady_of_seesChains (seesChains values)), seesChains values,
    numbers_act 𝓖 two, seesChain values X X.fixed (Finset.singleton_subset_iff.1 mem) mass edge⟩

end Grand
