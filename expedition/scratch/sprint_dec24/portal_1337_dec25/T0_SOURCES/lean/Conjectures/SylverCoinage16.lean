import Conjectures.SylverCoinage16.Corollaries
import Conjectures.SylverCoinage16.FiniteMemory

/-!
# Sylver Coinage after 16

* `SylverCoinage16.fixedReply_two_iff`: among two-generator positions of even gcd, two rounds of
  fixed replies are possible exactly for `⟨4, 6⟩` and `⟨8, 12⟩`.
* `SylverCoinage16.fixedReply_four_six`, `SylverCoinage16.fixedReply_eight_twelve`: the two
  positive constructions.
* `SylverCoinage16.no_three_rounds`: an even gcd above four rules out three rounds.
* `SylverCoinage16.no_two_rounds_opening`, `SylverCoinage16.no_two_rounds_pow`,
  `SylverCoinage16.sixteen_odd_reply`: consequences for the openings `2 ^ a` and `16`.
* `SylverCoinage16.no_finite_memory`: no finite-memory strategy survives a hundred rounds at `⟨16⟩`.

None of these statements decides the winner after the opening `16`.
-/
