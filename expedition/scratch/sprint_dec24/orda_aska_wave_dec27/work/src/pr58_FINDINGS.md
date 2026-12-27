# Findings

When can a group choose fairly, charge honestly, match stably and agree despite liars? Each answer below is an exact condition with a machine-checked proof. Locations are file and line under `lean/MechanismConsensus/`; `n` counts voters, agents or nodes, and `f` counts faulty nodes.

| Question | Exact answer | Theorem |
|---|---|---|
| Which social orders respect unanimity and rank each pair by votes on that pair alone? | With 3 or more alternatives, only dictatorships, for every finite `n` | `arrow_iff` (`Arrow.lean:281`) |
| Which voting rules reward a lie? | Every rule without a dictator that can elect 3 alternatives. Also, however ties are broken: plurality from 3 voters, Borda from 2, runoff on 3 alternatives from 3 | `gibbard_satterthwaite` (`Strategy.lean:207`), `plurality_manipulable` (`Voting.lean:258`), `borda_manipulable` (`Manipulation.lean:85`), `runoff_manipulable` (`Manipulation.lean:189`) |
| When does majority give an order? | For an odd number of single-peaked voters; the median peak wins. On 2 options majority is the only fair rule, and it is safe against lies | `black` (`Majority.lean:189`), `median_wins` (`Majority.lean:240`), `may_iff` (`Strategy.lean:473`), `majority_strategyProof` (`Strategy.lean:486`) |
| Which payments make truth dominant? | Groves payments, and no others if all values of at least 0 are possible. The Clarke rule never runs a deficit | `groves_truthful` (`Groves.lean:96`), `groves_unique` (`Groves.lean:220`), `clarke_no_deficit` (`Groves.lean:131`) |
| Can such payments add up to 0? | Never for `n >= 2` and 2 or more outcomes. Trade with costs `1/4`, `2/3` and values `1/2`, `1` needs a subsidy of `1/6` | `no_balanced_mechanism` (`Groves.lean:435`), `deficit` (`Balance.lean:33`) |
| What does deferred acceptance guarantee? | At most `m n` rounds, no blocking pair, best stable partner for every proposer, worst for every receiver. All stable matchings match the same people | `accept_stable` (`Matching.lean:355`), `accept_best` (`Matching.lean:373`), `accept_worst` (`Matching.lean:405`), `matched_invariant` (`Matching.lean:474`) |
| Who gains by a false list? | No proposer. A receiver iff they have two different stable partners | `proposer_strategyProof` (`Lattice.lean:318`), `receiver_gain_iff` (`Lattice.lean:379`) |
| How many nodes does consensus need? | `3f + 1` if faulty nodes may tell different nodes different things, `2f + 1` if they cannot or only crash (for `n >= 2`) | `consensus_iff` (`King.lean:296`), `equivocation_cost` (`King.lean:307`), `crash_consensus_iff` (`Crash.lean:310`) |

| Common claim | Counterexample | Theorem |
|---|---|---|
| A majority cycle means nobody wins | 3 voters: 0, 1, 2 beat each other in a circle, 3 beats them all | `cycle_beside_winner` (`CertificateSuite.lean:17`) |
| Single-peaked voters always have a winner; every rule without a dictator can be manipulated | 2 voters who tie; majority between two fixed alternatives | `odd_needed` (`Majority.lean:309`), `onto_needed` (`Strategy.lean:289`) |
| Clarke payments never hurt, resist groups, and grow with more bidders | Value `-1` ends at `-1`; two losers raise 2 to 6 and both gain; a third bidder cuts revenue from 5 to 0 | `nonneg_needed` (`Groves.lean:167`), `losers_gain_together` (`CertificateSuite.lean:69`), `third_bidder_ends_revenue` (`CertificateSuite.lean:45`) |
| The surplus can be handed back equally | Values 4 and 2: the loser bids 3 and gains `1/2` | `equal_rebate_gain` (`CertificateSuite.lean:59`), `rebate_breaks_truth` (`Groves.lean:484`) |
| Balance always fails, on every domain | One item, values 1, 3 against 2, 4: works. Values 0, 2, 4 against 1, 3, 5: fails | `small_auction_balances` (`CertificateSuite.lean:79`), `larger_auction_fails` (`CertificateSuite.lean:90`) |
| Deferred acceptance is safe against lies, or receivers must shorten lists to gain | 2 by 2 with a shortened list; 3 by 3 with complete lists. Complete 2 by 2 is safe | `crossed_gain` (`SmallMarkets.lean:121`), `complete_list_gain` (`CertificateSuite.lean:103`), `complete_two_by_two` (`SmallMarkets.lean:99`) |
| `2f + 1` votes are a safe quorum | `n = 5`, `f = 1`: two values can both get 3 votes. Safe iff `2q > n + f` | `fixed_quorum_unsafe` (`CertificateSuite.lean:111`), `quorum_safe_iff` (`Quorum.lean:61`) |

**Lean.** 560 named theorems, 9 of them without any axiom, the others only with `propext`, `Classical.choice` and `Quot.sound`. Core library only, no build warnings, full kernel replay passed. 225 theorems fix verdicts: 62 accepted, 103 rejected, 60 refused. Record: `lean_replay.txt`.

**Python.** The separate checker gives the same verdicts and fault tags, also on 1200 random changes confirmed by the Lean kernel. All 80 pairs of kind and tag occur. 377,585 exact checks on small cases pass. Three modes print identical bytes. Record: `receipt.json`.

**Novelty.** N0 (known): the main theorems of all four subjects. N1 (known parts, newly combined): one development in exact fractions with certificates. No literature search stands behind the N1 tag.

**Limits.** Matching is one to one, consensus is deterministic and in synchronous rounds, and signatures are not modeled. The Python checker is tested, not verified. Details: `MECHANISM_MATCHING_CONSENSUS_REPORT.md`.
