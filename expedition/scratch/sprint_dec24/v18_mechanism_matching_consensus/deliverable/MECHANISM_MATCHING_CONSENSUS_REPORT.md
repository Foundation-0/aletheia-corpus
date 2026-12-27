# Exact limits of voting, payments, matching and consensus

Four subjects ask the same question: what can a group achieve when its members may lie? A voter can misreport a ranking, a bidder a value, an applicant a list of wishes, and a computer can send different messages to different partners.

In each case a sharp line separates what a rule can guarantee from what no rule can. This report states where the line lies, gives small examples, and names the machine-checked theorem behind each statement.

Locations such as `Arrow.lean:274` are file and line under `lean/MechanismConsensus/`. "Iff" means "if and only if".

## 1. Voting

A ballot is a strict ranking without ties. A profile is one ballot per voter. The number of voters is finite but arbitrary.

| Statement | Theorem |
|---|---|
| A social order for 3 or more alternatives is unanimous and ranks each pair by votes on that pair alone iff it copies one voter | `arrow` (`Arrow.lean:274`), `arrow_iff` (`Arrow.lean:281`) |
| A rule that picks a winner, can elect each of 3 or more alternatives and never rewards a lie is dictated by one voter | `gibbard_satterthwaite` (`Strategy.lean:207`) |
| For `k >= 3` voters and alternatives there is a profile in which each alternative beats the next one all the way round, with `k - 1` votes | `cyclic_beats` (`Majority.lean:85`), `cyclic_obstruction` (`Majority.lean:100`) |
| One or two voters never produce a majority cycle | `beats_trans_of_two` (`Majority.lean:52`) |
| If the alternatives lie on a line, each voter likes the ones closer to a favorite better on each side, and the number of voters is odd, then majority is an order and the median favorite wins | `black` (`Majority.lean:189`), `median_wins` (`Majority.lean:240`) |
| Nobody gains by reporting a false favorite to the median rule | `median_strategyProof` (`Majority.lean:257`) |
| On two options, majority is the only rule that treats voters alike, treats options alike and reacts to every vote | `may_iff` (`Strategy.lean:473`) |
| Majority on two options never rewards a lie, with ties and abstentions included | `majority_strategyProof` (`Strategy.lean:486`) |

**Three common rules.** Each rule below can be manipulated by a single voter at some profile, however ties are broken. The last column shows the smallest stored certificate. A group in it shares one true ballot and submits one false ballot, and no tie occurs before or after.

| Rule | Sizes | Theorem | Certificate |
|---|---|---|---|
| Plurality | at least 3 voters, 3 alternatives | `plurality_manipulable` (`Voting.lean:258`) | 7 voters, a pair moves from its first choice to its second and wins with it |
| Borda points | at least 2 voters, 3 alternatives | `borda_manipulable` (`Manipulation.lean:85`) | 3 voters, 4 alternatives, one voter ranks the strongest rival last |
| Instant runoff | at least 3 voters, exactly 3 alternatives | `runoff_manipulable` (`Manipulation.lean:189`) | 5 voters, one voter gives up a first choice and gets the second instead of the last |

Borda points also break the condition on pairs for 2 or more voters (`borda_not_independent`, `Voting.lean:297`).

**Every condition is needed.** With two alternatives, majority meets the conditions of both impossibility theorems without a dictator (`arrow_needs_three`, `Strategy.lean:314`; `two_alternatives`, `Strategy.lean:272`). A constant order violates only unanimity (`arrow_needs_pareto`, `Strategy.lean:347`).

Majority between two fixed alternatives violates only the condition that all can win (`onto_needed`, `Strategy.lean:289`).

## 2. Payments

Each agent has a value for every outcome, a fraction of any size. A mechanism picks an outcome from the reports and charges each agent. "Efficient" means that the outcome has the largest total value. "Truthful" means that no false report is ever better, whatever the others report.

| Statement | Theorem |
|---|---|
| Efficient outcomes with Groves payments are truthful on every set of possible values | `groves_truthful` (`Groves.lean:96`) |
| If all values of at least 0 are possible, only Groves payments achieve this | `groves_unique` (`Groves.lean:220`) |
| The Clarke rule never pays anybody, so it has no deficit | `clarke_pay_nonneg` (`Groves.lean:125`), `clarke_no_deficit` (`Groves.lean:131`) |
| Under the Clarke rule no truthful agent loses if values are at least 0 | `clarke_rational` (`Groves.lean:147`) |
| No efficient, truthful rule that never makes a truthful agent lose charges anybody more | `clarke_largest` (`Groves.lean:275`) |
| For one item, the winner pays the highest losing bid | `vickrey` (`Groves.lean:181`) |
| **No balance:** for 2 or more agents and outcomes, no mechanism is efficient, truthful and balanced on all values of at least 0 | `no_balanced_mechanism` (`Groves.lean:435`) |
| Giving the surplus back in fixed shares always rewards some lie | `rebate_breaks_truth` (`Groves.lean:484`) |
| One agent alone has no such problem | `one_agent_balanced` (`Groves.lean:495`) |

The impossibility is often stated with the extra demand that nobody loses by taking part. The theorem does not need it.

**Worked numbers.** Each row holds for every efficient outcome rule.

| Example | Result | Theorem |
|---|---|---|
| Two items; bids of 5 for both, 3 for the first, `7/2` for the second | the bidders pay 0, `3/2` and 2, so `7/2` leaves the group | `auction_surplus` (`CertificateSuite.lean:36`) |
| Bids of 5 for both items and 6 for one | revenue 5; a second bid of 6 for the other item lowers it to 0 | `third_bidder_ends_revenue` (`CertificateSuite.lean:45`) |
| One item, values 4 and 2, surplus split in halves | the loser bids 3 and gains `1/2` | `equal_rebate_gain` (`CertificateSuite.lean:59`) |
| Values 5 against 2 and 2 | both losers report 6, win and pay nothing | `losers_gain_together` (`CertificateSuite.lean:69`) |
| An outcome that costs agent 0 one unit and gives agent 1 two | agent 0 ends at `-1` | `nonneg_needed` (`Groves.lean:167`) |

**Trade.** A buyer has one of two values and a seller one of two costs, with low cost < low value < high cost < high value. An efficient and truthful rule that nobody wants to leave has a deficit of at least high cost minus low value when both sides are eager (`deficit`, `Balance.lean:33`). Some rule attains this number (`deficit_attained`, `Balance.lean:55`).

With costs `1/4`, `2/3` and values `1/2`, `1` it is `1/6`. If all values are above all costs, a fixed price balances the budget (`posted_price`, `Balance.lean:73`).

**Small domains.** If only a few values are possible, balance can work. With one item and values 1 or 3 against 2 or 4 it does (`small_auction_balances`, `CertificateSuite.lean:79`). With 0, 2, 4 against 1, 3, 5 it does not, even if agents may be forced to take part (`larger_auction_fails`, `CertificateSuite.lean:90`). The proof adds up six honesty conditions: all transfers cancel and `0 <= -1` is left.

## 3. Matching

There are `m` proposers and `n` receivers. Each lists the acceptable partners in strict order; lists may be incomplete. A pair blocks a matching if both prefer each other to what they have. A matching is stable if all partners are acceptable and no pair blocks it. In deferred acceptance all proposers ask their best receiver who has not rejected them, and each receiver keeps the best offer.

| Statement | Theorem |
|---|---|
| Nothing changes after at most `m n` rounds | `run_fixed` (`Matching.lean:191`) |
| The result is stable, so every market has a stable matching | `accept_stable` (`Matching.lean:355`), `exists_stable` (`Matching.lean:370`) |
| Every proposer gets the best partner of any stable matching, and does strictly worse in every stable matching with another partner | `accept_best` (`Matching.lean:373`), `accept_strictly_best` (`Matching.lean:399`) |
| Every receiver gets the worst partner of any stable matching, and does strictly better with any other stable partner | `accept_worst` (`Matching.lean:405`), `accept_strictly_worst` (`Matching.lean:421`) |
| Exactly the same people are matched in all stable matchings | `matched_invariant` (`Matching.lean:474`) |
| If every proposer takes the better of two stable partners, the result is stable; so is the opposite choice, and the two operations form a distributive lattice | `join_stable` (`Lattice.lean:118`), `meet_stable` (`Lattice.lean:136`), `lattice_distributive` (`Lattice.lean:147`) |
| There is only one stable matching iff both sides get the same result when they propose | `unique_iff` (`Lattice.lean:171`) |
| No proposer gains by a false list, for all sizes | `proposer_strategyProof` (`Lattice.lean:318`) |
| A receiver has a profitable false list iff they have more than one stable partner; cutting the list below the better one is enough | `receiver_gain_iff` (`Lattice.lean:379`), `truncation_reaches` (`Lattice.lean:332`) |
| No rule that always picks a stable matching is safe for both sides, already with two agents each | `no_two_sided` (`SmallMarkets.lean:18`) |

**The smallest gains.** With one agent on a side no receiver can gain (`no_gain_below_two`, `Lattice.lean:402`). With two on each side a receiver can gain by listing only one name (`crossed_gain`, `SmallMarkets.lean:121`), but not if true and false lists are complete (`complete_two_by_two`, `SmallMarkets.lean:99`).

With three on each side and complete lists a gain is possible (`complete_list_gain`, `CertificateSuite.lean:103`):

| | Lists |
|---|---|
| Proposers 0, 1, 2 | 0 1 2; 0 1 2; 1 0 2 |
| Receivers 0, 1, 2 | 2 0 1; 0 2 1; 0 1 2 |

Receiver 0 reports 2 1 0, only swapping the last two names, and gets proposer 2 instead of proposer 0.

## 4. Consensus

Every node starts with a bit. In each round every node sends a message to every node and updates its state. A protocol solves consensus against `f` faulty nodes if honest nodes always decide, never differ, and keep the common input if all honest nodes start with the same one. Protocols are deterministic and may use any number of rounds and any kind of message.

| Faulty nodes may | Possible iff (for `n >= 2`) | Theorem |
|---|---|---|
| send anything, different things to different nodes | `n >= 3f + 1` | `consensus_iff` (`King.lean:296`) |
| send anything, but the same to everybody | `n >= 2f + 1` | `broadcast_consensus_iff` (`Consensus.lean:296`) |
| only stop, possibly in the middle of a round | `n >= 2f + 1` | `crash_consensus_iff` (`Crash.lean:310`) |

So the last `f` nodes are the price of telling different nodes different things (`equivocation_cost`, `King.lean:307`).

**Why `3f` nodes fail.** Split the nodes into three groups of at most `f`. Two copies of every node are wired up so that each pair of neighboring groups sees a run in which the third group is faulty (`run_eq_doubled`, `Consensus.lean:94`). One of these runs must break a condition (`no_consensus_of_blocks`, `Consensus.lean:111`; `no_consensus`, `Consensus.lean:180`).

**Why `3f + 1` nodes are enough.** The phase king protocol runs `f + 1` phases of three rounds, each with another node as king, and at least one king is honest (`king_solves`, `King.lean:280`). The stored attacks show it failing for `n = 3`, `f = 1` and for `n = 6`, `f = 2`. In the first, node 2 tells node 0 "true" and node 1 "false" in every round, and they decide differently.

**Quorums.** A value is committed once `q` nodes have voted for it.

| Statement | Theorem |
|---|---|
| Two quorums share at least `2q - n` nodes | `quorum_overlap` (`Quorum.lean:10`) |
| Every two quorums share an honest node iff `2q > n + f`; two different values can be committed iff `2q <= n + f` | `quorum_safe_iff` (`Quorum.lean:61`), `conflict_iff` (`Quorum.lean:138`) |
| The honest nodes always form a quorum iff `q + f <= n` | `quorum_live_iff` (`Quorum.lean:73`) |
| Both hold for some `q` iff `n >= 3f + 1`, and at `n = 3f + 1` only for `q = 2f + 1` | `byzantine_quorum_iff` (`Quorum.lean:84`), `byzantine_quorum_unique` (`Quorum.lean:88`) |
| If nodes never lie, `2q > n` is enough, which is possible iff `n >= 2f + 1` | `crash_quorum_iff` (`Quorum.lean:93`) |

| `n` | `f` | `q` | Shared | Honest among them | Safe against lies |
|---|---|---|---|---|---|
| 3 | 1 | 2 | 1 | 0 | no |
| 4 | 1 | 3 | 2 | 1 | yes |
| 5 | 1 | 3 | 1 | 0 | no |
| 5 | 1 | 4 | 3 | 2 | yes |
| 6 | 2 | 4 | 2 | 0 | no |
| 7 | 2 | 5 | 3 | 1 | yes |

The third row is the common mistake of using `2f + 1` for every `n` (`fixed_quorum_unsafe`, `CertificateSuite.lean:111`).

**Exceptions.** A single node always agrees with itself (`one_node`, `King.lean:314`). A protocol that ignores its input always agrees, so the wall comes from the condition on common inputs (`agreement_alone`, `CertificateSuite.lean:118`). With crashes, agreement holds for every `n` (`flood_agreement`, `Crash.lean:228`), and so does the common input if crashed nodes had it too (`flood_unanimous`, `Crash.lean:250`).

## 5. Certificates

There are 22 kinds. The Lean checker lists the faults of a certificate, and for each kind a theorem `sound` in `Checker.lean` says that an empty list implies the claim. `Reader.lean` takes untyped input, as it comes from a JSON text, so malformed inputs have a verdict in Lean as well (`accepted_claim`, `Reader.lean:482`; `rejected_faults`, `Reader.lean:495`).

| Input | Python | Lean |
|---|---|---|
| Valid | 62 accepted | 62 accepted |
| Altered | 103 rejected with the tags expected by the test script | the same tags in the same order |
| Malformed | 63 refused, 15 reasons | 60 refused for the same reason; 3 are not JSON at all and exist only as text |
| Random changes, seed 20 | 141 accepted, 305 rejected, 754 refused | 1200 of 1200 the same, tags and reasons included |

The expected tags were written by hand. In 11 cases the first run disagreed; each was worked out again, and either the example or the expected tags were corrected. So these cases are a record of agreed behavior, not a blind test. The random changes had no expected tags: there the two checkers are compared with each other.

Every tag that a kind can report occurs in some altered certificate (80 pairs), 75 of them as the only fault. The kernel proves each Lean verdict by computing it.

## 6. Tests on small cases

`verify_mechanism_consensus.py` tests the theorems by exhaustive search with code that is separate from the checker. 377,585 checks pass.

| Search | Result |
|---|---|
| 216 profiles of 3 voters and 3 alternatives | 12 have a majority cycle |
| All rules for 3 alternatives that rank each pair by votes on that pair alone | 94 for 2 voters, 2 of them unanimous; 3 unanimous ones for 3 voters. All unanimous ones are dictatorships |
| All rules for 2 voters and 3 alternatives that never reward a lie | 17; the 2 that can elect every alternative are dictatorships |
| One item, whole values from 0 to 6, balance without voluntary participation | fails in 0 of 210 cases with 2 against 2 values, 0 of 210 with 2 against 3, 7 of 105 with 2 against 4, 14 of 140 with 3 against 3 |
| 7776 markets of 3 by 3 with complete lists, up to renaming receivers | 5680 with one stable matching, 1914 with two, 182 with three; at most 4 rounds |
| 625 markets of 2 by 2 with all lists | every false list tried; a receiver gains only with two stable partners |
| Phase king against every behavior of the liars | fails in 0 of 32 cases for `n = 4`, `f = 1` and 0 of 672 for `n = 7`, `f = 2`; in 6 of 12 for `n = 3`, `f = 1` and 150 of 240 for `n = 6`, `f = 2` |
| Flooding against every pattern of crashes | fails in 0 of 2112 cases for `n = 4`, `f = 1`; in 14 of 72 for `n = 2`, `f = 1` |

A case in the last two rows is a choice of faulty nodes and inputs, for flooding also of crash times and lost messages.

## 7. What is new

N0 (known): the theorems named after Arrow, Gibbard and Satterthwaite, Condorcet, Black, May, Vickrey, Clarke and Groves, Green and Laffont, Gale and Shapley, the lone wolf theorem, the `3f + 1` bound and the phase king protocol.

N1 (known parts, newly combined): one machine-checked development of all four subjects in exact fractions, with certificates and a second checker. The proofs here were written for this package. No literature search stands behind the N1 tag, and no new principle is claimed.

## 8. Limits

Voting and payments:

- Ballots and lists are strict. Indifference is treated only for votes on two options.
- The theorem on instant runoff covers three alternatives. For more, only certificates are available.
- `no_balanced_mechanism` needs all values of at least 0 to be possible. For smaller sets the answer depends on the set, as section 2 shows.

Matching and consensus:

- Matching is one to one. The version of the rural hospitals theorem for hospitals with several places is not included.
- Consensus runs in synchronous rounds. Random protocols and late messages are outside the model. Signatures are not modeled; "the same to everybody" is the assumption that replaces them.

Checking:

- The Python checker is tested against the Lean checker but not verified. The step from JSON text to Lean data is done by the Python harness.
