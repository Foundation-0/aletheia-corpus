# What can one agent change?

Five judges can choose a response that no one judge can improve on by lying. The same five agents checking a decision can certify two different answers with three votes each. The median guarantee uses a shared scale and one peak per judge. The second problem needs just one person who votes twice.

We tested four decisions in multi-agent systems on 1,024 synthetic cases each. A win means the left quantity in a registered comparison was larger. Each row counts comparisons across 16 paired seeds.

| System | Tests | Wins | Ties | Reversals |
|---|---:|---:|---:|---:|
| Judges | 6 | 80 | 16 | 0 |
| Compute slots | 5 | 64 | 0 | 16 |
| Dispatch | 4 | 32 | 16 | 16 |
| Verifiers | 5 | 48 | 16 | 16 |

A single judge could gain by lying on 247 profiles under plurality, 288 under Borda and 114 under runoff. When each judge had one peak on the same scale, the median resisted every lie. Taking the strict majority winner and falling back to plurality still allowed 23 gains on those profiles.

Charging each agent what it cost others to serve them left no profitable solo lie. Returning the proceeds equally opened one in 796 auctions. In a separate choice between two shared outcomes, two losers each lost 1 by inflating alone and gained 2 together. A third bidder could cut revenue from 5 to 0. A small bid grid allowed truthful, balanced payments. Adding a third value on each side in the second grid made them impossible.

Greedy dispatch left 441 pairs who preferred each other. Deferred acceptance left zero whichever side proposed. Of 3,072 receivers, the 257 who could gain by changing their lists were exactly those with multiple stable partners.

With up to f double voters among n verifiers, a safe quorum q needs 2q > n + f. The fixed 2f + 1 rule allowed 165 conflicts. Raising q eliminated them at a cost of 711 extra vote checks over 1,024 certificates. A shared record that enforces one vote still left 14 conflicts at the fixed size. Two groups of three can be disjoint among six.

Seventeen contrasts passed Holm correction, including three reversals. Three tied throughout. N0 covers the established results. N1 covers their joint test and transfer proofs. The tests measure neither model accuracy nor network speed.
