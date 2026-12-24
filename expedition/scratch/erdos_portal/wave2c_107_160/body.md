For [Erdős 160](https://www.erdosproblems.com/160) I get a proposed upper bound of
$$
\log h(N)=O((\log N)^{13/14}\log\log N).
$$
The part I would most like checked is the use of two different minimisers in [the proof](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/colouring.md). The outer pair supplies a lower bound for the mean energy gap. If the inner pair is the one recording a selected block, its boundary distances let us extrapolate safely and obtain the reverse bound. Recording the first admissible cut as part of the ordered score spent an extra factor of the block length.

There is also an explicit construction. Two four-edit extensions of [Scott Schluer's 97-position word](https://github.com/scottschluer/erdos160/tree/c5745c8e359e4f0602382c18bc512c0e9559207b/results/erdos160-small-values/witnesses) give $h(98)\le8$. The [prime table](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/finite.md) gives an all-length bound with exponent $\log_{21727}102$ and an exact frontier through 49 colours for coset rules.

For [Erdős 107](https://www.erdosproblems.com/107) the 33-point heptagon threshold holds with ordered blocks of at most 25 points, uniform mixed orientations and convex representatives. The [circular expansion argument](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/weighted.md) has a three-case hand proof at capacity six, covers small capacities through nine by enumeration and gives an effective large-capacity estimate with a local hypothesis. Six finite lattice thresholds have independent counts. Changing lattice basis alone cannot constrain the unrestricted order types.

Both general questions remain open. This adds only erdos_107_160/ and leaves existing checkers alone.

## Evidence

The bounds above have written arguments for review. The finite results are VERIFIED by the following three replays.

~~~sh
cd erdos_107_160
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
~~~

All produced identical certificate bytes, SHA-256 f775915fa7d15706a2b7fcf47e10965978d3f532210994b4e32eca7141ed0134. The independent checks include all 472,040,802 directed progressions modulo 21,727 and all twelve board counts. Seventeen mutations were rejected. The asymptotic estimates require mathematical review. I used AI assistance for the research, derivations, implementation, checking and writing. No human verification is claimed.

## Comparison and credit

I checked the problem discussions, papers on ordinary and empty polygons, recent heptagon preprints, symmetric progressions, finite interval records and modular products. The closest inputs are the [symmetric-pair construction](https://github.com/1337isnot1337/solved-conjectures/blob/c41a0102a8a2773ef101881db4fe7e5c50c23e9d/results/ruzsa-slow-bases/endpoint/coloring.md) and [circular reduction](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-szekeres-ordered-cluster-profiles/ARBITRARY-SLOPES.md) in [Cinna Davis's project](https://itsdavis.com/). The [study](https://github.com/Foundation-0/incentre-lattices/blob/23f529d172678822ad71f62621f0a390c60dda9f/erdos_107_160/README.md) gives the references and credits, including the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) interval data. I make no priority claim.
