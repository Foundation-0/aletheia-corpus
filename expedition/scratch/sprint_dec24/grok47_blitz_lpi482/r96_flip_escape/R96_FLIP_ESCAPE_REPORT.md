# [PARTIAL/FRAGILE] R96 drops to R95 over F₂. No integer escape found

The binary reduction is verified. The negative lifting result covers tested vertices only.
No R≤96 candidate passed unrestricted Witt-1, so there was no input for Witt-2 or integer synthesis.
No 5×5 integer file is claimed.

## Reproduction

Run `bash reproduce.sh` here with Python 3, GCC and G++. CPU only.
The script uses the sibling Round-4 census loader and solver, and the ASTRA121 control JSON.
The archive is `../../vibe_swarm_grok47_pisot_witt_fmm/astra_f2.npz`.
All factors here use row-major A, B and output C after transposing the archive's third mode.
An .in file starts with term count and mode sizes, followed by three bit masks per term.

## Seeds and control

For every cell let S be the unsigned product count and T the multiplication tensor.
Both seeds have S mod 2 = T everywhere. The full Jacobian J allows changes at zeros too.
We test JY = (S−T)/2 mod 2, equivalent to lifting F+2Y modulo four.
A dual certificate selects rows summing to zero on J with odd carry sum.
The Python check contracts each certificate independently. Sizes depend on elimination order.

| seed | errors | pairs by leg | rank J | nullity | certificate cells | carry sum |
|---|---|---|---|---|---|---|
|555|0/15625|5,22,6|6836|364|828|109|
|445|0/6400|9,2,18|3269|259|351|43|

On 445 the C engine replayed ordered pairs (57,52), (59,57), (59,58), (60,56)
sharing leg 2. Ranks were 3269,3270,3270,3266,3263. The augmented rank gap
was 1,1,1,1,0. All five states had maximum 8 and three cells ≥8.
`check.py` checked parity against the endpoint and verified the existing ASTRA121
integer lift with Python integers, 0/6400 errors, 55 entries of magnitude two.
This was a replay using the known lift. The control took under one second.

## Ten walks

Seeds 2027–2036, 300000 steps each. Runs 0 and 1 use ordinary flips and reductions.
Even runs sample uniformly from directed flips. Odd runs sample six candidates with
a penalty for recent pairs, high counts, maximum overlap and total volume, plus cyclic noise.
Runs 2–9 also split a factor using another term's factor and flip immediately.
Runs 4–9 favor splits whose XOR already occurs. Detours time out after 150 moves.
A double match merges by XOR. After a drop the lower term count becomes the new base.
The 26190 split attempts yielded 18352 returns by reduction, 1595 with identical ordered factors.
Timeouts restore the base. No sampled bridge removed the rank gap.

| terms | visits | distinct | min max S | min #≥8 | scheduled tests | distinct tested | sampled rank J |
|---|---|---|---|---|---|---|---|
|95|454157|443810|8|2|1894|1894|6773–6801|
|96|1384581|1365716|6|0|5855|5846|6815–6871|
|97|1161272|1155602|6|0|4808|4808|6871–6931|

Counts include seeds and restored states. `count.cpp` compares sorted multisets exactly,
without quotienting basis changes. In total 2965128 distinct vertices were visited.
Tests run every 240 steps, at drops, and every 20 steps when R≤96 and no cell reaches 8.
Every scheduled augmented rank gap was one. Minima of J are sampled, overlap minima exhaustive over visits.

## Witnesses and interpretation

Runs 0,2,6,8 first dropped at steps 74263,24230,29652,146105 respectively.
No R94 occurred. All four drop files independently pass 15625 binary checks.
`path.py` shortened run 0 by tracing needed terms back to earlier co-occurrences.
`path95.json` gives 49031 ordinary flips then a reduction on positions 66 and 59.
For each zero-based (i,j,t) XOR leg t+1 of j into i and leg t+2 of i into j
modulo three, keeping common leg t. Merge the final pair along its differing leg.
The resulting `short95.in` passes all binary checks but has rank J 6781
and a verified 895-cell dual with carry sum 105. No shortest-path claim.

A separate pass (`low.c`) tested **all 776** R96 visits with no cell ≥8,
including 46 already scheduled. All failed, with J ranks 6841–6860.
The maximum-six examples appeared during excursions from 95 back to 96.
For example `best_2230255289_40720.in` passes binary verification but has a
1007-cell dual with carry sum 157. See `witness.log` and the matching .cert.json files.

Thus maximum ≤6 is neither necessary (445) nor sufficient (555) for mod-four lifting.
A flip changes the tangent column space. The 445 carry enters that space even as its
dimension falls. On 555 even suppressing both eightfold collisions leaves independent
parity contradictions. Extra nullity counts homogeneous choices, giving no guarantee
for the inhomogeneous carry. The earlier local ASTRA121 report, section 4, also found
a common detector through radius three for 555, while 445 already lacked one at radius one.
These data give no component-wide obstruction or lower bound on integer rank.
