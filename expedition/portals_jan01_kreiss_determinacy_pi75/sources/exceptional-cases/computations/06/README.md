# Coadjoint varieties of exceptional type

[Paper 06](../../papers/06-Coadjoint-Varieties.pdf) uses finite calculations for exceptionality, generation and periodicity. In type E₈, generation and periodicity require different arguments. The generation certificate reaches all 240 targets using the four rules of §7. The period calculation uses three cancellations in addition.

Run the commands from `computations/06` on a Unix system with CPython 3.12. All dependencies are in the standard library. Keep assertions enabled. The [recorded runs](logs/) used Python 3.12.3.

## Start with the coefficients

```sh
python3 -B subset/forest8.py 8
```

This compares the matrices in [Appendix B](subset/appendix-b.tsv) with the coefficients used in the E₈ calculation. It also checks the adjacent-degree graphs against all 120 positive roots. The [reference output](subset/forest8.log) reports 93 arrows for M, 45 for N and 2,695 edges in 2,661 graphs. The [supplementary checks](subset/README.md) describe the inputs and give the corresponding tests for the smaller ranks.

## Representations and exceptionality

| Command | What it checks |
| --- | --- |
| `python3 six.py 6` | The block in type E₆ |
| `python3 verify.py 7` and `python3 verify.py 8` | The Lie module calculations for each rank |
| `python3 blocks8.py 8` | The E₈ blocks and relations defined by [arrows8.cert](arrows8.cert) |
| `python3 product-check.py 8` | The extremal weights and distinguished lines in the product calculation. The proof of nonvanishing is in Proposition 6.1. |

For the full E₈ Ext calculation run all four parts. They use the bases and weight routines in [lie.py](lie.py), [modules.py](modules.py) and [simple8.py](simple8.py).

```sh
for i in 1 2 3 4; do
    python3 ext8.py 8 "$i" || break
done
```

Compare the final counts with [part 1](logs/ext8-1.log), [part 2](logs/ext8-2.log), [part 3](logs/ext8-3.log) and [part 4](logs/ext8-4.log). Timestamps and memory use vary between runs.

## Generation and periodicity

| Command | Expected result |
| --- | --- |
| `python3 full6.py 6` | [72 targets in E₆](logs/full6-6.log) |
| `python3 fullness.py 7` | [126 targets in E₇](logs/fullness-7.log), using [complete.cert](complete.cert) |
| `python3 replay-single.py 8` | [240 targets in E₈](logs/replay-single.log), using [single8.cert](single8.cert) |
| `python3 subset/period_final.py 8` | [21 constituents of J(15)](subset/period_final.log), from the empty set |

To reconstruct the E₈ generation certificate, run `python3 single8.py 8` in a working copy. This replaces `single8.cert` and replays the new list. Each line is one JSON instruction. Generation and replay share the representation routines.

For comparison, `python3 generate8.py 8` replays an earlier pair of certificates, `period8.cert` and `full8.cert`, with 17 and 1,246 two-degree steps respectively. The two E₈ checks in the table above use neither certificate.

## Recorded order of the weight calculations

### E6 and E7

In `full6.py` the first tensor closure of the rectangle contains 307 weights.
After adding the six extra inputs, the program takes tensor closure again.
Each of the next four passes uses the incidence variety for node 1, its
diagram reversal for node 6 and then tensor closure. This gives 3024 weights.
Of the 72 targets only `444` is missing. The final adjacent twist supplies it.

In `fullness.py` the initial set contains 145 weights. The stability test
succeeds after 632 instructions, with 840 weights known. The full record
in `complete.cert` contains 854 tensor steps, one instruction adding twists
of J, 12 successful tests on generating sets, 280 incidence outputs and
202 adjacent twists. The final 1712 weights include the 126 targets.

### E8 period

The first closure in `subset/period_final.py` uses the rectangle alone and
rules (R1)–(R3) with an empty set of dual indices. Once the 1397 weights
are known, the program adds the bundle inputs J(0) through J(14) and
disables adjacent twists. It uses only (R1) and (R2) for the subsequent
closures. At 1645 weights the only missing constituent of J(15) is
`77777(10)`. Each of the three cancellations in the paper supplies one
new weight, in order `11777(10)`, `2677(8)`, `1157(8)`. Taking closure
after each gives 1659, 1680 and 1713 weights, respectively. The last
closure supplies `77777(10)`.

### E8 generation

`single8.py` starts with the bundle inputs in order of block index and
then twist, placing J last. Each pass proceeds as follows.

1. Take the newly known weights within the input bounds in lexicographic
   order. For each, append the five tensor inputs in the order 1, 2, 7, 8, 88.
2. Visit all bounded weights known at the start of this pass in lexicographic
   order, trying first the downward and then the upward adjacent twist.
3. Test the remaining dual rows in the order 5, 7, 4, 6, 3, 2, stopping
   at the first row whose adjacent pair is still incomplete.
4. Process pending bundle and tensor inputs in order. Record each success
   immediately. Retain only inputs with unknowns in more than one degree.
5. Repeat the dual tests and stop at the first end of a pass at which
   all 240 targets are present.

A step counts only if it adds a weight or a dual index. The resulting
228 bundle steps, 3773 tensor steps, 10112 adjacent twists and six dual
steps are the instructions in `single8.cert`. Replaying them from the
empty set gives the same 14913 weights. The final count depends on this
stopping rule and order, since the run stops as soon as a pass reaches
all targets.
