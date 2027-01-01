# Fake projective planes

[Paper 07](../../papers/07-Fake-Projective-Planes.pdf) uses the arithmetic classification of fake projective planes. Two short enumerations check the partition in the paper and the last character calculation for pair 45. Both arguments also appear in the proof.

```sh
python3 -B verify.py
```

Run in this directory with Python 3 and assertions enabled. The program uses the standard library. Compare the output with [verify.log](verify.log).

## The fifty pairs

[cases.tsv](cases.tsv) follows the numbering of the classification table in the paper. The last column records divisibility of the canonical bundle by three. The program checks the row counts, verifies that each index occurs once, and recovers the four exceptions, 42 through 45. The classification and divisibility data are inputs.

## The last sumset

In the character plane over the field of three elements, a cap is a set containing no three collinear points. The program lists all 54 four-point caps and all signed sets with distinct unordered pair sums, including doubles. Six signed points would already require 21 sums in a group of order 18.

In the equality case, the two sign classes have a total of four points and avoid the cap. There are 216 configurations for each of the two size patterns. For every configuration the program forms the allowed sets of twists and checks that triples of total sign zero realize all nine characters. The geometric restrictions on the sections are proved in the paper.
