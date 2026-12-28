# Why the two fixed vertices fit

## Why is there room for 35 vertices?

A four-cycle has two opposite vertices with two common neighbours. Each pair can therefore spend at most one common neighbour in each of red, green and blue. The restriction applies separately in the three colours. A black edge obeys a different rule. Its common black neighbours must have no black edge between them.

Vertices 33 and 34 form a black edge. Their nine common black neighbours are 21, 22, 23, 27, 28, 29, 30, 31 and 32. None of the 36 pairs among the nine is black. The fixed pair also has one common neighbour in each of the other colours, all in the triple 24, 25, 26.

## Why rotate the colours?

Consider the permutation rotating each of eleven triples and fixing 33 and 34. If it preserved each colour, every edge from one fixed vertex to one triple would have the same colour. For either fixed vertex, the black edge between the two fixed vertices would then force every other colour degree to be divisible by three. In this witness each such degree is five.

There is a second, local obstruction. If both fixed vertices send the same square colour to all three members of a triple, that pair alone has three common neighbours in the colour. Every choice of two produces a square.

Cycling the three colours along with the vertices changes both counts. On the triple 24, 25, 26 the two fixed vertices send the identical sequence green, blue, red. Each colour uses one common neighbour. The construction can use that triple twice while keeping the common-neighbour count at its limit.

## Why does this help the search?

An edge between moving vertices, or between a moving vertex and a fixed vertex, has three positions under rotation. A single decision colours those positions either all black or in a cyclic order of the other three colours. The search handles 198 such decisions plus the edge between the fixed vertices. It tests all 595 edges when it scores the result.

The symmetry excludes a specific obstruction to this degree pattern. It does not exclude other valid colourings with different degrees or symmetries. The lower bound rests on checking the resulting matrix.

## Why is the next step harder?

For one new vertex, each proposed square-colour neighbour set must avoid every old pair sharing a neighbour of that colour. Enlarging such a set as far as possible gives 228 choices in each colour.

Even allowing overlaps across colours, every triple of maximal sets misses at least 48 of the 876 old black triangles. The new vertex would complete each missed triangle to a black clique. Extending this witness requires changing old edges.

## What family follows?

For any positive integer r, take r disjoint copies of the matrix and colour all edges between copies black. A red, green or blue cycle would stay inside a single copy. A black clique can use at most three vertices per copy. Thus

$$R(C_4,C_4,C_4,K_{3r+1}) \ge 35r+1.$$

This consequence makes no claim of a record for r greater than one. A further search can let a cyclic permutation rotate more square colours, subject to consistency on short edge orbits. For example, an edge fixed by a rotation of all square colours must be black. The exact witness and the one-vertex test can be reproduced with the files in `deliverable/`.
