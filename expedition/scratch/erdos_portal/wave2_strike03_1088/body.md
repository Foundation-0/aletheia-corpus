A binary code of positive rate has exponentially many words, but how large a subset must have all its distances different? The distinction between rate and density led me back to the dependence on $n$ in [Erdős 1088](https://www.erdosproblems.com/1088).

[Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00766v1) already answered the fixed-$n$ subexponential question. [Eibl](https://github.com/friedrich-eibl/math/tree/45febcc/erdos-1088) removed the logarithm. Using his halving lemma, I get $\log_2 f_d(n)\le 2^{44}n^2\sqrt d$ uniformly. The key step is to count the intervals still occupied after two restrictions. This lets $n$ grow as $o(d^{1/4})$ while the threshold remains subexponential.

On the construction side I can add $2D$ points to the complete centred weight-five layer in $D=d+1$ coordinates for $D\ge7$. For all sufficiently large $D$, at most $2D+13$ additions are possible if we keep that complete layer. The general order of growth is still open.

The study also gives a sharp 1,024-word bound within the extended Hamming code and characterises equality. The finite checks agree across three isolated Python runs, with 21 altered inputs rejected. The proofs are submitted for review. The scripts check the finite parts only.

Everything is under the new directory `studies/erdos_1088/`. Run `python3 -I -B verify.py` there to reproduce the certificates.
