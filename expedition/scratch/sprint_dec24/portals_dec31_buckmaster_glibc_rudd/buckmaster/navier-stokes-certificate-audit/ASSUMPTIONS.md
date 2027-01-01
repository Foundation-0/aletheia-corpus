# Standing assumptions

These facts are used and not proved. If one of them fails, the statements that use it say nothing about the computation. The exact statements, with sources, are in `Audit/Common/Assumptions.md` and `Audit/Common/Sources.md`.

Evidence classes:

- **specification**: a standard or the documentation of the maker;
- **source**: the public source code of the version used; it says what that version does, not what is promised;
- **tested**: checked on the values that occur in one complete computation with the data of the certificate, called "the computation checked" below and "the certified run" on the pages ([CUDA.md](CUDA.md) describes it);
- **measured**: rests on tests or measurements that do not cover all values, or on a record of the computation.

Versions: CUDA 13.0.1, PyTorch 2.9.1 (CUDA 13.0 build), NumPy 2.5.5, python-flint 0.9.0 with FLINT 3.6.0, Triton 3.5.1, Python 3.13.5, GNU C library 2.39, NVIDIA H200 cards, Intel Xeon Platinum 8592+ processors. Entries of class *source*, *tested* or *measured* hold for these versions only.

| group | assumption | evidence | used in |
|---|---|---|---|
| arithmetic | +, −, ×, fused multiply-add, ÷, square root of doubles are exact results rounded once, in the named direction, on card and processor; underflow is gradual | specification (IEEE 754, CUDA guide) | all stages |
| arithmetic | integer operations of 32, 64 and 128 bits are exact modulo the word size | specification | exact integer matrix products, elimination |
| compiler | the program's kernels execute the written operations in order; no product and sum are merged | specification (compiler option), with a test in the program | all kernels |
| compiler | no compiler option enters through other environment variables | measured (record of the computation) | all kernels |
| card | threads, shared memory, barriers, atomic operations and streams behave as documented | specification | kernels |
| card | memory returns what was written | specification (error correction), with a test in the program | all card stages |
| card | the mathematical functions of CUDA, called through PyTorch, have a relative error of at most 3.1u (`exp`, `log`, `log1p`, `cosh`) or 5.1u (`sin`, `cos`, `tan`, `asin`, `acos`, `atan2`, `pow`, `hypot`), with u = 2⁻⁵³. These are the figures of NVIDIA's error table, counted from the exact value. For `log2`, used only by the range monitor, an absolute error of at most 1 + 2⁻²⁰ is assumed. The errors of complex functions follow from them and from the arithmetic | no guarantee: NVIDIA states that its table comes from tests. Tested for the computation checked, in all stages named here ([CUDA.md](CUDA.md), section (b)): all 222 work units passed, with about 2.3·10¹³ values, and every finite value is within the error that its line allows. 1,479,624 values that are not finite, all at `holds/covers.py`, line 211, were accepted without a comparison; the program does not use them | `bounds_second_model`, `holds`, `cell_models`, `defect_projected`, `norms`, `defect`, `adjoint`, `second_model` |
| card | a complex product with a factor 0, 1/2, 1, 2 or i, formed entry by entry by PyTorch, is exact | source; not tested | `cell_suprema`, `leaves` |
| card | the modulus of each of the twelve smallest complex numbers is positive | tested | range monitor |
| libraries | PyTorch's entrywise operations, sums, maxima and divisions round as stated on the pages | source; partly specification | card stages |
| libraries | cuBLAS: each real number of a product satisfies the error bound of a sum of products ([CUDA.md](CUDA.md), section (c)), and no diagonal entry of the products at `holds/enclosures.py`, line 741, is negative | no document. Tested for the computation checked, in two ways ([CUDA.md](CUDA.md), section (d)): the repetition on the card passed for all 108 work units; the comparison in ball arithmetic on processors passed for all 108 as well, with about 1.2·10¹³ numbers checked, none failed and none undecided (the sign at line 741 is tested by the first check only, where it does not follow from the inequality) | `bounds_second_model`, `cell_models`, `holds` |
| libraries | Triton's product of 8-bit integers with 32-bit sums is exact while no partial sum overflows | source and specification | exact integer matrix products |
| processor libraries | NumPy's matrix products (`@`, `einsum`): each entry is a sum of rounded products in some order, and a complex product comes from four real ones | source; not tested | `weights` and other steps on the processor |
| processor libraries | functions of the C library: sine, cosine, tangent, their inverses and powers have a relative error of at most 3u, `log`, `log2` and `cosh` of at most 5u. `math.hypot`, which is Python's own code, errs by less than one unit in the last place. For powers the same arguments give the same bits in two processes | the manual of the library, whose figures are measured and not guaranteed (for `tan` and `atan2`: comments in its source). Tested for the computation checked ([CUDA.md](CUDA.md), section (b)); for one line derived from the source. `math.hypot`: documentation of Python; not tested. Equal bits: record of the computation | data checks, `cell_suprema`, `bounds_second_model`, `holds`, `cell_models`, `defect_projected`, leaves and others |
| processor libraries | NumPy: the square of an array is one rounded product; other powers, `hypot`, sine, cosine, `arccos` and `arctan2` have a relative error of at most 3u, the modulus of a complex number of at most 3.25u, `cosh` and `log2` of at most 5u | source for the operations carried out. The accuracy of the functions called rests on the manual of the C library, or, for the vector routines (powers, `arccos`, `arctan2`, `cosh`, `log2`), on no document. Tested for the computation checked ([CUDA.md](CUDA.md), section (b)), except the modulus of a complex number, which rests on the source alone | `weights`, `exterior`, `bounds_second_model`, `holds`, `cell_models`, `defect_projected`, `norms` and others |
| processor libraries | the length of a vector formed by NumPy (`numpy.linalg.norm`) has the error of a rounded sum of squares and a root; the modulus of a complex number in PyTorch has a relative error of at most 5.1u | source and documentation of the libraries called; not tested | `defect_projected`; `ranges`, `holds` |
| processor libraries | NumPy reports underflow and overflow in the operations that the range monitor watches | source; partly specification | `weights`, `exterior` |
| processor libraries | every Arb ball contains the exact result, and a comparison is true only if it holds for all points | specification (FLINT) | geometry, tables, final inequalities |
| Python | exact integers and fractions; conversion to double is to nearest; process pools keep order and values | specification and source | host computations |
| glue | files, caches, streams and processes hand on the right objects unchanged; nobody edits data, program or output folder during a run | taken for granted | all stages |

One point of the glue deserves mention. The program does not itself guarantee that at most 65,536 rows enter one pass of the elimination. On the data of the certificate this holds by a count of the sizes ([LIMITS.md](LIMITS.md), section 0).

That no failure report of a card is lost is not taken for granted. It follows from reading the program. While kernels run on several streams, Python writes its own reports to a second memory word (`arith/residue_product.py`, line 390), and only the kernels, by atomic operations, set bits in the first. The program tests both words.

In Lean none of these facts is an axiom. They enter as hypotheses of the theorems.
