# Explicit schemes for 8 formats (release 1)

This release submits explicit bilinear schemes for 8 formats to the Matrix Multiplication Catalog. Each count in INDEX.tsv is lower than the best the catalogue showed for that format and field on the day of filing, and lower than every count in its open submissions read that day. No optimality is claimed.

**Files.** One scheme file per format; INDEX.tsv (format, field, count, the count it improves on, file, sha256); SHA256SUMS; LICENSE; NOTICE.

**Encoding.** The JSON form of this catalogue's README: sparse u, v and w, with w column-major; one file per format; exact integer or rational coefficients. The field column gives where each scheme holds, from its denominators.

**Check.** Each scheme was checked exactly: the sum of its rank-one terms equals the matrix multiplication tensor entry by entry, in integers after clearing denominators; each file was then re-read in this catalogue's form and checked again. These checks were written and run independently of the search, with Claude Code (Anthropic).

**Origin.** The schemes were found by a computer search run with Claude Code (Anthropic). Each one uses a published explicit <2,3,4>:20 scheme from Perminov's FastMatrixMultiplication collection (a serendipitous-base scheme, arXiv:2606.02480) as the outer algorithm of a block recombination, with block sizes chosen separately on each axis, not necessarily equal; each of its blocks is an explicit scheme from Perminov's collection, or a direct sum of such schemes. This extends the uneven block recombination of Lacelle (arXiv:2606.13408, as implemented in this catalogue) from Strassen's scheme to another outer scheme. This text was prepared with Claude Code (Anthropic).

**Credit and licence.** Submitted by Aviv Orly. The scheme files are released under CC BY 4.0.
