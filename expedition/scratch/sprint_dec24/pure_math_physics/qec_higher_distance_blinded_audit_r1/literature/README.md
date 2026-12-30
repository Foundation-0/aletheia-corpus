The PDF basenames in SOURCES.sha256 are arXiv IDs. The seven-digit identifiers
use the quant-ph/ prefix. Those checksums describe the versions consulted.
The PDFs and extracted text are unnecessary for verification and are omitted
from the audit archive.

The numerical inputs 8_9_3.json and 10_5_4.json come from the two general-code
data files cited in the verdict. Their order is identical to the source.
Each entry u + v z is stored as ["u","v"], with Julia // replaced by /.
Y contains the flattened row-major entries of the successive matrices in
lexicographic (a,k) order. C contains the coefficients of the KL rows.
The optional extra w is retained for provenance. check_prior.py eliminates
the row-sum coefficients directly, so the proof requires only Y and C.
