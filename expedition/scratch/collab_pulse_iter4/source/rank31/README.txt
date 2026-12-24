Two rank-31 certificates for the small Davenport constant of E₂ × C₃ʳ
Andreas Volkmann | 15 December 2026
https://doi.org/10.5281/zenodo.25222814

Result
------
The two indexed lists prove the lower bound 73 for the small Davenport
constant of E₂ × C₃³¹. The note includes an upper bound and propagation,
giving d(E₂ × C₃ʳ) = 2r + 11 for all r ≥ 31. The smallest rank at which
the upper value occurs remains open. See the note for the generalization
to Eₛ × C₃ʳ and for references.

Reproducing the checks
----------------------
Extract the whole archive, enter the rank31 directory, and use Python
3.10 or later. No third-party Python packages or network access are needed.

    python3 verify_all.py

This checks the archived SHA-256 digests, compares the data in the
original program with A.json and B.json and the typeset source table,
runs both verification programs, and compares their output to the logs.
The two programs can also be run separately with assertions enabled.

    python3 independent31.py
    python3 Davenport_Rang31.py

independent31.py implements the prefix search and order recurrence on
page 2 using only the two JSON files. Davenport_Rang31.py is the original
German-language program dated 13 December 2026. Its two checks use
different parameterizations and group product calculations. Each list
gives 298 nonempty neutral selections and 14,415 orders of noncentral
positions. Zero orders give the identity. The shortest nonempty neutral
selections have lengths 9 and 12 in A and B respectively.

Data and sources
----------------
Each JSON object contains r = 31, a 73 by 35 array named "coordinates"
and a parallel array of 73 entries named "height". Pair row i with
height i. The row at array index 0 is position 1 in the note. Entries
are residues modulo 3. Identical rows at different positions are counted
separately. The symplectic pairs use coordinates 1,2 and 3,4 in one-based
numbering. The final digit of each string on page 4 gives the height.

Volkmann_Davenport_Rank31.pdf is the complete four-page note.
To rebuild it, run pdflatex main.tex twice with coordinates.tex beside
main.tex. A standard TeX Live installation with Latin Modern suffices.
Newly compiled PDFs may differ in metadata, font versions and file hashes.
original-check.txt and independent-check.txt are the recorded outputs.
SHA256SUMS covers all files except the checksum list itself.

OpenAI's ChatGPT assisted with the mathematical search, code, computational
checks and preparation of the note. No external peer review is implied.

All rights reserved – permission for scientific verification
------------------------------------------------------------
© 2026 Andreas Volkmann. Permission is granted to read and download the
files, make the local copies needed for scientific verification, and run
the supplied verification programs for that purpose. All other rights
are reserved. Nothing in these terms limits uses permitted by applicable law.
