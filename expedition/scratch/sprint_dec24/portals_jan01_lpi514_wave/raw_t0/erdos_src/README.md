# A linear bound for monochromatic sublattices

Jacob Budnitz, 1 January 2027

*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Paper](manuscript/erdos-1183-i.pdf) · [LaTeX](manuscript/erdos-1183-i.tex) · [Formal verification](manuscript/verification.txt) · [Online reader](https://jacobbudnitz.com/lean-verification/erdos-1183-i.html)

The paper resolves the order of growth in [Erdős–Ulam problem 1183(i)](https://www.erdosproblems.com/1183). The upper bound applies to every monochromatic family closed under both union and intersection. The long finite construction is proved in the accompanying Lean project.

## Read and check the proof

The [erdos-1183-i directory](erdos-1183-i/README.md) contains the verified modular project. Its files, including the technical guide, source reader, validation programs, logs and checksum list, are preserved exactly. The manuscript and its TeX source are in the separate manuscript directory. The blue source links in the paper open the online reader. For offline reading, open [erdos-1183-i/1183-lean.html](erdos-1183-i/1183-lean.html). Its Guide link opens the original technical guide.

Run these commands from the directory containing this file to verify the project files with Python 3.

    cd erdos-1183-i
    python3 validation/verify.py --integrity-only

Follow the [project instructions](erdos-1183-i/README.md) for a Lean build, statement checks, independent replay or regeneration of the [single-file proof](erdos-1183-i/single/Erdos1183i.lean). The additional results, including the optimal paired slope and the canonical interval costs, are in the modular project. The [evidence summary](erdos-1183-i/evidence/README.md) describes exactly which artifacts were checked, the resources used and the limitations of the comparison.

The separate SHA256SUMS at the top level lists every file in the distribution except itself.
