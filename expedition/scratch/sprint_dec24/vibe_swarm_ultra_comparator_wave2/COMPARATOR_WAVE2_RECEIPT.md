# Three exact proofs · verification receipt

The mathematical proofs cover all three quoted goals. Lean blueprints remain `uncompiled_source`.
* Finite entropy regularization holds from dimension 3, with a 4,096-cell obstruction in dimension 2.
* Seven independent circle parameters already exclude monochromatic copies with 16⁷ colors.
* The finite graph criterion holds at fixed carrier size, with a unary algebra in the converse.

The proofs cite 25 source lines in three blocks from `openai/math`. The T1–T4 review and independent audit record scope limits and negative controls.
Run both scripts from this directory with `PYTHONDONTWRITEBYTECODE=1` using `python3 -B`, `python3 -B -O` and `python3 -B -OO`.
All six runs passed with 0 B stderr, PYCACHE=0 and byte-identical stdout per script.
* `verify_comparator_wave2.py` produced 523 B, SHA-256 `35e0f9a1f51097cacd82e942e37ac6a65999dc780fb5e722d024e72cfda87117`.
* `verify_comparator_wave2_independent.py` produced 378 B, SHA-256 `e7bc0001e513f039f8334fd808d5b73e93c03eb12cea10840f2682dc2cc6d583`.

Verify the six deliverables and six upstream inputs with `sha256sum -c SHA256SUMS.txt`.
