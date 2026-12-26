# W7-B · 20 December 2026
[Peel](SOP27_WHY_PEEL_W7A_SURPRISE_AND_SWIGLU_CIRCUIT.md) · [Results](w7b_results.json) · [Probe](scripts/probe_w7b_swiglu_and_muon_peel.py)
CPU only, offline, host_resource_guard minimum 12 GiB, aletheia-gpu Python 3.12.16.
R4 PASS with byte-identical JSON. AST found 0 bare asserts.
Guarded wall times were 45.515 s (`-I -B`), 55.634 s (`-I -O -B`) and 58.956 s (`-I -B -W error`).
JSON SHA-256 `bf334e7746f7036fe6db4da855b5fbb4f578082e2748b44bc73c20086a2e0ec7`
Probe SHA-256 `cf45636d3f6a529fe0aec51cfee5327fbfe854d7e71d39e88d08e4dccd5e8520`

W7-A prompts, 46 calls, 10,432 noninitial token-call pairs. Order is Qwen / Smol / Hone.
Value gains −0.36877391 / −0.19348899 / −0.02052241. Gate gains −0.02123513 / −0.03169730 / −0.00528163.
Frozen unit gains −0.39245993 / −0.22286893 / −0.02999529. Worst relative FD vector error <1.483e−5.
Held-out static top 1% captures 18.0 / 16.3 / 3.3% of gross opposition. Own trace beats both neighbors in 22/46.

V=512, d=64, L=4, two seeds, 200 updates. All eight baseline runs reproduce W7-A within 1e−12.
Full KL AdamW_std 0.00664366, AdamW_shell 0.00688878, Muon_std 0.00940941, Muon_shell 0.01438784.
Muon_shell head-only 0.00485777, blocks-only 0.00906886, L3-only 0.00325754, L3.V-only 0.00143075.
Muon_shell Hadamard 0.01440730, dyadic 0.01913669, group-16 0.00919121, Cathedral5 0.00985978.
Half LR reduces KL to 0.00471417 and clean accuracy to 0.31089. Optimal LR and radius remain OPEN_BOUNDARY.
