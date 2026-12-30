# CANDIDATE — Prior-art ledger (what was actually read, and how)

Reading-status legend: **V** = text read verbatim in this sprint (fetched HTML/PDF text, or a file in a public
repository); **S** = seen only through a model-extracted summary of a fetched page (treat as secondhand);
**R** = recalled bibliographic fact, not re-fetched this sprint. Novelty tags in the certificates follow this ledger:
anything not backed by a **V** entry defaults to `N0`.

| Source | Status | What it establishes for this study |
|---|---|---|
| A. G. Munné, A. Nemec, F. Huber, *SDP bounds on quantum codes*, arXiv:2408.10323v2 | **V**: abstract, Sec. 1–8 up to Thm 22 / Eq. (145); the introduction's roadmap and contributions paragraph. **Not read**: Sec. 9 body, App. B | Introduction (verbatim): the SDP refutes ((7,1,4))₂ (Sec. 9.1, Lovász bound, certificate in App. B), ((8,9,3))₂ and ((10,5,4))₂ (Sec. 9.2, Obs. 25). It "can lead to tighter bounds than the 'enhanced' quantum linear programming bounds that include the shadow inequalities by Rains … which do not recover our results." Example 11 / fn. 10: ((4,1,3))₂ is already excluded by LP+shadow. |
| MNH certificate repository `github.com/ganglesmunne/SDP_bounds_for_quantum_codes` | **V** (README.md and `certificate_8.ipynb` read through `gh api`; pickles **not** unpickled) | The ((7,1,4)), ((8,9,3)) and ((10,5,4)) certificates are numpy **pickles** (`inf_cert_7/8/10`). The notebook checks them by floating-point residuals ("maximum violation constraints" via `abs`) and `np.linalg.eigvals(Y.astype('float'))`. **They are float-checked, not exact-rational.** The later exact certificates supersede these numerical results. |
| A. Rigby, J. C. Olivier, P. Jarvis, *Heuristic construction of codeword stabilized codes*, PRA 100, 062303 (2019), arXiv:1907.04537, **Table III** (max K of ((n,K,d)) codes, n ≤ 15) | **V** for rows n = 2–7, 10, 11 (pdftotext lines in the earlier session); other rows **S** | n=6: d=3 → 2, d=4 → 1; n=7: d=3 → **2–3**, d=4 → 0–1 ("A": [[7,0,4]] excluded by CRSS Sec. 7); n=10: d=3 → **24**, d=4 → **4–5**; n=11: d=3 → **32–53**, d=4 → **4–7**, d=5 → 2. Unmarked upper bounds = LP bound (YALMIP, floating point). Also reports GA-found ((13,18,4)) and ((13,20,4)) codes. |
| codetables.de, `QECC.php?q=4&n=…&k=…` (Grassl) | **V** (12 pages fetched: [[11,2]], [[11,3]], [[12,4]], [[12,5]], [[13,5]], [[13,6]], [[14,7]], [[14,8]], [[15,8]], [[15,9]], [[16,9]], [[16,10]]) | **Stabilizer** bounds only (e.g. [[11,2,4]] exists and is optimal; [[12,4,4]]). Never used as a general-code bound here. |
| Yu, Chen, Lai, Oh, *Nonadditive quantum error-correcting code*, arXiv:0704.2122 (PRL 101, 090501 (2008)) | **V** (abstract + v1 HTML) | ((9,12,3))₂ nonadditive code: K_max(9,3)₂ ≥ 12. |
| Yu, Chen, Oh, *Graphical quantum error-correcting codes*, arXiv:0709.1780 | **R** | ((10,24,3))₂ nonadditive code: K_max(10,3)₂ ≥ 24 (matches Rigby Table III row n=10 = 24, **V**). |
| E. M. Rains, *Quantum shadow enumerators*, IEEE TIT 45, 2361 (1999), quant-ph/9611001 | **V** (abstract only) | Shadow inequalities S_j ≥ 0 (qubits). The general-q form used here is re-derived from scratch (report §2.3) and machine-checked. |
| E. M. Rains, *Nonbinary quantum codes*, IEEE TIT 45, 1827 (1999) | **R** | Quantum Singleton K ≤ q^{n−2(d−1)} for general codes. |
| F. Huber, O. Gühne, J. Siewert, *AME states of seven qubits do not exist*, PRL 118, 200502 (2017) | **R** (cited as Ref. [31] in MNH, **V** reference list) | No ((7,1,4))₂ (pure 7-qubit 3-uniform state). MNH fn. 3: "the original proof … does not make use of mathematical optimization." |
| F. Huber, M. Grassl, *Quantum codes of maximal distance and highly entangled subspaces*, Quantum 4, 284 (2020), arXiv:1907.07733 | **V** abstract; **S** Tables 2 and 3 (qutrit/ququart QMDS rows, e.g. [[4,0,3]]₃, [[6,0,4]]₃, [[6,2,3]]₃, [[8,4,3]]₃, [[10,4,4]]₃) | Qutrit QMDS existence used only for lower-bound context. We did **not** verify verbatim whether ((7,2,4))₃ or ((9,16,4))₃ nonexistence already appears there → both default to `N0`. |
| D. Gottesman, PRA 54, 1862 (1996) | **R** | [[8,3,3]] generators XXXXXXXX, ZZZZZZZZ, IXIXYZYZ, IXZYIXZY, IYXZXZIY (re-checked by the verifier: distance 3, exact enumerators). |
| Gijswijt, Schrijver, Tanaka, JCTA 113, 1719 (2006) | **R** (MNH ref. [23]) | Block diagonalisation of the Terwilliger algebra of H(n,q), used for the (a,k) blocks. |
| `math0` PR #508 (companion d=2 study, d = 2 binary) | internal | Disjoint parameter range (d = 2, q = 2); no overlap with any certificate here. |

**Audit update.** [Anglès Munné and Huber, arXiv:2603.19901, §§4.1–4.2](https://arxiv.org/pdf/2603.19901#page=9)
and their [general-code data](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/tree/main/cerf/general)
provide exact Q(√3) certificates for the two MNH Observation 25 cases. Their Table 4.1 gives
42 for binary n = 11, d = 3, compared with the historical LP threshold 53.
[Huber–Grassl, p. 13](https://arxiv.org/pdf/1907.07733#page=13) treats qutrits in Table 2
and ququarts in Table 3. Neither table gives the two general qutrit non-QMDS thresholds.
No priority claimed. N0 = 23, N1 = 0, N2 = 0.
