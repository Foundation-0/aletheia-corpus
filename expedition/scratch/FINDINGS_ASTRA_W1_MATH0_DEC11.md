# math0 #75 B2 · sharp four-vertex graph response · 11 Dec 2026
- Local only `feat/astra-w1-dirichlet-rayleigh` @ `d471df6c11af32f838f9a86783abd6075b315053` from origin/main `6992e1516f3a91c6cc20351e24bc614a7028d785`. No push or PR.
- All 55 in packages/graph-rayleigh-lean/VerifyAxioms.lean — Ring 1, Basic 5, Dirichlet 12, Extension 3, Connectivity 3, Rayleigh 9, Gram 4, Bounds 5, Sharpness 5, Extremal 3, Classification 3, Threshold 2.
- harmonic_extension and common_extension construct p,q,r with the same pins for G,G+H,mG+nH. Write E for energy and Δ=q−p. dirichlet gives E_G(q)−E_G(p)=E_G(Δ).
- rayleigh_gap and transfer give B=E_{G+H}(q)−E_G(p)=E_G(Δ)+D=form H q p. Strict iff a positive added edge has nonzero new drop. positive_iff_linked handles cuts.
- For m,n>0 put A=E_H(p), D=E_H(q), F=E_{mG+nH}(r)−mE_G(p), X=mD+n(B−D), Y=m(B−D)+n(A−2B+D), L=mnB², U=nAY−n²(A−B)².
- `classification` proves `Feasible m n A B D F ↔ Realized m n A B D F` where the criterion is `0 ≤ D ∧ D ≤ B ∧ B ≤ A ∧ B*B ≤ A*D ∧ (B = D → F = n*D) ∧ (m : Int)*n*B*B ≤ F*X ∧ F*Y ≤ n*A*Y - (n : Int)*n*(A-B)*(A-B)`. At t=n/m the gain is F/m.
- `dirichlet` gives `energy g q - energy g p = energy g (diff q p)`. `transfer` gives `energy (g ++ h) q - energy g p = form h q p`.
- `width_identity` gives XU−YL=n(n−m)²(B−D)(AD−B²). single_edge gives FX=L. extremal_pair and four_vertex_interpolation attain both endpoints and every rational mixture.
- `four_vertex_reduction` preserves the quadruple up to common scale. `four_vertex_threshold` proves `Realized 1 2 10 6 4 9` and excludes one interior since U−FY=2 scales quadratically.
- Law 4 — N0 classical Dirichlet/Rayleigh, N1 constructive formalization and synthesis in math0. No N2 priority claim. One contrast only, floating components allowed, A depends on the selected p. No full boundary-operator equivalence.
- Pure Init Lean 4.36.0 · locked lake build RC=0 · #print axioms 55/55 [] · leanchecker --fresh GraphRayleigh RC=0 · zero added proof holes, axioms or native evaluation.
- Independent Fraction oracle · python3 -I -B / -I -O -B / -I -B -W error all RC=0, byte-identical, 0 bare asserts. R4 PASS K3=512 K4=2187 seeded=64 witnesses=5 matched_pairs=12 mixtures=24 compressed=2275 · R5 PASS killed=16/16
SHA-256 of all 20 new files relative to packages/graph-rayleigh-lean/

    4af10df225de9bdde97315bdee84907d9c960d5be825172307229b777b792d3a  GraphRayleigh.lean
    3e39eedf76f107285f181c4253036f46340dfafc7f46497d37a4e247610dbf8e  GraphRayleigh/Basic.lean
    44f2a0473ec47db4ad6334644e8cf5fb59bfc0cd5b1877168869abac9124626e  GraphRayleigh/Bounds.lean
    36b261c9e0699d0143445297d7fc62a696ab048a7fa3bc734e58dcfdb54e7b25  GraphRayleigh/Classification.lean
    51e9b356fd4705a0a756c76bd48fa580923b56cfc16d71c8c80691c6960d34d1  GraphRayleigh/Connectivity.lean
    3476a2a8a23ade1184331d5efd48d7ec8639e37bc94ddcdc428f6d61810da885  GraphRayleigh/Dirichlet.lean
    cd5976c0b367ccc9fc7709351607a8aa6d8b68da1cf850b39d1b4fb3d50fb894  GraphRayleigh/Extension.lean
    618e07d503c3a8f5a596eaabe2f0d6eaf200555486e3b29634998ffe214caef0  GraphRayleigh/Extremal.lean
    e3cc4d6709a5121f879aa65524e09df0c360a91491e09040fbee7f4cd7e2eaff  GraphRayleigh/Gram.lean
    43a917127b528d31ab4e9b3f4dec6aff12c34fd73bacf68e0504f73781ccb370  GraphRayleigh/Rayleigh.lean
    e9886cf90acea181b3bce22d4012718e82b1ca05f3bd1b51f2edb2b179b4add1  GraphRayleigh/Ring.lean
    26f820d339d0b6d797aecf82a588ac51d8e87403306edeae609bbe22cd3ee3f7  GraphRayleigh/Sharpness.lean
    c884ab4ad84f1cea8ae5b58189a9fc218bfd6b063d9eab779f26d601987cc316  GraphRayleigh/Threshold.lean
    48692070387a62215f59233ac9da6bb9a520b73c443e6b2bcb42b90f82f565d3  README.md
    6715c761ccf0f87ae99c5387aee17836c74fba62d67fb86a035031f2a3c95efb  SHA256SUMS
    2a1c2a30f8c17ab4bda73392575c0f7ebe2b1abb83ebcd8cfb07471ac1e29dfc  VerifyAxioms.lean
    edb44f00c0e5669c0ca133f5e236605cde61b36fc474db4ff4055a227cf3de11  lake-manifest.json
    0fffb3f9a796dee84dc663f8e3d32a945b94a7e8a82a1e854513c808c9dc83cd  lakefile.toml
    582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
    147a91e463d9d48b05a3a1bf6bb008d017dc49ff642b69a5147f8d0aaddc81b5  test_rayleigh.py
