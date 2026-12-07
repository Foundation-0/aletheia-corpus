# Round-2 Blinded Audit Report — S244 LatticeIsotropy (Peer B)

- **Target:** `track-s244-lattice-isotropy-v120-pi-defect/` (clean snapshot `s244_r2_audit`)
- **Date (UTC):** `2026-12-01`
- **Audit Mode:** Independent blinded read-only CLI inspection (static full read of all 16 files; shell & write tools disabled)

---

VERDICT: CONDITIONAL_PASS
SEVERITY_COUNTS: C=0, H=3, M=9, L=8
PROMOTE_TO_PUBLIC_RELEASE: NO

No critical soundness hole was found in source: there is no false proved theorem, hidden `sorry`/axiom, float computation, or undisclosed contradiction of the five stated scope boundaries in [README.md](README.md#L18) and [STRIKE1_RECEIPT.md](STRIKE1_RECEIPT.md#L55). Promotion is withheld for the naming, enforcement, Python-proof, and test-rigor conditions below — not for inability to run `lake`/`python3`/`sha256sum` in this session, which is recorded as unverified only.

**[CRITICAL]**

None.

**[HIGH]**

- [V720Covering.lean](LatticeIsotropy/V720Covering.lean#L588) `v720_global_covering_bound_exact`, [ChebyshevObstruction.lean](LatticeIsotropy/ChebyshevObstruction.lean#L1040) `v720_cov_double_minpoly_exact`, and \(\pi\)-named theorems in [V120Geometry.lean](LatticeIsotropy/V120Geometry.lean#L772): Lean names/headers suggest global \(S^3\) covering, \(\theta/\pi\notin\mathbb Q\), and minimality, but Lean contains no \(\mathbb R/\pi/\cos\) embedding, Niven bridge, \(H_4\) tiling, \(v600\) reflection invariance, or irreducibility proof. The README/receipt scope sections disclose this correctly; the source-level names do not.
- [FourDesignIsotropy.lean](LatticeIsotropy/FourDesignIsotropy.lean#L44) `HyperoctahedralShell4`, `zener_isotropy_iff_four_design:49`, `elasticQuartic:188`, `shell_quartic_sum:418`: the core predicate is only the scalar balance identity, admits the degenerate \(\alpha=\beta=0\) case, never defines the Zener ratio, and the general shell bridge assumes the full moment tensor in hypothesis `hM`. Only \(D_3/D_4\) discharge `hM` computationally at lines 463--493.
- [FourDesignIsotropy.lean](LatticeIsotropy/FourDesignIsotropy.lean#L1053) `e8_240_four_design_zener_isotropic` and [FourDesignIsotropy.lean](LatticeIsotropy/FourDesignIsotropy.lean#L1843) `leechAlpha`/`leechBeta`, `leech24_four_design_zener_isotropic_from_golay:1854`: Lean E8 lacks `twoE8Shell` nodup and a total odd-moment tensor theorem; Lean Leech \(\alpha,\beta\) are hard-coded Conway--Sloane formula definitions, not a moment sum over 196560 vectors. Python supplies the explicit Leech construction and the docs disclose the SPLAG/Python split, but `partB_all_n_four_design_zener_isotropy:1877` bundles a weaker Lean statement than its name implies.

**[MEDIUM]**

- [VerifyAxioms.lean](VerifyAxioms.lean#L6): 237 bare `#print axioms` commands cannot fail elaboration if `Classical.choice`/`sorryAx`/`Lean.ofReduceBool` appears. Enforcement exists only in live parsing at [verify_strike1.py](verify_strike1.py#L1178); `--static-lean` mode skips axiom output.
- [V120Geometry.lean](LatticeIsotropy/V120Geometry.lean#L742) `v120_tetrahedron_covering_cosSq_exact` and `v120_circumcenter_global_optimality:754`: Lean proves a single deep-hole witness, not a \(\forall x\in S^3\) covering upper bound or Delaunay-cell equivalence. The Python 600-cell enumeration and classical Coxeter step are correctly disclosed as separate.
- [V720Covering.lean](LatticeIsotropy/V720Covering.lean#L693): no combined 720-element list, length-720 theorem, or disjointness/nodup for lifted \(V_{120}\cup V_{600}\); the cone theorem also covers only `ZPhiSqrt2.nonneg` coefficients and does not state nonnegativity of the winning dot product needed for the \(\cos^2\) reading.
- [FourDesignIsotropy.lean](LatticeIsotropy/FourDesignIsotropy.lean#L498) `dnMoment4`/`dn_all_n_zener_and_uniqueness_d4:724` and `v120_four_design_zener_isotropic:934`: all-\(n\) \(D_n\) results are about the model sum, never identified with `shellMoment4 (dnRootList n)` for general \(n\); \(V_{120}\) has no packaged full-tensor/directional quartic theorem, and spherical-design degrees 1--3 are absent throughout.
- [verify_strike1.py](verify_strike1.py#L362) `verify_cheb_nonintegral_qphi` and [verify_strike1.py](verify_strike1.py#L946) `verify_v720_mod151`: Python checks only \(q\le30\) / \(q\le24\). The all-\(q\) obstruction is Lean-side, so Python alone does not justify the universal wording.
- [verify_strike1.py](verify_strike1.py#L964) `arctan_bounds`/`cos_bounds`/`verify_angle_enclosure:983`: no in-code check that alternating terms decrease or that cosine bounds are positive before squaring, and caller-supplied `pi_bounds` are not validated. The production call is sound for the used arguments, but as an exact proof it relies on an external calculus fact.
- [verify_strike1.py](verify_strike1.py#L738) Leech completeness and [verify_strike1.py](verify_strike1.py#L914) `verify_v720_certificates`/`verify_v720_witness_and_cone:1009`: Leech “all minimal vectors” uses the external Conway--Sloane characterization rather than a lattice basis/closure proof, with an unjustified-in-general magic term at line 745 that happens to contribute 0; Part C Python checks basis cones plus 255 samples and does not itself verify chamber decomposition or \(S^3\) tiling. Lean supplies the cone decomposition, so this is a Python-standalone gap.
- [test_strike1_r5.py](test_strike1_r5.py#L101): a substantial minority of negatives are knob tautologies that falsify injected expected parameters rather than mutated data — e.g. `V120_KISSING`, `V600_CELL_PENTAGONS`, `B_V120/E8_MOMENTS`, `MOD151_*`, `C_*` — and core symbols including `QPhi/QPhiS2.inv`, `frac_inv(0)`, builders, and length-mismatch paths in [verify_strike1.py](verify_strike1.py#L248) have no direct negative tests. Unprobed vacuous cases include `q_max=0`, Golay row \(-1\), quadratic \(a<0\), and \(V_{120}\) over-count 121.
- [test_strike1_r5.py](test_strike1_r5.py#L52): five of six `test_*` functions require non-fixture `mod`/`vpath` arguments, so `pytest` collection errors instead of running them; Leech negatives bypass `build_leech_min_vectors` via `vec_builder`, and Lean-live tests use a fake `mk_runner`, leaving `default_run_cmd` at [verify_strike1.py](verify_strike1.py#L1132) uncovered. Also, [STRIKE1_RECEIPT.md](STRIKE1_RECEIPT.md#L42) inaccurately says 17250 Leech odd monomials are “computed directly”; [verify_strike1.py](verify_strike1.py#L799) proves vanishing by sign-flip invariance and directly sums only three monomials.

**[LOW]**

- [ZPhi.lean](LatticeIsotropy/ZPhi.lean#L113): no exported `conj_add`/`conj_mul`/`norm_mul`; `ZPhiSqrt2` has no conj/norm definitions outside `mul_eq_zero:1519`.
- [README.md](README.md#L13): “positive-entry” should be entrywise nonnegative; `certMatrix_D0_nonneg_and_tight:389` has exact zeros at tightness.
- [V720Covering.lean](LatticeIsotropy/V720Covering.lean#L14): header says 7 orbits with a 192 term, while code defines eight lists `Orbit1…Orbit7b:172` and proves \(24/64/64/64/96/96/96/96\) in `v600_orbit_sizes_and_card_600:177`.
- [ATTRIBUTION.md](ATTRIBUTION.md#L7): prior-art separation is otherwise honest, but primary Golay, Leech, Chebyshev, Gauss-lemma, and Machin/Taylor sources are not cited.
- [test_strike1_r5.py](test_strike1_r5.py#L1): unexplained internal `_r5` suffix and `strike1` codename filenames remain, although no host paths, usernames, `TODO/FIXME`, or agent/model names were found.
- [test_strike1_r5.py](test_strike1_r5.py#L86): dead unasserted setups `v120_big`/`v120_deg`, `ca/cb:163`, `d4:188`, and `src:398` inflate apparent coverage.
- [verify_strike1.py](verify_strike1.py#L287) `zvec`: latent silent `int(x.a)` truncation assumes integrality without `require`; negative-control print at line 1266 is self-referential `{len}/{len}`, and several validator families have no top-level negative control.
- [test_strike1_r5.py](test_strike1_r5.py#L337): claimed exact codes such as `CERT_M3_NEGATIVE` could statically be pre-empted by earlier guards; `expect_err:47` would fail loudly at runtime, so this is unverified rather than a silent bypass.

**Verification Ledger**

Checked by full source reading and independent recount: [lean-toolchain](lean-toolchain#L1) is `leanprover/lean4:v4.36.0`; [lake-manifest.json](lake-manifest.json#L4) has `"packages": []`; [lakefile.toml](lakefile.toml#L1) has no dependencies; all Lean imports are internal and no Mathlib import exists. Forbidden `sorry/admit/axiom/native_decide/unsafe/set_option/Classical.choice/noncomputable/opaque/extern` code hits: zero. [VerifyAxioms.lean](VerifyAxioms.lean#L10) matches the public theorem inventory 1-to-1: \(237 = 27\) Chebyshev \(+39\) FourDesign \(+16\) V120 \(+31\) V720 \(+124\) ZPhi-file; private theorems are correctly excluded and no `lemma` declarations were found. The actual axiom subsets, kernel acceptance of large `decide`/`decide+kernel` proofs, Python runtime results, and SHA-256 recomputation remain unobserved in this read-only session and were not counted as findings.

Genuinely verified discrete/exact core: `ZPhi.mul:111` encodes \(\varphi^2=\varphi+1\) with ring, domain, and total-order laws derived from \(\sqrt5\) descent; Chebyshev monic/Gauss/non-monic and mod-151 arguments are real; \(V_{120}=8+16+96\), nodup/norms, nearest-neighbour bound and kissing degree 12 are computed; \(V_{600}\) has 600 distinct cleared vertices; \(D_3/D_4\) full moment tensors are discharged; Golay spectrum/design representatives are enumerated; [verify_strike1.py](verify_strike1.py#L34) has zero floats, zero `ast.Div` true division, and zero bare asserts, with checks routed through `require:54` and ten genuine production-path negative controls in `run_negative_controls:1196`. [LICENSE](LICENSE#L1) is verbatim MIT and consistent with SPDX headers; line counts, 237-count, checksum-table format/coverage, and the five README/receipt scope boundaries are internally consistent.

Before public promotion: rescope or rename the global/\(\pi\)/minpoly/4-design/Leech Lean headlines to the proved subring, chamber, scalar-balance, and formula-evaluation statements; record a live lake-build plus parsed `#print axioms` transcript; tighten the angle-enclosure, knob-test, and pytest gaps; and correct the receipt/README/header wording cited above.
