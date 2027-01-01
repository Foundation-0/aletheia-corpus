# Formal Framework

> Research SME provenance note — This formal scaffold uses language from differential geometry, manifold learning, information geometry, and topological data analysis. Public or manuscript expansion should cite the specific lineage used for each operational choice: graph geodesics/Isomap, diffusion distances, Hellinger/Fisher probability geometry, persistent homology/TDA, and calibration/selective-prediction literature where learned observers are introduced. Terms original to this repo, such as Projection Shadow or OSTR, should be labeled as repo-defined constructs until external validation exists.

## Frame-indexed representation manifold

Let a model produce an activation vector at layer `ell`:

```text
h_ell(x) in R^{d_ell}
```

The linear concept-vector picture treats a concept `C` as a direction:

```text
v_C in R^{d_ell}
```

SNO treats this as a possible local approximation. A concept may instead be represented by a curved, branched, graph-like, stratified, or otherwise nonlinear latent geometry:

```text
M_{C,ell} subset R^{d_ell}
```

with intrinsic coordinates:

```text
z in Z_C
phi_h: Z_C -> M_h subset R^{d_ell}
```

Behavior is also geometric. For a task-relevant output set `Y = {y_1, ..., y_k}`, the model emits a distribution:

```text
p(y | x) in Delta^k
```

where `Delta^k` is a probability simplex. Distances over behavior should use a declared probability geometry, such as Hellinger or Fisher-style geometry, not raw Euclidean distance over logits by default.

## Observer frame

Every manifold estimate is frame-indexed:

```text
M^{(F)}_{ell,C}
```

where:

```text
F = (ell, tau, D, pi, d, mu, I)
```

- `ell` — layer or state surface
- `tau` — token position, time index, or model state index
- `D` — prompt/input/trace distribution
- `pi` — projection or measurement operator
- `d` — chosen metric contract; comparative v1 reports declare intrinsic and
  frame metrics and units separately
- `mu` — sampling or density measure
- `I` — allowed intervention family

No SNO artifact is valid without its frame declaration.

## Navigational awareness before intervention

SNO separates structural mapping from causal-chain discovery. A structural observer frame is first evaluated as a map:

```text
F -> (visible structure, distortion, coverage, stability, risk)
```

The initial question is not whether a detected structure causes behavior. The initial question is whether the frame preserves enough metric, topology, density, and local-neighborhood information to support safe navigation and guardrail placement. Causal patching, ablation, and steering can later consume these maps, but they do not replace map validation.

Operationally, an intervention proposal is out of scope until the relevant map declares:

- the observer frame `F`;
- positive and negative controls;
- known distortions or failed gates;
- off-manifold or under-sampled regions;
- behavior gating where task success is required for interpretation;
- the structural invariants that persist across admissible frame perturbations.

## Activation-behavior geometry correspondence

Given an activation manifold and behavior manifold:

```text
phi_h: Z_C -> M_h subset R^{d_ell}
phi_y: Z_C -> M_y subset Delta^k
```

the empirical question is whether intrinsic distances align:

```text
d_{M_h}(phi_h(z_i), phi_h(z_j)) ~= lambda d_{M_y}(phi_y(z_i), phi_y(z_j))
```

Goodfire reports approximate alignment between representation and behavior manifolds on selected tasks. SNO uses that result as an external anchor and asks which observer frames preserve that alignment.

> Research SME citation note — Cite the Wurgaft et al. manifold-steering preprint and the paired Goodfire explainer when expanding this paragraph, and preserve the preprint/lab-report evidence class. Do not state that activation-behavior alignment is established generally across models, tasks, metrics, or layers.

## Projection Shadow Error and Projection Shadow score

For a preregistered set `S_F` of uniformly weighted unordered evaluation pairs,
let `d_M` be intrinsic distance with declared metric/unit `(m_M, U_M)` and
`d_F` be distance in observer frame `F` with separately declared metric/unit
`(m_F, U_F)`. When the units are not explicitly commensurate, lock the scale on
a named, disjoint calibration support `C_F`; `alpha_F` then has unit `U_M/U_F`:

```text
alpha_F = sum_{C_F} d_M d_F / sum_{C_F} d_F^2
epsilon_F = max(
  1e-12 * median({d_M > 0 on S_F}),
  ulp(median({d_M > 0 on S_F}))
)

PSE_v1(F) = mean_{S_F}(
  |d_M - alpha_F d_F| / (d_M + epsilon_F)
)

PS_v1(F) = 1 - clip(PSE_v1(F), 0, 1)
```

`alpha_F = 1` is permitted only for matching declared commensurate units. Fitting
`alpha_F` on evaluation support is invalid. The support is fixed before results
are viewed; missing, nonfinite, or negative distances fail closed, and at least
one positive intrinsic distance is required. `PSE_v1` is a dimensionless error
on `[0,+inf)` where lower is better. `PS_v1` is a dimensionless bounded score
on `[0,1]` where higher is better. Reports retain raw `PSE_v1` because clipping
makes `PS_v1 = 0` unable to rank severe failures.

A high `PS_v1` means distance preservation only under the declared observer
frame. It does not establish topology, mechanism, behavior alignment, latent
truth, intervention validity, or safety.

## Structural Observability score

The frozen v1 software definition is:

```text
MetricFidelity_F = max(0, Spearman(d_M, alpha_F d_F))
Coverage_F = measure(observed target support) / measure(declared target support)
Stability_F = min_{q in Q_F} PS_v1(F_q)
TopologyPreservation_F = the binary result of a preregistered external topology adapter attestation

SO_v1(F) = MetricFidelity_F
           * Coverage_F
           * Stability_F
           * TopologyPreservation_F
```

`Q_F` contains the base frame and at least one preregistered admissible
perturbation using the same intrinsic/evaluation support and locked scale. The
v1 report embeds each frame's observed-distance set and recomputes every
`PS_v1(F_q)` rather than accepting caller-supplied stability scores. All four
components
are required, dimensionless, and bounded on `[0,1]`. Undefined correlation,
unknown coverage, missing perturbation results, or absent topology status makes
the score undefined; components are never averaged opportunistically. Every
report exposes the components because a failed binary topology adapter
saturates the product at zero. Thresholds remain outside the score and require
independent calibration.

The v1 calculation contract binds the full evaluation-pair membership, exact
perturbation-frame membership and distance sets, and observed/declared coverage
masses by named support plus canonical hash. The base distance set in `Q_F`
must equal the report's observed distances, so its recomputed score equals the
report's `PS_v1`; a caller cannot substitute an unrelated stability score.
The topology component is different: formal v1 binds its adapter ID, result ID,
binary status, and source-result SHA-256, but it does not load or validate the
external topology source report. The attestation is therefore an explicit input
boundary, not an internally derived topology claim.
These bindings establish report-internal reproducibility, not proof that a
support was registered before an experiment.

The score is frame-relative. A probe, SAE, or dashboard is not “true” or “false”
in isolation; it is more or less structurally observable under a declared frame
and task.

> SME update note — The current tomology layer profile and pattern catalog are empirical observer annotations around this formal score, not replacements for it. They summarize which declared structural frames appear compatible, ambiguous, or unstable across layers and prompt families. OSTR keeps the frame set open by preserving residuals and novelty candidates rather than forcing every profile into a closed regime label.

> ML/AI SME expansion note — If `SO_F`, `PSE_F`/`PS_F`, or OSTR-derived signatures become surrogate-model targets, the report must distinguish **measurement target** from **scientific truth**. A learned observer can predict validator-defined fidelity or failure labels, but that does not prove intrinsic topology, causal computation, behavior alignment, or safe intervention. Calibration, abstention on out-of-distribution frames, and no-geometry/no-temporal/no-relational ablations should be part of any future DSSM-style observer contract.

## Local Guidance Discordance

Let local guidance directions near point `x` be estimated from multiple probes, gradients, neighborhoods, local tangent fits, or behavior pullbacks:

```text
{ v_hat^{(k)}(x) }_{k=1}^{K}
```

Normalize nonzero, oriented guidance vectors that share one declared coordinate
frame, then define:

```text
u_k(x) = v_k(x) / ||v_k(x)||_2
u_bar(x) = (1 / K) * sum_k u_k(x)

LGDisc_v1(x) = 1 - ||u_bar(x)||_2^2
```

`K >= 2` and the source list, dimensionality, coordinate frame, and orientation
rule are preregistered. Zero, missing, nonfinite, dimension-mismatched, or
sign-ambiguous vectors fail closed. The score is dimensionless on `[0,1]` where
lower is better: aligned directions produce `0`, two orthogonal directions
produce `0.5`, and opposing directions produce `1`. A high value is directional
disagreement under one frame, not proof of a regime boundary or steering risk.

Reserve `LGD` for **Local Geodesic Distortion** in the canonical metric stack.
Formal v1 is a global aggregate over the local subset of the declared
evaluation-pair support:

```text
S_F(r) = { (i,j) in S_F : d_M(x_i,x_j) <= r }

LGD_v1(F; r) = mean_{(i,j) in S_F(r)} [
  |d_M(x_i,x_j) - alpha_F d_F(pi(x_i), pi(x_j))|
  / (d_M(x_i,x_j) + epsilon_F)
]
```

`r` is expressed in the intrinsic distance unit declared by the observer frame,
and the local support includes zero-distance pairs so split equivalence classes
cannot disappear from the error. This v1 quantity is not a pointwise anchored
score; an anchored variant would require a separately versioned support
contract. `LGD_v1` is a local-pair distortion/error measure.
`LGDisc` is a local guidance disagreement measure. They may be correlated in
practice, but they are distinct observables and must not share an acronym.

## Versioned implementation status

The equations above are implemented as the isolated `sno.formal_metrics.v1`
software contract. Existing `sno.canonical_metrics.v0` artifacts remain
readable, but their values are immutable proxy semantics and are never converted
or promoted into v1 values.

| Metric | Existing v0 compatibility meaning | Formal v1 software status |
| --- | --- | --- |
| `PSE` | Scale-fitted synthetic relative-distance proxy | `PSE_v1` implemented with declared support, scale, epsilon, unit, and fail-closed input policy. |
| `PS` | Legacy inverse-error proxy, `1 / (1 + PSE)` | `PS_v1 = 1 - clip(PSE_v1, 0, 1)` implemented; values are not interchangeable. |
| `SO` | Legacy mean-component proxy | Multiplicative `SO_v1` with all four required components implemented. |
| `LGD` | Scale-fitted synthetic local-edge proxy | `LGD_v1` implemented with an explicit local radius and shared distance policy. |
| `LGDisc` | Historical bounded-LGD proxy | Directional-variance `LGDisc_v1` implemented; the compatibility crosswalk labels the unchanged v0 field `LGD_bounded_proxy`. |

The frozen protocol is
`protocols/metric_contracts/sno_formal_metrics_v1.json`; the deterministic
reference fixture is `tests/fixtures/formal_metrics/valid_reference_v1.json`.
Evaluation, disjoint calibration, coverage, perturbation, guidance, and external
topology-attestation supports are bound by IDs and canonical hashes. Scale is
computed from the bound calibration distances rather than accepted as a free
report value. The validator recomputes every internally derived field from the
embedded calculation inputs and exact-matches the report, while preserving the
explicit limitation that it does not validate the external topology source.
Generate and validate the compatibility crosswalk with
`ng-sno-metric-crosswalk` and `ng-validate-sno-metric-crosswalk`, and validate a
v1 report with `ng-validate-formal-sno-metrics`. Implementation and reference
tests establish software semantics only. Scientific measurement validity,
uncertainty calibration, held-out thresholds, model-facing validity, topology
recovery, behavior alignment, intervention validity, and safety remain open.

## Intervention paths and decision strings

Linear steering moves through ambient activation space:

```text
gamma_lin(t) = (1 - t) h_a + t h_b
```

Manifold steering follows intrinsic coordinates:

```text
gamma_M(t) = phi_h(z(t))
```

A decision string is an intervention path through a curved decision or representation geometry. A geometry-aware path can be posed as minimizing energy:

```text
E(gamma) = integral_0^1 [ gamma_dot(t)^T g(gamma(t)) gamma_dot(t)
                         + lambda V_off(gamma(t))
                         + mu LGDisc(gamma(t)) ] dt
```

Where:

- `g` is the local metric.
- `V_off` penalizes off-manifold movement.
- `LGDisc` penalizes local guidance disagreement.

This provides the bridge from representation geometry to Horizon's Decision Geometry Framework.

## Non-manifold warning

“Manifold” is a working approximation, not dogma. Learned structures may be discrete, branched, stratified, singular, graph-like, fibered, or only locally manifold-like. The broader object is **latent geometry**.
