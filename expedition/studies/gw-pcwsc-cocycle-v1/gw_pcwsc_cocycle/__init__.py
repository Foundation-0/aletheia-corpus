"""Clean-room Unit-Sphere (Caelis) Householder Swap Gate, KKT Cone Projection,
Exact Causal-Triangle Midpoint-Quadrature Jacobian Estimator, and Platonic
Jacobian-Space Cocycle for EXP-GW-PCWSC-JLENS-COCYCLE-V1.

Attribution: Clean-room mathematical implementation addressing exact catches
A1, A2, A3 identified during read-only audit of anthropics/jacobian-lens
(Apache-2.0) and transformer-circuits.pub/2026/workspace, braided with
Moissanite-Labs/pc-wsc and Caelis spherical geometry.
"""

from .operators import (
    biased_simultaneous_cotangent_q,
    causal_triangle_midpoint_moments_q,
    causal_triangle_quadrature_q,
    cocycle_transport_jacobian_q,
    cone_project_kkt_q,
    householder_swap_operator_q,
    lag_debiased_estimator_q,
    oblique_swap_operator_q,
    span_project_q,
    swap_frobenius_norm_sq_q,
    uniform_pair_estimator_q,
    unit_sphere_householder_swap_f64,
)

__all__ = [
    "biased_simultaneous_cotangent_q",
    "causal_triangle_midpoint_moments_q",
    "causal_triangle_quadrature_q",
    "cocycle_transport_jacobian_q",
    "cone_project_kkt_q",
    "householder_swap_operator_q",
    "lag_debiased_estimator_q",
    "oblique_swap_operator_q",
    "span_project_q",
    "swap_frobenius_norm_sq_q",
    "uniform_pair_estimator_q",
    "unit_sphere_householder_swap_f64",
]
