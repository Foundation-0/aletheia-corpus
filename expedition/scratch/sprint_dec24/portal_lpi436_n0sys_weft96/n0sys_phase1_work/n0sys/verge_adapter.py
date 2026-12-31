"""Pure read-only exact-rational Verge adapter (n0sys Phase 0).

Implements a pure adapter interface to an exact-rational quadratic-pencil
boundary specification in the style of the Verge Q_Schur family: a rational
symmetric pencil M(alpha) = alpha * A + C with a claimed sharp threshold
alpha_star, an exact unit-lower-triangular congruence certificate, and an
exact sharpness ray.

Security bound: certificates and fixture payloads are INERT structured
data. This module never runs payload content as code and never spawns
processes on it. Every rational is parsed from an object with integer
num and den fields into fractions.Fraction, and every check uses exact
rational arithmetic only.

Hygiene: pure standard library with exact rational arithmetic only, as
required by the Phase 0 interface contract hygiene section.
"""

import abc
import json
from fractions import Fraction

from .schema import claim_binding_error, exact_claim_statement

SCHEMA_VERSION = "0.1.0"

STATUS_VERIFIED = "verified"
STATUS_REJECTED = "rejected"
STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS = "rejected_incompatible_assumptions"
STATUS_ABSTAIN_UNBOUND_CLAIM = "abstain_unbound_claim"

PROTOCOL_INCOMPATIBLE_ASSUMPTIONS = "incompatible_assumptions"


# ---------------------------------------------------------------------------
# Exact rational parsing helpers (fail closed, no true-division operator)
# ---------------------------------------------------------------------------


def _canon_json(obj):
    """Canonical JSON serialization: sorted keys, tight separators, ASCII."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _is_plain_int(value):
    """True only for genuine integers; booleans are rejected."""
    return type(value) is int


def _parse_rational(value):
    """Parse an object with integer num and den fields into an exact Fraction.

    Raises ValueError on any malformed input.
    """
    if type(value) is not dict:
        raise ValueError("rational entry must be an object")
    if sorted(value.keys()) != ["den", "num"]:
        raise ValueError("rational entry must have exactly num and den keys")
    num = value["num"]
    den = value["den"]
    if not _is_plain_int(num) or not _is_plain_int(den):
        raise ValueError("rational num and den must be plain integers")
    if den == 0:
        raise ValueError("rational den must be nonzero")
    return Fraction(num, den)


def _reciprocal(value):
    """Exact reciprocal of a nonzero Fraction without true division."""
    if value == 0:
        raise ValueError("reciprocal of zero rational")
    return Fraction(value.denominator, value.numerator)


def _rdiv(dividend, divisor):
    """Exact rational quotient without the true-division operator."""
    return dividend * _reciprocal(divisor)


def _check_inert_json(value, path, reasons):
    """Recursively reject forbidden content types anywhere in a payload.

    Only None, booleans, strings, plain integers, lists, and string-keyed
    dicts are accepted; every other type (including inexact numeric types)
    is rejected so payloads stay inert exact data.
    """
    if value is None or type(value) is bool or type(value) is str:
        return
    if _is_plain_int(value):
        return
    if type(value) is list:
        for index, item in enumerate(value):
            _check_inert_json(item, path + "[" + str(index) + "]", reasons)
        return
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                reasons.append(path + ": non-string object key is forbidden")
                return
            _check_inert_json(item, path + "." + key, reasons)
        return
    reasons.append(path + ": forbidden content type " + type(value).__name__)


def _parse_square_matrix(value, name, reasons):
    """Parse a nonempty square matrix of exact rationals.

    Returns (matrix, dimension), or (None, 0) after appending to reasons.
    """
    if type(value) is not list or len(value) == 0:
        reasons.append(name + " must be a nonempty list of rows")
        return None, 0
    dim = len(value)
    matrix = []
    for i in range(dim):
        row = value[i]
        if type(row) is not list or len(row) != dim:
            reasons.append(name + " row " + str(i) + " must have length " + str(dim))
            return None, 0
        parsed_row = []
        for j in range(dim):
            try:
                parsed_row.append(_parse_rational(row[j]))
            except ValueError as exc:
                reasons.append(name + " entry " + str(i) + " " + str(j) + ": " + str(exc))
                return None, 0
        matrix.append(parsed_row)
    return matrix, dim


def _parse_vector(value, name, dim, reasons):
    """Parse a vector of exact rationals with the given dimension."""
    if type(value) is not list or len(value) != dim:
        reasons.append(name + " must be a list of length " + str(dim))
        return None
    vec = []
    for i in range(dim):
        try:
            vec.append(_parse_rational(value[i]))
        except ValueError as exc:
            reasons.append(name + " entry " + str(i) + ": " + str(exc))
            return None
    return vec


def _canonical_assumption_set(assumptions, name, reasons):
    """Validate an assumption predicate list; return canonical JSON strings."""
    if type(assumptions) is not list:
        reasons.append(name + " must be a list of predicate objects")
        return None
    canon = set()
    for index, pred in enumerate(assumptions):
        if type(pred) is not dict:
            reasons.append(name + "[" + str(index) + "] must be an object")
            return None
        canon.add(_canon_json(pred))
    return canon


# ---------------------------------------------------------------------------
# Exact rational matrix arithmetic
# ---------------------------------------------------------------------------


def _pencil_matrix(alpha, mat_a, mat_c):
    """Exact pencil matrix M(alpha) = alpha * A + C."""
    dim = len(mat_a)
    return [
        [alpha * mat_a[i][j] + mat_c[i][j] for j in range(dim)]
        for i in range(dim)
    ]


def _is_symmetric(matrix):
    dim = len(matrix)
    for i in range(dim):
        for j in range(i + 1, dim):
            if matrix[i][j] != matrix[j][i]:
                return False
    return True


def _quadratic_form(matrix, vec):
    """Exact quadratic form v^T M v."""
    dim = len(matrix)
    total = Fraction(0)
    for i in range(dim):
        for j in range(dim):
            total = total + vec[i] * matrix[i][j] * vec[j]
    return total


def _is_unit_lower_triangular(mat_l):
    dim = len(mat_l)
    for i in range(dim):
        for j in range(dim):
            if j > i:
                if mat_l[i][j] != 0:
                    return False
            elif j == i:
                if mat_l[i][j] != 1:
                    return False
    return True


def _ldl_reconstruct(mat_l, diag_d):
    """Exact entrywise product L D L^T for lower-triangular L and diagonal D."""
    dim = len(mat_l)
    result = []
    for i in range(dim):
        row = []
        for j in range(dim):
            acc = Fraction(0)
            for k in range(dim):
                acc = acc + mat_l[i][k] * diag_d[k] * mat_l[j][k]
            row.append(acc)
        result.append(row)
    return result


def _independent_psd_pivots(matrix):
    """Independently factor a symmetric exact-rational matrix.

    Performs exact rational Gaussian elimination with symmetric diagonal
    pivoting (a Sylvester-style congruence factorization). Returns
    (is_psd, pivots). A symmetric rational matrix is positive semidefinite
    if and only if this factorization completes with every pivot >= 0:
    a negative pivot certifies a negative direction, and a zero diagonal
    block with any nonzero entry certifies an indefinite two-by-two block.
    """
    dim = len(matrix)
    work = [row[:] for row in matrix]
    pivots = []
    k = 0
    while k < dim:
        pivot_index = -1
        i = k
        while i < dim:
            if work[i][i] != 0:
                pivot_index = i
                break
            i += 1
        if pivot_index < 0:
            i = k
            while i < dim:
                j = k
                while j < dim:
                    if work[i][j] != 0:
                        return False, pivots
                    j += 1
                i += 1
            while k < dim:
                pivots.append(Fraction(0))
                k += 1
            return True, pivots
        if pivot_index != k:
            work[k], work[pivot_index] = work[pivot_index], work[k]
            r = 0
            while r < dim:
                work[r][k], work[r][pivot_index] = work[r][pivot_index], work[r][k]
                r += 1
        pivot = work[k][k]
        pivots.append(pivot)
        if pivot < 0:
            return False, pivots
        if pivot > 0:
            i = k + 1
            while i < dim:
                factor = _rdiv(work[i][k], pivot)
                j = k
                while j < dim:
                    work[i][j] = work[i][j] - factor * work[k][j]
                    j += 1
                i += 1
        k += 1
    return True, pivots


def _verify_ldl_factor(ldl_obj, target, dim, label, reasons):
    """Verify an L D L^T factor object against a target matrix, entrywise.

    Returns (mat_l, diag_d) on success or None after appending to reasons.
    """
    if type(ldl_obj) is not dict:
        reasons.append(label + " must be an object")
        return None
    mat_l, dim_l = _parse_square_matrix(ldl_obj.get("L"), label + " L", reasons)
    if mat_l is None:
        return None
    if dim_l != dim:
        reasons.append(label + " L dimension mismatch")
        return None
    diag_raw = ldl_obj.get("D")
    if type(diag_raw) is not list or len(diag_raw) != dim:
        reasons.append(label + " D must be a list of length " + str(dim))
        return None
    diag_d = []
    for i in range(dim):
        try:
            diag_d.append(_parse_rational(diag_raw[i]))
        except ValueError as exc:
            reasons.append(label + " D entry " + str(i) + ": " + str(exc))
            return None
    if not _is_unit_lower_triangular(mat_l):
        reasons.append(label + " L must be unit lower triangular")
        return None
    if _ldl_reconstruct(mat_l, diag_d) != target:
        reasons.append(label + " must reconstruct the target matrix entrywise")
        return None
    for i in range(dim):
        if diag_d[i] < 0:
            reasons.append(label + " D pivot " + str(i) + " must be nonnegative")
            return None
    return mat_l, diag_d


# ---------------------------------------------------------------------------
# Certificate verification
# ---------------------------------------------------------------------------


def _result(status, reasons, checks, family=None):
    out = {"status": status, "reasons": reasons, "checks": checks}
    if family is not None:
        out["family"] = family
    return out


def _verify_impl(cert, node):
    reasons = []
    checks = {}

    def reject(check_name, reason, family=None):
        checks[check_name] = "fail"
        reasons.append(reason)
        return _result(STATUS_REJECTED, reasons, checks, family)

    if type(cert) is not dict:
        return _result(STATUS_REJECTED, ["certificate must be an object"], {"structure": "fail"})
    checks["structure"] = "pass"

    _check_inert_json(cert, "certificate", reasons)
    if reasons:
        checks["inert_json"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks)
    checks["inert_json"] = "pass"

    if cert.get("schema_version") != SCHEMA_VERSION:
        return reject("schema_version", "schema_version must equal " + SCHEMA_VERSION)
    checks["schema_version"] = "pass"

    family = cert.get("family")
    if type(family) is not str or family == "":
        return reject("family", "family must be a nonempty string")
    checks["family"] = "pass"

    try:
        alpha_star = _parse_rational(cert.get("alpha_star"))
    except ValueError as exc:
        return reject("alpha_star", "alpha_star: " + str(exc), family)
    checks["alpha_star"] = "pass"

    mat_a, dim_a = _parse_square_matrix(cert.get("A"), "A", reasons)
    if mat_a is None:
        checks["matrices"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks, family)
    mat_c, dim_c = _parse_square_matrix(cert.get("C"), "C", reasons)
    if mat_c is None:
        checks["matrices"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks, family)
    if dim_a != dim_c:
        return reject("matrices", "A and C must have the same dimension", family)
    dim = dim_a
    checks["matrices"] = "pass"

    if not _is_symmetric(mat_a):
        return reject("symmetry", "A must be symmetric", family)
    if not _is_symmetric(mat_c):
        return reject("symmetry", "C must be symmetric", family)
    m_star = _pencil_matrix(alpha_star, mat_a, mat_c)
    if not _is_symmetric(m_star):
        return reject("symmetry", "M(alpha_star) must be symmetric", family)
    checks["symmetry"] = "pass"

    factor = _verify_ldl_factor(cert.get("ldl"), m_star, dim, "ldl", reasons)
    if factor is None:
        checks["ldl"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks, family)
    checks["ldl"] = "pass"

    psd_star, _pivots_star = _independent_psd_pivots(m_star)
    if not psd_star:
        return reject(
            "independent_psd_crosscheck",
            "independent pivoted factorization disagrees at alpha_star",
            family,
        )
    checks["independent_psd_crosscheck"] = "pass"

    ray = _parse_vector(cert.get("ray"), "ray", dim, reasons)
    if ray is None:
        checks["ray"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks, family)
    if all(entry == 0 for entry in ray):
        return reject("ray", "ray must be nonzero", family)
    if _quadratic_form(m_star, ray) != 0:
        return reject("ray", "ray must satisfy ray^T M(alpha_star) ray == 0", family)
    if not (_quadratic_form(mat_a, ray) > 0):
        return reject("ray", "ray must satisfy ray^T A ray > 0", family)
    checks["ray"] = "pass"

    # Certified interval bounds with exact witnesses.
    alpha_lo = None
    alpha_hi = None
    alpha_lo_raw = cert.get("alpha_lo")
    alpha_hi_raw = cert.get("alpha_hi")
    if alpha_lo_raw is not None:
        try:
            alpha_lo = _parse_rational(alpha_lo_raw)
        except ValueError as exc:
            return reject("alpha_lo", "alpha_lo: " + str(exc), family)
        if alpha_lo > alpha_star:
            return reject("alpha_lo", "alpha_lo must not exceed alpha_star", family)
    if alpha_hi_raw is not None:
        try:
            alpha_hi = _parse_rational(alpha_hi_raw)
        except ValueError as exc:
            return reject("alpha_hi", "alpha_hi: " + str(exc), family)
        if alpha_hi < alpha_star:
            return reject("alpha_hi", "alpha_hi must not be below alpha_star", family)

    if alpha_lo is not None and alpha_lo < alpha_star:
        witness_raw = cert.get("ray_lo")
        if witness_raw is None:
            witness = ray
        else:
            witness = _parse_vector(witness_raw, "ray_lo", dim, reasons)
            if witness is None:
                checks["alpha_lo_witness"] = "fail"
                return _result(STATUS_REJECTED, reasons, checks, family)
        if all(entry == 0 for entry in witness):
            return reject("alpha_lo_witness", "alpha_lo witness must be nonzero", family)
        m_lo = _pencil_matrix(alpha_lo, mat_a, mat_c)
        if not (_quadratic_form(m_lo, witness) < 0):
            return reject(
                "alpha_lo_witness",
                "alpha_lo witness must satisfy w^T M(alpha_lo) w < 0",
                family,
            )
        checks["alpha_lo_witness"] = "pass"
    else:
        checks["alpha_lo_witness"] = "pass"

    if alpha_hi is not None:
        m_hi = _pencil_matrix(alpha_hi, mat_a, mat_c)
        psd_hi, _pivots_hi = _independent_psd_pivots(m_hi)
        if not psd_hi:
            return reject(
                "alpha_hi_psd",
                "independent factorization found a negative direction at alpha_hi",
                family,
            )
        ldl_hi = cert.get("ldl_hi")
        if ldl_hi is not None:
            factor_hi = _verify_ldl_factor(ldl_hi, m_hi, dim, "ldl_hi", reasons)
            if factor_hi is None:
                checks["alpha_hi_psd"] = "fail"
                return _result(STATUS_REJECTED, reasons, checks, family)
        checks["alpha_hi_psd"] = "pass"
    else:
        checks["alpha_hi_psd"] = "pass"
    checks["interval"] = "pass"

    # Declared domain and assumptions on the certificate itself.
    cert_domain = cert.get("domain_tag")
    if type(cert_domain) is not str or cert_domain == "":
        return reject("declared_assumptions", "domain_tag must be a nonempty string", family)
    cert_assumptions = _canonical_assumption_set(cert.get("assumptions"), "assumptions", reasons)
    if cert_assumptions is None:
        checks["declared_assumptions"] = "fail"
        return _result(STATUS_REJECTED, reasons, checks, family)
    checks["declared_assumptions"] = "pass"

    # Assumption compatibility with the calling graph node, when provided.
    if node is not None:
        if type(node) is not dict:
            return reject("assumption_compatibility", "node context must be an object", family)
        node_domain = node.get("domain_tag")
        if type(node_domain) is not str or node_domain == "":
            return reject(
                "assumption_compatibility",
                "node domain_tag must be a nonempty string",
                family,
            )
        node_assumptions = _canonical_assumption_set(
            node.get("assumptions"), "node assumptions", reasons
        )
        if node_assumptions is None:
            checks["assumption_compatibility"] = "fail"
            return _result(STATUS_REJECTED, reasons, checks, family)
        incompatible = False
        if node_domain != cert_domain:
            incompatible = True
            reasons.append(
                "domain_tag mismatch: certificate declares "
                + cert_domain
                + " but node declares "
                + node_domain
            )
        if not cert_assumptions.issubset(node_assumptions):
            incompatible = True
            reasons.append(
                "assumption mismatch: certificate assumptions are not a"
                " subset of the node assumptions"
            )
        if incompatible:
            checks["assumption_compatibility"] = "fail"
            return _result(
                STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, reasons, checks, family
            )
        checks["assumption_compatibility"] = "pass"

        claim = node.get("structured_claim")
        if claim is None:
            checks["claim_binding"] = "fail"
            return _result(STATUS_ABSTAIN_UNBOUND_CLAIM, ["node requires a structured claim"], checks, family)
        if claim_binding_error(claim) is not None:
            return reject("claim_binding", "invalid structured claim", family)
        if node.get("statement") != exact_claim_statement(claim):
            return reject("claim_binding", "node statement disagrees with the structured claim", family)
        if any(_canon_json(cert.get(key)) != _canon_json(value) for key, value in claim.items()):
            return reject("claim_binding", "certificate conclusion disagrees with the structured claim", family)
        checks["claim_binding"] = "pass"

    return _result(STATUS_VERIFIED, reasons, checks, family)


def verify_quadratic_pencil_certificate(cert, node=None):
    """Independently verify an exact-rational quadratic-pencil certificate.

    Parameters:
      cert: certificate dict per the Phase 0 interface contract, with
            schema_version, family, alpha_star, A, C, ldl (L and D), ray,
            optional alpha_lo, alpha_hi, optional ray_lo and ldl_hi
            witnesses, assumptions, and domain_tag. All rationals are
            objects with integer num and den fields.
      node: optional graph node context with domain_tag, assumptions,
            statement and structured_claim.

    Returns a dict with keys status, reasons, checks (and family when
    parsed). status is one of "verified", "rejected", or
    "rejected_incompatible_assumptions", or "abstain_unbound_claim".

    The verifier is fail closed and never raises on malformed input:
      1. M(alpha_star) = alpha_star * A + C must be symmetric, and the
         declared L D L^T factor must reconstruct it entrywise with every
         diagonal pivot nonnegative (exact Fractions), cross-checked by an
         independent pivoted factorization.
      2. The sharpness ray must be nonzero with ray^T M(alpha_star) ray == 0
         and ray^T A ray > 0, which proves ray^T M(alpha) ray equals
         (alpha - alpha_star) * (ray^T A ray) < 0 for every alpha below
         alpha_star: alpha_star is both a valid lower bound and sharp.
      3. Certified interval bounds are checked with exact witnesses: a
         negative-direction witness at alpha_lo when alpha_lo < alpha_star,
         and an independent positive-semidefinite factorization at alpha_hi.
      4. When a node context is given, the certificate domain_tag must match
         and the certificate assumptions must be a subset of the node
         assumptions (compared as canonical predicate JSON); otherwise the
         status is "rejected_incompatible_assumptions". A missing typed
         conclusion yields "abstain_unbound_claim". The certificate and
         the node statement must agree with that conclusion.
    """
    try:
        return _verify_impl(cert, node)
    except Exception as exc:  # fail closed on any unexpected internal error
        return _result(
            STATUS_REJECTED,
            ["verification error: " + str(exc)],
            {"internal": "fail"},
        )


def certificate_verifier_protocol(cert, node=None):
    """Adjudicator protocol wrapper around the rich verification result.

    Returns True when verified, False when rejected, or the string
    "incompatible_assumptions" when the mathematics verifies but the
    declared assumptions or domain are incompatible with the node.
    """
    result = verify_quadratic_pencil_certificate(cert, node)
    status = result.get("status") if type(result) is dict else None
    if status == STATUS_VERIFIED:
        return True
    if status == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:
        return PROTOCOL_INCOMPATIBLE_ASSUMPTIONS
    return False


# ---------------------------------------------------------------------------
# Backend protocol and built-in deterministic reference backend
# ---------------------------------------------------------------------------


def _rat_entry(pair):
    return {"num": pair[0], "den": pair[1]}


def _rat_matrix(rows):
    return [[_rat_entry(cell) for cell in row] for row in rows]


def _rat_vector(entries):
    return [_rat_entry(cell) for cell in entries]


# Canonical Q_Schur family data (exact rationals as (num, den) pairs).
# A1 = diag(1, 0, 0); C1 = [[0, -1, -1], [-1, 2, -2], [-1, -2, 3]];
# sharp threshold alpha_star = Fraction(9, 2) with canonical ray [2, 5, 4];
# M at alpha_star equals L D L^T with D = diag of Fraction(9, 2),
# Fraction(16, 9), 0; certified interval [4, 5]: the ray quadratic form
# at 4 is -2 (negative direction) and M at 5 is positive definite with
# independent pivots 5, Fraction(9, 5), Fraction(1, 9).
_Q_SCHUR_SPEC = {
    "A": [
        [(1, 1), (0, 1), (0, 1)],
        [(0, 1), (0, 1), (0, 1)],
        [(0, 1), (0, 1), (0, 1)],
    ],
    "C": [
        [(0, 1), (-1, 1), (-1, 1)],
        [(-1, 1), (2, 1), (-2, 1)],
        [(-1, 1), (-2, 1), (3, 1)],
    ],
    "alpha_star": (9, 2),
    "L": [
        [(1, 1), (0, 1), (0, 1)],
        [(-2, 9), (1, 1), (0, 1)],
        [(-2, 9), (-5, 4), (1, 1)],
    ],
    "D": [(9, 2), (16, 9), (0, 1)],
    "ray": [(2, 1), (5, 1), (4, 1)],
    "alpha_lo": (4, 1),
    "alpha_hi": (5, 1),
    "domain_tag": "Q_Schur",
    "assumptions": [
        {
            "predicate": "matrix_normalization",
            "family": "Q_Schur",
            "value": "canonical_A1_C1",
        }
    ],
}

_REFERENCE_FAMILIES = {"Q_Schur": _Q_SCHUR_SPEC}


class VergeBackendProtocol(abc.ABC):
    """Abstract protocol for pluggable exact-rational Verge backends.

    External backends may subclass this protocol or simply provide the same
    four methods; the adapter accepts either. Backends receive only inert
    structured data and must return inert structured data.
    """

    @abc.abstractmethod
    def known_families(self):
        """Return a sorted list of family tags this backend can certify."""

    @abc.abstractmethod
    def verify_certificate(self, cert, node=None):
        """Verify a certificate dict and return the rich result dict."""

    @abc.abstractmethod
    def build_reference_certificate(self, family):
        """Build the deterministic reference certificate for a family."""

    @abc.abstractmethod
    def certified_bounds(self, family):
        """Return the certified interval bounds recorded for a family."""


_BACKEND_METHODS = (
    "known_families",
    "verify_certificate",
    "build_reference_certificate",
    "certified_bounds",
)


def _looks_like_backend(obj):
    for name in _BACKEND_METHODS:
        if not callable(getattr(obj, name, None)):
            return False
    return True


class ReferenceVergeBackend(VergeBackendProtocol):
    """Built-in deterministic pure-Python reference backend (offline Phase 0).

    Holds a small registry of canonical exact-rational pencil families. For
    known families the canonical matrices are pinned, so a certificate that
    mislabels a different pencil with a known family tag is rejected with
    "rejected_incompatible_assumptions" (an incompatible matrix
    normalization assumption) even when its internal arithmetic is
    self-consistent and numerically correct.
    """

    def known_families(self):
        return sorted(_REFERENCE_FAMILIES.keys())

    def verify_certificate(self, cert, node=None):
        result = verify_quadratic_pencil_certificate(cert, node)
        if result.get("status") != STATUS_VERIFIED:
            return result
        family = cert.get("family") if type(cert) is dict else None
        spec = _REFERENCE_FAMILIES.get(family)
        checks = dict(result["checks"])
        if spec is None:
            checks["family_registry"] = "fail"
            return _result(STATUS_REJECTED, ["unregistered reference family"], checks, family)
        mat_a, _ = _parse_square_matrix(cert["A"], "A", [])
        mat_c, _ = _parse_square_matrix(cert["C"], "C", [])
        canon_a = [[Fraction(n, d) for n, d in row] for row in spec["A"]]
        canon_c = [[Fraction(n, d) for n, d in row] for row in spec["C"]]
        required = {_canon_json(item) for item in spec["assumptions"]}
        declared = {_canon_json(item) for item in cert["assumptions"]}
        if (mat_a != canon_a or mat_c != canon_c
                or cert["domain_tag"] != spec["domain_tag"] or not required <= declared):
            checks["family_registry"] = "fail"
            return _result(
                STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS,
                ["certificate disagrees with registered family matrices, domain or normalization"],
                checks, family,
            )
        checks["family_registry"] = "pass"
        return _result(STATUS_VERIFIED, list(result["reasons"]), checks, family)

    def build_reference_certificate(self, family):
        spec = _REFERENCE_FAMILIES.get(family)
        if spec is None:
            raise ValueError("unknown family: " + str(family))
        return {
            "schema_version": SCHEMA_VERSION,
            "family": family,
            "alpha_star": _rat_entry(spec["alpha_star"]),
            "A": _rat_matrix(spec["A"]),
            "C": _rat_matrix(spec["C"]),
            "ldl": {"L": _rat_matrix(spec["L"]), "D": _rat_vector(spec["D"])},
            "ray": _rat_vector(spec["ray"]),
            "alpha_lo": _rat_entry(spec["alpha_lo"]),
            "alpha_hi": _rat_entry(spec["alpha_hi"]),
            "assumptions": [dict(pred) for pred in spec["assumptions"]],
            "domain_tag": spec["domain_tag"],
        }

    def certified_bounds(self, family):
        spec = _REFERENCE_FAMILIES.get(family)
        if spec is None:
            raise ValueError("unknown family: " + str(family))
        return {
            "family": family,
            "alpha_star": _rat_entry(spec["alpha_star"]),
            "alpha_lo": _rat_entry(spec["alpha_lo"]),
            "alpha_hi": _rat_entry(spec["alpha_hi"]),
            "domain_tag": spec["domain_tag"],
            "assumptions": [dict(pred) for pred in spec["assumptions"]],
        }


# ---------------------------------------------------------------------------
# Pure adapter
# ---------------------------------------------------------------------------


class VergeAdapter:
    """Pure read-only adapter exposing a pluggable Verge backend.

    The adapter never runs corpus or certificate content as code; it only
    passes inert structured data to the configured backend and returns
    inert structured results. The default backend is the built-in
    deterministic pure-Python reference implementation for offline
    Phase 0 tests.
    """

    def __init__(self, backend=None):
        if backend is None:
            backend = ReferenceVergeBackend()
        if not _looks_like_backend(backend):
            raise TypeError("backend must provide the VergeBackendProtocol methods")
        self._backend = backend

    @property
    def backend(self):
        return self._backend

    def known_families(self):
        return list(self._backend.known_families())

    def verify_certificate(self, cert, node=None):
        """Rich verification: returns the backend result dict."""
        return self._backend.verify_certificate(cert, node)

    def certificate_verifier(self, cert, node=None):
        """Adjudicator protocol wrapper: True, False, or the string
        "incompatible_assumptions". Fail closed: any unexpected backend
        error maps to False (rejected)."""
        try:
            result = self._backend.verify_certificate(cert, node)
        except Exception:
            return False
        status = result.get("status") if type(result) is dict else None
        if status == STATUS_VERIFIED:
            return True
        if status == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:
            return PROTOCOL_INCOMPATIBLE_ASSUMPTIONS
        return False

    def build_reference_certificate(self, family):
        return self._backend.build_reference_certificate(family)

    def certified_bounds(self, family):
        return self._backend.certified_bounds(family)
