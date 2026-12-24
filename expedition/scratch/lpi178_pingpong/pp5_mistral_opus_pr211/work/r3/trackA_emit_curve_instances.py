#!/usr/bin/env python3
"""Emit Lean instances of conic-model curve certificates (exact ints, 0 floats, 0 bare asserts)."""
import sys

sys.set_int_max_str_digits(0)
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else ".")
import trackA_curve_cert as T  # noqa: E402


def lit(z):
    return f"({z})" if z < 0 else str(z)


def pair(p):
    return f"({lit(p[0])}, {lit(p[1])})"


def poly_lean(p):
    """Convert a sparse dict polynomial to a Lean List (Int × Nat × Nat)."""
    items = T.poly_to_list(p)
    if not items:
        return "[]"
    terms = [f"({lit(c)}, {i}, {j})" for (c, i, j) in items]
    return "[" + ", ".join(terms) + "]"


def step_lean(st):
    U, V, beta, d, cuu, cuv, cvv, n = st
    return ("{ U := " + pair(U) + ", V := " + pair(V) + ", beta := " + pair(beta) +
            ", d := " + lit(d) + ", cuu := " + pair(cuu) + ", cuv := " + pair(cuv) +
            ", cvv := " + pair(cvv) + ", n := " + lit(n) + " }")


def emit_instance(name, F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, target_alpha):
    """Emit a Lean theorem for one curve certificate instance."""
    pell_steps = T.prove_pell(D, target_alpha, 4 * D)
    ok, msg = T.verify_curve(F, G, H, K, q, a11, a12, b1, a21, a22, b2, D, N, pell_steps)
    if not ok:
        print(f"verify failed for {name}: {msg}")
        sys.exit(1)
    X, Y = target_alpha
    f1 = a11 * X + a12 * Y + b1
    f2 = a21 * X + a22 * Y + b2
    x = T.peval(G, f1, f2)
    y = T.peval(H, f1, f2)
    sol_bits = max(abs(x).bit_length(), abs(y).bit_length())
    lines = []
    lines.append(f"/-- Conic-model certificate for `{name}`.")
    lines.append(f"    Curve point has {sol_bits} bits; Pell chain has {len(pell_steps)} steps. -/")
    lines.append(f"def cert_{name} : CurveCert.CurveCert where")
    lines.append(f"  G := {poly_lean(G)}")
    lines.append(f"  H := {poly_lean(H)}")
    lines.append(f"  K := {poly_lean(K)}")
    lines.append(f"  q := {poly_lean(q)}")
    lines.append(f"  a11 := {lit(a11)}")
    lines.append(f"  a12 := {lit(a12)}")
    lines.append(f"  b1 := {lit(b1)}")
    lines.append(f"  a21 := {lit(a21)}")
    lines.append(f"  a22 := {lit(a22)}")
    lines.append(f"  b2 := {lit(b2)}")
    lines.append(f"  D := {lit(D)}")
    lines.append(f"  N := {lit(N)}")
    lines.append(f"  pellCert := [")
    for i, st in enumerate(pell_steps):
        sep = "," if i < len(pell_steps) - 1 else ""
        lines.append(f"    {step_lean(st)}{sep}")
    lines.append(f"  ]")
    lines.append(f"")
    lines.append(f"theorem curve_{name}_exists : ∃ x y : Int, Poly.eval {poly_lean(F)} x y = 0 :=")
    lines.append(f"  CurveCert.exists_curve_point_of_verify {poly_lean(F)} cert_{name} (by decide)")
    lines.append(f"")
    return "\n".join(lines), sol_bits, len(pell_steps)


def main():
    out = []
    out.append("import CurveCert")
    out.append("")
    out.append("/-! Kernel-checked conic-model curve certificate instances.")
    out.append("Each theorem proves existence of a curve point whose digits are never written. -/")
    out.append("")
    out.append("open Poly")
    out.append("")

    # Build test instances
    D = 2
    L = T.cf_period(D)
    gens = T.cf_generators(D, L)
    eta = gens[L - 1]
    eta1 = T.mulD(D, eta, eta)
    alpha = (1, 0)
    for _ in range(10):
        alpha = T.mulD(D, alpha, eta1)

    instances = []

    F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i = T.instance_product_curve()
    instances.append(("product", F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, alpha))

    F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i = T.instance_linear_change()
    instances.append(("linear", F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, alpha))

    # Large D instance
    D2 = 1000033
    L2 = T.cf_period(D2)
    gens2 = T.cf_generators(D2, L2)
    eta2 = gens2[L2 - 1]
    alpha2 = T.mulD(D2, eta2, eta2)
    F2 = T.pmul({(2, 0): 1, (0, 2): -D2, (0, 0): -1},
                {(2, 0): 1, (0, 2): -(D2 + 1), (0, 0): -1})
    G2 = {(1, 0): 1}
    H2 = {(0, 1): 1}
    q2 = {(2, 0): 1, (0, 2): -D2, (0, 0): -1}
    K2 = {(2, 0): 1, (0, 2): -(D2 + 1), (0, 0): -1}
    instances.append(("bigD", F2, G2, H2, K2, q2, 1, 0, 0, 0, 1, 0, D2, 1, alpha2))

    for (name, F, G, H, K, q, a11, a12, b1, a21, a22, b2, D_i, N_i, tgt) in instances:
        code, sol_bits, nsteps = emit_instance(name, F, G, H, K, q, a11, a12, b1, a21, a22, b2,
                                                D_i, N_i, tgt)
        out.append(code)
        print(f"{name}: solution_bits={sol_bits} steps={nsteps}")

    target = sys.argv[2] if len(sys.argv) > 2 else "CurveInstances.lean"
    with open(target, "w") as f:
        f.write("\n".join(out))
    print(f"written to {target}")


if __name__ == "__main__":
    main()
