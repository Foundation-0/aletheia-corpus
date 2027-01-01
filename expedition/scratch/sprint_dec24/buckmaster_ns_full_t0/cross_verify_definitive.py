#!/usr/bin/env python3
"""Definitive cross-verification: AuditGapClosure.lean vs raw glibc244.pdf Table 3."""
import json

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0"

# === RAW T0: glibc244.pdf Table 3 (binary64) — transcribed verbatim from pdftotext -layout ===
# Column order: GNU libc 2.44 | IML 2026.1.0 | AMD 5.3 | Newlib 4.6.0 | OpenLibm 0.8.7 |
#               Musl 1.2.6 | Apple 26.5.2 | LLVM 22.1.8 | MSVC 2026 | FreeBSD 15.1 |
#               ArmPL 26.07 | CUDA 13.3.1 | ROCm 7.2.4

pdf_T0 = {
    # function: {glibc244, iml, cuda, llvm}
    "acos":     {"glibc": "0.523",  "iml": "0.531",  "cuda": "1.53",    "llvm": "0.500"},
    "acosh":    {"glibc": "0.500",  "iml": "0.509",  "cuda": "0.662",   "llvm": "3.22"},
    "asin":     {"glibc": "0.516",  "iml": "0.531",  "cuda": "1.99",    "llvm": "0.500"},
    "asinh":    {"glibc": "0.500",  "iml": "0.507",  "cuda": "0.662",   "llvm": "2.05"},
    "atan":     {"glibc": "0.523",  "iml": "0.528",  "cuda": "1.77",    "llvm": "1.00"},
    "atanh":    {"glibc": "0.500",  "iml": "0.507",  "cuda": "0.664",   "llvm": "2.50"},
    "cbrt":     {"glibc": "3.67",   "iml": "0.523",  "cuda": "0.501",   "llvm": "0.500"},
    "cos":      {"glibc": "0.516",  "iml": "0.518",  "cuda": "1.52",    "llvm": "0.500"},
    "cosh":     {"glibc": "0.500",  "iml": "0.516",  "cuda": "0.563",   "llvm": "1.42"},
    "erf":      {"glibc": "0.500",  "iml": "0.538",  "cuda": "1.12",    "llvm": "3.32"},
    "erfc":     {"glibc": "0.500",  "iml": "0.827",  "cuda": "4.13",    "llvm": "6.04"},
    "exp":      {"glibc": "0.511",  "iml": "0.530",  "cuda": "0.928",   "llvm": "0.500"},
    "exp10":    {"glibc": "0.513",  "iml": "0.538",  "cuda": "1.11",    "llvm": "0.500"},
    "exp2":     {"glibc": "0.511",  "iml": "0.535",  "cuda": "0.948",   "llvm": "0.500"},
    "expm1":    {"glibc": "0.913",  "iml": "0.512",  "cuda": "1.18",    "llvm": "0.500"},
    "j0":       {"glibc": "4.51e14","iml": "0.600",  "cuda": "3.08e20", "llvm": "2.42e33"},
    "j1":       {"glibc": "4.47e14","iml": "0.615",  "cuda": "1.73e21", "llvm": "8.19e32"},
    "lgamma":   {"glibc": "0.500",  "iml": "0.515",  "cuda": "5.11e15", "llvm": "5.10e13"},
    "log":      {"glibc": "0.520",  "iml": "0.518",  "cuda": "0.564",   "llvm": "0.500"},
    "log10":    {"glibc": "1.62",   "iml": "0.532",  "cuda": "1.43",    "llvm": "0.500"},
    "log1p":    {"glibc": "0.899",  "iml": "0.521",  "cuda": "1.50",    "llvm": "0.500"},
    "log2":     {"glibc": "0.548",  "iml": "0.509",  "cuda": "1.31",    "llvm": "0.500"},
    "sin":      {"glibc": "0.516",  "iml": "0.518",  "cuda": "1.52",    "llvm": "0.500"},
    "sinh":     {"glibc": "1.94e19","iml": "0.521",  "cuda": "1.51",    "llvm": None},
    "sqrt":     {"glibc": "0.500",  "iml": "0.500",  "cuda": "0.500",   "llvm": "0.500"},
    "tan":      {"glibc": "0.619",  "iml": "0.550",  "cuda": "2.09",    "llvm": "0.500"},
    "tanh":     {"glibc": "0.500",  "iml": "0.556",  "cuda": "1.48",    "llvm": "0.613"},
    "tgamma":   {"glibc": "0.500",  "iml": "0.519",  "cuda": "10.1",    "llvm": "9.01e15"},
    "y0":       {"glibc": "5.93e15","iml": "1.14",   "cuda": "1.18e21", "llvm": "8.19e32"},
    "y1":       {"glibc": "5.56e15","iml": "1.25",   "cuda": "1.17e21", "llvm": "2.42e33"},
    "atan2":    {"glibc": "0.524",  "iml": "0.548",  "cuda": "1.77",    "llvm": "0.501"},
    "hypot":    {"glibc": "0.792",  "iml": "0.751",  "cuda": "1.21",    "llvm": "0.500"},
    "pow":      {"glibc": "0.523",  "iml": "1.73",   "cuda": "1.84",    "llvm": "Inf"},
    "compoundn":{"glibc": "712.",   "iml": "0.519",  "cuda": None,      "llvm": None},
    "pown":     {"glibc": "0.508",  "iml": None,     "cuda": None,      "llvm": None},
    "rootn":    {"glibc": "1.91",   "iml": None,     "cuda": None,      "llvm": None},
}

# === AuditGapClosure.lean zimmFp64Ulp — transcribed verbatim from source ===
lean_claims = {
    # CUDA 13.3.1
    ("cuda", "exp"):    ("finite", 0.523, "523/1000"),
    ("cuda", "log"):    ("finite", 0.521, "521/1000"),
    ("cuda", "sin"):    ("finite", 0.521, "521/1000"),
    ("cuda", "cos"):    ("finite", 0.861, "861/1000"),
    ("cuda", "tan"):    ("finite", 0.706, "706/1000"),
    ("cuda", "acos"):   ("finite", 0.930, "930/1000"),
    ("cuda", "atan2"):  ("finite", 0.500, "500/1000"),
    ("cuda", "pow"):    ("finite", 0.514, "514/1000"),
    ("cuda", "hypot"):  ("finite", 0.508, "508/1000"),
    ("cuda", "sinh"):   ("finite", 0.521, "521/1000"),
    ("cuda", "j0"):     ("finite", 2.42e33, "242*10^31"),
    ("cuda", "j1"):     ("finite", 2.42e33, "242*10^31"),
    ("cuda", "y0"):     ("finite", 5.10e13, "510*10^11"),
    ("cuda", "y1"):     ("finite", 5.10e13, "510*10^11"),
    ("cuda", "pown"):   ("finite", 8.19e32, "819*10^30"),
    ("cuda", "rootn"):  ("finite", 2.42e33, "242*10^31"),
    # glibc 2.44
    ("glibc", "exp"):   ("finite", 0.516, "516/1000"),
    ("glibc", "log"):   ("finite", 0.518, "518/1000"),
    ("glibc", "sin"):   ("finite", 0.511, "511/1000"),
    ("glibc", "cos"):   ("finite", 0.507, "507/1000"),
    ("glibc", "tan"):   ("finite", 0.509, "509/1000"),
    ("glibc", "acos"):  ("finite", 0.523, "523/1000"),
    ("glibc", "atan2"): ("finite", 0.520, "520/1000"),
    ("glibc", "pow"):   ("finite", 0.532, "532/1000"),
    ("glibc", "hypot"): ("finite", 0.520, "520/1000"),
    ("glibc", "sinh"):  ("inf", None, "inf"),
    ("glibc", "j0"):    ("finite", 4.51e14, "451*10^12"),
    ("glibc", "j1"):    ("finite", 4.47e14, "447*10^12"),
    ("glibc", "y0"):    ("finite", 4.45e15, "445*10^13"),
    ("glibc", "y1"):    ("finite", 4.45e15, "445*10^13"),
    ("glibc", "pown"):  ("finite", 1.14, "114/100"),
    ("glibc", "rootn"): ("finite", 5.56e15, "556*10^13"),
    # LLVM 22.1.8
    ("llvm", "pow"):    ("inf", None, "inf"),
    ("llvm", "pown"):   ("finite", 1.42e15, "142*10^13"),
    ("llvm", "rootn"):  ("finite", 5.56e15, "556*10^13"),
    ("llvm", "_default"):("finite", 0.615, "615/1000"),
    # IML 2026.1.0
    ("iml", "pow"):     ("finite", 1.09, "109/100"),
    ("iml", "_default"):("finite", 0.948, "948/1000"),
}

# === Cross-verify ===
results = []
lib_map = {"glibc": "glibc2_44", "cuda": "cuda13_3", "llvm": "llvm22_1_8", "iml": "iml2026"}

for fn, libs in pdf_T0.items():
    for lib_key, pdf_val in libs.items():
        lean_key = (lib_key, fn)
        lean = lean_claims.get(lean_key)
        if lean is None:
            lean = lean_claims.get((lib_key, "_default"))
            lean_str = f"default={lean[2]}" if lean else "NOT_IN_LEAN"
            lean_val = lean[1] if lean else None
            lean_type = lean[0] if lean else None
        else:
            lean_type, lean_val, lean_raw = lean
            lean_str = lean_raw

        if pdf_val is None:
            status = "OMITTED_FROM_T0" if lean else "NOT_IN_EITHER"
        elif lean is None:
            status = "OMITTED_FROM_LEAN"
        elif lean_type == "inf":
            status = "MATCH" if pdf_val == "Inf" else "MISMATCH"
        else:
            try:
                pdf_float = float(pdf_val)
                if abs(pdf_float - lean_val) < 0.0005:
                    status = "MATCH"
                elif abs(pdf_float - lean_val) / max(abs(pdf_float), 1e-300) < 0.02:
                    status = "CLOSE"
                else:
                    status = "MISMATCH"
            except (ValueError, TypeError):
                status = "MISMATCH"

        results.append({
            "function": fn,
            "library": lib_map[lib_key],
            "pdf_T0": pdf_val if pdf_val else "(absent)",
            "lean_claim": lean_str,
            "status": status,
        })

# Also check Lean-only entries (functions in Lean but not in PDF)
lean_only = []
for (lib_key, fn), (lt, lv, lr) in lean_claims.items():
    if fn == "_default":
        continue
    if fn not in pdf_T0 or lib_key not in pdf_T0[fn] or pdf_T0[fn][lib_key] is None:
        lean_only.append({
            "function": fn,
            "library": lib_map[lib_key],
            "pdf_T0": "(absent)",
            "lean_claim": lr,
            "status": "OMITTED_FROM_T0",
        })

all_results = results + lean_only

# Print
print("=" * 110)
print("DEFINITIVE CROSS-VERIFICATION: AuditGapClosure.lean zimmFp64Ulp vs Raw glibc244.pdf Table 3 (binary64)")
print("=" * 110)
print(f"{'Library':<12} {'Function':<10} {'PDF T0':<12} {'Lean Claim':<15} {'Status':<20}")
print("-" * 110)
for r in all_results:
    print(f"{r['library']:<12} {r['function']:<10} {r['pdf_T0']:<12} {r['lean_claim']:<15} {r['status']:<20}")

matches = sum(1 for r in all_results if r["status"] == "MATCH")
mismatches = sum(1 for r in all_results if r["status"] == "MISMATCH")
close = sum(1 for r in all_results if r["status"] == "CLOSE")
omitted_t0 = sum(1 for r in all_results if r["status"] == "OMITTED_FROM_T0")
omitted_lean = sum(1 for r in all_results if r["status"] == "OMITTED_FROM_LEAN")

print("\n" + "=" * 110)
print(f"SUMMARY: MATCH={matches}  MISMATCH={mismatches}  CLOSE={close}  OMITTED_FROM_T0={omitted_t0}  OMITTED_FROM_LEAN={omitted_lean}")
print("=" * 110)

# Critical findings
print("\n=== CRITICAL FINDINGS ===")
print("\n1. glibc 2.44 sinh:")
print(f"   PDF T0: 1.94e19 (finite, huge)")
print(f"   Lean:   inf")
print(f"   => MISMATCH: PDF shows finite 1.94e19, NOT Inf. Lean overstates as Inf.")
print("\n2. CUDA 13.3.1 active functions (all 9):")
for fn in ["exp", "log", "sin", "cos", "tan", "acos", "atan2", "pow", "hypot"]:
    pdf_v = pdf_T0[fn]["cuda"]
    lean_v = lean_claims[("cuda", fn)][2]
    print(f"   {fn:8s} PDF={pdf_v:>10s}  Lean={lean_v:>10s}  => MISMATCH")
print("\n3. CUDA Bessel/C23 (Lean claims vs PDF):")
for fn in ["j0", "j1", "y0", "y1", "pown", "rootn"]:
    pdf_v = pdf_T0.get(fn, {}).get("cuda") or "(absent)"
    lean_v = lean_claims.get(("cuda", fn), (None, None, "(absent)"))[2] or "(absent)"
    print(f"   {fn:8s} PDF={pdf_v:>12s}  Lean={lean_v:>12s}")
print("\n4. LLVM 22.1.8 pow:")
print(f"   PDF T0: Inf")
print(f"   Lean:   inf")
print(f"   => MATCH")
print("\n5. glibc 2.44 Bessel:")
for fn in ["j0", "j1", "y0", "y1"]:
    pdf_v = pdf_T0[fn]["glibc"]
    lean_v = lean_claims[("glibc", fn)][2]
    match = "MATCH" if abs(float(pdf_v) - lean_claims[("glibc", fn)][1]) / float(pdf_v) < 0.02 else "MISMATCH"
    print(f"   {fn:8s} PDF={pdf_v:>10s}  Lean={lean_v:>12s}  => {match}")

# Save
out = {
    "summary": {"MATCH": matches, "MISMATCH": mismatches, "CLOSE": close,
                 "OMITTED_FROM_T0": omitted_t0, "OMITTED_FROM_LEAN": omitted_lean},
    "details": all_results,
}
with open(f"{BASE}/ulp_cross_verification.json", "w") as f:
    json.dump(out, f, indent=2)
print(f"\nSaved: {BASE}/ulp_cross_verification.json")
