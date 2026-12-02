"""Regenerate core/VerifyAxioms.lean from the gate's declaration extractor."""
import importlib.util, sys
from pathlib import Path
core = Path(sys.argv[1]).resolve()
spec = importlib.util.spec_from_file_location("continuum_core_gate", core / "continuum_core_gate.py")
g = importlib.util.module_from_spec(spec); sys.modules[spec.name] = g; spec.loader.exec_module(g)
files = ["ContinuumCore/RatQ.lean", "ContinuumCore/ConstructiveReal.lean",
         "ContinuumCore/SinEnclosure.lean", "ContinuumCore/ContinuumBridge.lean"]
out = ["/-", "SPDX-License-Identifier: Apache-2.0", "Copyright 2026 The ContinuumCore Authors", "",
       "Live axiom audit for ContinuumCore. One `#print axioms` line for every public theorem,",
       "def and abbrev of the library (private helpers are covered through their callers).",
       "The verifier regenerates the expected name list from the sources and requires an",
       "exact match, both for this file and for the printed output.",
       "Permitted axioms: propext and Quot.sound.", "-/", "",
       "import ContinuumCore", ""]
total = 0
for rel in files:
    st = g.strip_lean_comments((core / rel).read_text())
    names = g.extract_public_decls(rel, st)
    total += len(names)
    out.append(f"-- {rel} ({len(names)} declarations)")
    out += [f"#print axioms {n}" for n in names]
    out.append("")
(core / "VerifyAxioms.lean").write_text("\n".join(out))
print("declarations:", total)
