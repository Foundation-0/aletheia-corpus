#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
{
echo "Lean receipt | $(date -u +%Y-%m-%dT%H:%M:%SZ) | toolchain $(cat lean-toolchain)"
echo "source sha256 $(sha256sum ShtukaJugendtraumBedrock.lean | cut -d' ' -f1)"
echo "imports: $(grep -E '^import' ShtukaJugendtraumBedrock.lean | tr '\n' ' ')"
echo "grep sorry/admit/axiom-decl/native_decide/unsafe/partial: $(grep -c -E '\bsorry\b|\badmit\b|^axiom |native_decide|\bunsafe\b|\bpartial\b' ShtukaJugendtraumBedrock.lean)"
echo "theorem declarations: $(grep -c -E '^theorem' ShtukaJugendtraumBedrock.lean)"
echo "--- lake build"
rm -rf .lake/build
lake build 2>&1 | tail -5; echo "lake build exit ${PIPESTATUS[0]}"
echo "--- lake env lean -DwarningAsError=true ShtukaJugendtraumBedrock.lean (warnings are errors)"
lake env lean -DwarningAsError=true ShtukaJugendtraumBedrock.lean 2>&1 | tail -5; echo "strict elaboration exit ${PIPESTATUS[0]}"
echo "--- lake env leanchecker --fresh ShtukaJugendtraumBedrock"
lake env leanchecker --fresh ShtukaJugendtraumBedrock 2>&1 | tail -5; echo "leanchecker exit ${PIPESTATUS[0]}"
echo "--- axiom audit (lake env lean Audit.lean)"
lake env lean Audit.lean 2>&1 | sort | uniq -c
} > lean_receipt.txt 2>&1
