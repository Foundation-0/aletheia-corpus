#!/bin/bash
lake build FmmRigidity.Bipartite 2>&1 | tail -5
cat > /tmp/bipax_$$.lean <<'L'
import FmmRigidity.Bipartite
#print axioms FmmRigidity.biregular_conflict_bound
#print axioms FmmRigidity.conflict_count_bound
L
lake env lean /tmp/bipax_$$.lean; rm -f /tmp/bipax_$$.lean
