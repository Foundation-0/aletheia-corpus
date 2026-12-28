#!/bin/bash
# chk.sh Module : compile one module to olean
cd ~/Projects/expedition/scratch/sprint_dec24/opus56_v45_discrete_geometry_convexity/deliverable
timeout 300 lake build --wfail DiscreteGeometryConvexity.$1 2>&1 | grep -v "^ℹ\|Replayed\|^trace" | head -${2:-80}
