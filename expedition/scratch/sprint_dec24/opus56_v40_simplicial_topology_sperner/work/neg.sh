D=$1; W=$2; cd $D/lean
t(){ printf 'import SimplicialTopology\nopen SimplicialTopology\n%s\n' "$2" > $W/neg_$1.lean; if lake env lean $W/neg_$1.lean > $W/neg_$1.out 2>&1; then echo "neg $1 ACCEPTED (bad)"; else echo "neg $1 refused: $(grep -m1 -oE 'error.*' $W/neg_$1.out | cut -c1-90)"; fi; }
t 1 'theorem x : klein8.chi = 1 := by decide +kernel' &
t 2 'theorem x : orientB proj6.edges proj6.tris (signOf proj6.tris [1,1,1,1,1,1,1,1,1,1]) = true := by decide +kernel' &
t 3 'theorem x : verdict (applyAll cert0 [.setEntry 4 0 3]) = 0 := by decide +kernel' &
wait
t 4 'theorem x : reversingB torus7.tris klein8.tris = true := by decide +kernel' &
t 5 'theorem x : (K5.deleteEdge (3, 4)).edges.length + 6 < 3 * K5.verts.length := by decide +kernel' &
t 6 'theorem x : triangleFreeB K5.edges = true := by decide +kernel' &
wait
