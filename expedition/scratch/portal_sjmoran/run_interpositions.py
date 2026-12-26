import json,subprocess,pathlib
cases={
'R':('Positive inverse powers on an affine simplex','Positive weighted sum of inverse powers of squared Euclidean distances on an affine span. Normalise force weights to barycentric coordinates at equilibrium. Restrict a power mean and a concave quadratic to a chord. Compare Hessian inertia, moment inequalities and strict log convexity. On a reflection axis isolate two turning thresholds and classify degeneracy by determinant sign.'),
'B':('Finite signed projections and shortlist refinement','Binary sign quantization after a linear projection. On nonzero coordinates the inner product equals dimension minus twice Hamming distance. Rank by packed XOR and popcount, then recompute dot products on a finite top k subset. Handle ties and zero coordinates explicitly. Alternative product quantization fits independent Lloyd centroids on Voronoi cells with squared error.'),
'N':('Ordered partition under a bit budget','Sort one scalar projection, learn quantization thresholds by discrete optimization. A contiguous cell contributes within cell squared error and counts of edges of a binary affinity graph. Optimise a ratio of true pairs to weighted total and predicted pairs plus explained variance. Allocate a fixed bit budget across coordinates.'),
'G':('Thresholded averaging with an anchor','Column normalise a nonnegative adjacency matrix and transpose. Apply the resulting stochastic matrix to signed binary states, mix with a fixed reference vector, apply a coordinatewise sign threshold at zero, then refit maximum margin separating hyperplanes. Study one step of message passing separately from the learned projection.'),
'K':('Local affine reproduction by weighted moments','Fit local linear regression with a radial kernel to irregular samples of a stress field. Invert a weighted Gram matrix to obtain signed weights summing to one and annihilating first moments. Compare to normalised kernel averaging under reflection symmetry, truncation and rank loss.')}
raw={}
for key,(title,body) in cases.items():
 s=subprocess.check_output(['python3','-I','-B',str(pathlib.Path(__file__).resolve().parents[2]/'tools'/'portal_ingest_interpose.py'),'--title',title,'--text',body,'--json'],text=True)
 raw[key]=json.loads(s)
pathlib.Path('interpositions.json').write_text(json.dumps(raw,indent=2,ensure_ascii=False)+'\n')
