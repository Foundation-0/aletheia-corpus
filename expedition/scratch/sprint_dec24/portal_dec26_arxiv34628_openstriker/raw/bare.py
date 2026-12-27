from pathlib import Path as P
import subprocess as s,json
T=P.home()/'Projects/expedition/tools/portal_ingest_interpose.py'
for key,title,text in [
('b1','Bounded asynchronous graph rewriting with partial observations',"""Directed acyclic graph with bounded parallel work, asynchronous state transitions, local decisions, distributed information, independent sampling without replacement, set union and intersection over binary incidence vectors, coverage, weighted mean, equal cost allocation, critical path, append and projection to last write, invalidation, hidden dependencies, versioned shared memory, variable topology, capacity, collective intelligence, equal-budget majority vote, pass@k, contamination."""),
('b2','Conjunctive acceptance under a fixed relation',"""Bounded discrete recurrence, lock, feedback, typed state transitions, independent verifier, paired blind evaluation, mutation testing, counterexample, fail-closed audit. Exact rational arithmetic, certificate, linear program, primal dual inequality, incidence matrix, odd cycle, convex polyhedron, tight slack, nonnegative sum, lower bound, zero duality gap, proof kernel, precision loss by rounding, resource threshold, disjoint decisions, conditioning by selection.""")]:
 P(key+'.input.txt').write_text(text)
 y=s.check_output(['python3','-I','-B',str(T),'--title',title,'--text',text,'--json'])
 P(key+'.rag.json').write_bytes(y)
 j=json.loads(y);print(key,j['rag_available'],[(x['pillar'],x['score']) for x in j['pillar_matrix']]);print([x['node_id'] for x in j['rag_hits']])
