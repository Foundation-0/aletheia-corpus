from pathlib import Path as P
import subprocess as s,json
T=P.home()/'Projects/expedition/tools/portal_ingest_interpose.py'
for key,title,text in [
('smat','Self-Managing Agent Teams Achieve Collective Intelligence | arXiv:2612.34628v1',"""Multi-agent collective intelligence. Dynamic directed graph G(t), population, join pause resume remove, message routing, shared state and private context compaction, distributed information. Finite resource allocation and scheduling, parallel work and critical path. Equal cost benchmark, objective maximize hidden test coverage under budget. Independent union oracle, majority vote, pass@k, set union, contamination, counterexample, verification. Reorganization changes dependencies, delays and cost."""+'\n'+P('paper.txt').read_text().replace('\x00','')),
('os','OpenStriker | verification-first autonomous multi-agent research harness',"""Parallel bounded search with state checkpoints, admission control, independent exact verifier and blind rebuild. Directed workflow graph, two independent keys, mutation testing, budget, cost per verified result, prior art, selection bias. Linear programming exact rational primal dual feasibility, nonnegative matrix product residuals, weak duality, zero duality gap, finite precision representation, incidence matrix of cycle, certificate replay. Gate conjunction, invariants, proof kernel, failure modes."""+'\n'+'\n'.join(P(x).read_text() for x in ['site.txt','os/README.md','os/REPORT.md','os/examples/worked_lp_dual_certificate/paper.tex','os/examples/worked_lp_dual_certificate/verify_dual.py','os/harness.py','os/supervisor.py','os/tools/preflight_release.py']))]:
 P(key+'.input.txt').write_text(text)
 y=s.check_output(['python3','-I','-B',str(T),'--title',title,'--text',text,'--json'])
 P(key+'.rag.json').write_bytes(y)
 j=json.loads(y);print(key,j['rag_available'],[(x['pillar'],x['score']) for x in j['pillar_matrix']]);print(j['rag_hits'][:1])
