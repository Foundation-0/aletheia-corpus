"""One-time design lock, CPU only."""
import os,sys,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fixtures70 import *
import graph70 as G

def plan():
    return dict(schema=1,inputs=inventory(),guard_sha=sha(GUARD),encoder=MODEL,
        seeds=list(SEEDS),lengths=list(LENGTHS),arms=ARMS,doc_arms=DOC_ARMS,
        prompts={k:getattr(G,k) for k in ['HEADER','QUESTION','STEP','PRECEDING']},
        doc={str(s):dict(cases=pin(doc_cases(s)),text=pin(doc_text(s))) for s in SEEDS},
        zero_shot='No exemplars, offsets, calibration, retuning or fitted adjudicator. Restore original pointer by exact legacy ID-only rebuild + fingerprint. No probe in serving.',
        scoring='Parsed query only. P1 clause-only on inherited tests. Lexicographically sorted unique objects + NONE last. Single atomic uppercase letters, FP32 tied projection in chunks over entire vocabulary, FP64 logsumexp. First maximum. Empty valid hop still scored. Invalid reads return NONE. No KV across calls.',
        controls='BM25 k1 1.2 b .75 positive Robertson IDF, repeated query words, ties earliest, 16 incl zero ties, then chronological. Flat and Sliding4K candidates from proposed objects with final relation in retrieved complete clauses only. Sliding uses exact original suffix including query. Null rotates hash-ordered graph entities and mentions, queries unchanged, previous enabled for DOC. Arm 0a uses archived 67 probe and archived OOD HYBRID-55 per-trial outputs. Arm 4 applies gold actions only to proposals.',
        population='Exact 67 retrieval sets 3 x 216. Exact 58 new clean branch 3 x 24 per length incl one-hop, strict parsed query for OOD. DOC 3 x 12 paired role paths, reversed frames, one draft per trial. P1 and P2 retain no prior in prompts on inherited tests, P2 BFS overflow fatal.',
        measurement='One fresh unshared SPAN ingest per length on inherited serving trial seed 24017 i=3 including query, plus live P1/P2 there. All grid queries timed unbatched on exact tapes. Report separate phases. 5ms NVML board-only trapezoids. K2 maximum serving allocated over ingest and graph queries at each length. Rebuild and other controls separate. Graph bytes inclusive CPython deep size. Compression = original tokens summed / all model prompt tokens summed across hops. Prefix graph and index checks under suffix replacement and paired GPU re-evaluation.',
        gates=dict(K1='Same arm >466 and >BM25 /648, >=54/72 at 524288 and +20pp or more vs BM25 on combined h3+4 at 524288.',
            K2='512K <= 1.05 times 16K, all serving graph peaks <=3600 MiB and zero OOM.',
            K3='PrevCtx minus ClauseOnly >=18/72, <=5% draft choices on 72 independent final-hop probes with true parent supplied only for this diagnostic. Also require end-to-end decoy rate <=5%.',
            K4='No prefix drift. Null <=5% independently on T1,T2,T3, each OOD length, DOC. Guard and teardown, full traces, CPU verification, >=120 killed no survivors, 3-mode parity and clean manifest mandatory. Fail closed.'),
        no_weights=no_weights())
if __name__=='__main__':
    v=plan()
    need(not v['no_weights'] and not (ROOT/'LOCK.json').exists(),'pre-registration')
    save('PREREGISTRATION.json',dict(v,sealed_ns=time.time_ns()),True)
    h=sha(ROOT/'PREREGISTRATION.json')
    (ROOT/'PREREGISTRATION.sha256').write_text(h+'  PREREGISTRATION.json\n')
    (ROOT/'PREREGISTRATION.sha256').chmod(0o444)
    save('LOCK.json',dict(preregistration=h,calibration=False,learned_parameters=0,locked_ns=time.time_ns()),True)
    print(h)
