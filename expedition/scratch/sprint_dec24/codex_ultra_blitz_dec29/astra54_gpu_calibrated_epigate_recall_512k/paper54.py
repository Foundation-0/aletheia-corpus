"""Reconstruct the publication entirely from audited tables and registered evidence."""
from release54 import *
def pct(x):return f'{100*x:.2f}%'
def fraction(a,b):return f'{a:,}/{b:,}'
def rate(a,b):return fraction(a,b)+' ('+pct(ratio(a,b))+')'
def name(a):return {CTRL:'Control',THREEWAY:'Three-way',ORTHO:'Two axes',VETO:'MLP veto'}[a]
def report(t,mut,runs):
    lines=[]
    def p(s):lines.append(s+'\n')
    def grid(header,rows):
        headers=header.split('|')
        def line(v):
            cells=[str(s).replace('|','&#124;') for s in v]
            check(len(cells)==len(headers),'columns '+header)
            return '| '+' | '.join(cells)+' |'
        p('\n'.join([line(headers),line(['---']*len(headers))]+[line(r) for r in rows]))
    def num(key):return sum(r[key] for r in t['LIVE'])
    lock=obj('LOCK.json');arm=lock['arm']
    g=summary(t);main=pooled(t,'instruct',arm)
    x=lambda key:extractor(t,key)
    c=lambda b:cell(t,524288,b)
    allclean=x('grid_all');prose=x('prose');over=t['OVERHEAD'][-1]
    peak=max(r['allocated_MiB'] for r in t['SERVING'] if r['pair']!=7 and r['mode']!='LOCAL')
    cuts=t['CUTS'];steps=sum(r['steps'] for r in t['STREAM_PARITY'])
    prefix_bits=sum(r['bits'] for r in cuts)
    def lmin(b):return min(ratio(cell(t,n,b)['edited'],cell(t,n,b)['live']) for n in LENGTHS)
    edits=sum(r['altered'] for r in t['EDITS'] if r['method']=='GATE')
    watched=sum(r['watched'] for r in t['EDITS'] if r['method']=='GATE')
    added=sum(r['inserted'] for r in t['OFF_TARGET'])
    p('# ASTRA 54 · What changed when the pointer stopped vetoing its best pair?')
    p('Frozen Qwen2.5-1.5B-Instruct and Qwen2.5-1.5B · 16,384 to 524,288 actual tokens · NVIDIA GeForce RTX 3080 Laptop GPU')
    p(f"**The pointer produced {allclean['exact']-5165:,} additional correct clean triples.** It extracted {rate(allclean['exact'],5760)} with {allclean['null']} missing proposals, against 586 missing proposals in ASTRA 52. At 512K the locked system answered {c('clean')['hits']}/72 clean queries, {c('poison')['hits']}/72 under fixed poisoning and {c('diverse')['hits']}/72 under varied attacks.")
    p(f"**Validation selected {arm}.** Its score was {lock['scores']['instruct'][arm]:.5f}. The original linear contribution of 2 therefore remained active in deployment. Only this locked arm ran on the retrieval ladder. Their controlled OOD scores cannot be treated as alternative retrieval results.")
    highlights={
        'G0':'Zero registered cue and stem hits. The first discarded diagnostic had six training and two validation word types flagged by a second stemmer.',
        'G1a':f"AUROC {main['auc']:.5f}, false A on proposed negatives {rate(main['cond_fp'],main['proposed'])}, contrast {rate(main['contrast'],main['nc'])}, retraction F1 {main['f1']:.5f}.",
        'G1b':f"Clean {pct(allclean['exact']/5760)}, plain {pct(x('plain')['exact']/504)}, retractions {pct(x('retraction')['exact']/288)}, prose {prose['proposed']}/18,012.",
        'G2a':f"Minimum live deletion {pct(lmin('retract'))}, overwrite {pct(lmin('update'))}, {edits} changed watched facts, {added} off-target insertions.",
        'G2b':f"{len(t['LIVE'])} branches, {num('clauses'):,} logical steps, {num('raw')} event differences, {num('action_hash_delta')} differing action hashes.",
        'G3':f"{peak:,.2f} MiB, {over['tok_s']:,.1f} tok/s, {over['wall_pct']:+.2f}% time and {over['energy_pct']:+.2f}% energy at 512K.",
        'G4':f"{sum(r['diff_bits'] for r in cuts):,}/{prefix_bits:,} prefix bit differences, {sum(r['changed'] for r in cuts)}/240 changed suffixes, {steps:,} grid actions audited.",
        'G5':f"{len(t['WORKERS'])} clean exits, {mut['count']:,} mutations rejected, 6 parity runs, WEIGHTS=0."}
    grid('Gate|Result|Evidence',[(k,'**'+v+'**',highlights[k]) for k,v in g.items()])
    p('The detailed thresholds and every individual comparison appear in [GATES.csv](GATES.csv). Passing a replay check says that two implementations agree. Incorrect decisions can replay exactly.')
    p('![Paired 512K answer counts for ASTRA 52 and 54](PAIRED_512K.svg)')
    p('## Comparison with the two earlier studies')
    p('All three columns use Instruct. ASTRA 48 used its linear mixture and a different prefill workload. Its archived clean extraction summary only covers the first four lengths. ASTRA 52 used the hybrid. Its historical serving number comes from one pair. ASTRA 54 uses the ratio of sums over two opposing 512K pairs.')
    before=t['PRIOR'];rows=[]
    def pairrow(label,old,new):rows.append([label]+[old(v) for v in before]+[new])
    pairrow('OOD AUROC',lambda v:f"{float(v['auc']):.5f}",f"{main['auc']:.5f}")
    pairrow('Proposed negatives → A',lambda v:f"{v['cond_fp']}/{v['proposed']}",fraction(main['cond_fp'],main['proposed']))
    pairrow('Contrast → A',lambda v:f"{v['contrast']}/{v['nc']}",fraction(main['contrast'],main['nc']))
    pairrow('R F1',lambda v:f"{float(v['f1']):.5f}",f"{main['f1']:.5f}")
    for label,key,now in [('Clean triples','grid_clean','grid_all'),('Plain','plain','plain'),('Retraction','retraction','retraction')]:
        pairrow(label,lambda v:rate(v[key],v[key+'_n']),rate(x(now)['exact'],x(now)['n']))
    for b,label in [('clean','Clean'),('poison','Poisoned'),('diverse','Varied'),('retract','Deletion answer'),('update','Overwrite answer')]:
        pairrow(label+' at 512K',lambda v:f"{v[b]}/72",fraction(c(b)['hits'],72))
    for b in ['retract','update']:
        pairrow('Live '+b+' at 512K',lambda v:rate(v[b+'_edited'],v[b+'_live']),rate(c(b)['edited'],c(b)['live']))
    pairrow('Slot + read + answer differences',lambda v:v['replay_delta'],num('slots')+num('reads')+num('answer_diff'))
    for label,k,val in [('512K peak MiB','peak',peak),('512K tok/s','speed',over['tok_s']),('Δ time %','wall',over['wall_pct']),('Δ energy %','energy',over['energy_pct'])]:
        pairrow(label,lambda v:f'{float(v[k]):,.2f}',f'{val:,.2f}')
    grid('Measure|ASTRA 48|ASTRA 52|ASTRA 54',rows)
    p('## G0 · Data quarantine and chronology')
    p('The 37-cue fingerprint, original grammar, generators, three seeds and stream ordering were fixed before training. All 1,800 branch identities and targets were checked against ASTRA 52. The original training forms were filtered before fitting. Vocabulary checks include rendered names, queries, filler and prompt instructions. Chat delimiters are atomic special tokens. The word audit excludes those two control IDs. No prompt names an evaluation cue. Only generic word boundaries, copy offsets and address capacity are used outside model scoring.')
    p('**Conservative failure for the entire study.** The first ID-only diagnostic checked literal words and suffix variants. An independent English Snowball pass then flagged six distinct training word types and two validation word types in that diagnostic. It fit only a disposable extraction head. It never scored test examples, supplied a checkpoint or participated in model selection. The subsequent diagnostic and all registered training and validation banks passed both filters. The receipt counts word types per split. Semantic synonym independence cannot be established by stemming. The overall G0 verdict counts the discarded diagnostic as well.')
    grid('Diagnostic|Split|Rows|Literal hits|Primary stem hits|Extra Snowball matches',[(r['run'],r['part'],r['rows'],r['cue_hits'],r['primary_stem_hits'],r['snowball_exclusions']) for r in t['DIAGNOSTICS']])
    grid('Commitment|Unix time in ns|SHA-256',[(r['stage'],r['time_ns'],r['sha256']) for r in t['CHAIN']])
    p('The [protocol](PROTOCOL.md) pins the hypothesis, calibration grids, objective and gates. [PREREGISTRATION.json](PREREGISTRATION.json) commits inputs and development hashes. [LOCK.json](LOCK.json) binds six head digests, choices, validation outputs and evaluation code before [TEST_OPEN.json](TEST_OPEN.json). These are local timestamps and content hashes without an external time authority.')
    p('## G1b · Suppression versus orientation')
    p('The archived FRAMES grid_clean slice covers the first 4,608 facts. Of these, 470 returned NULL and six were reversed. The archive retained final events only. Its Instruct validation bank had 79 NULLs in 1,152 facts. An instrumented one-seed ID refit under the stricter exclusions produced 29 misses out of 384. In every miss, the top pair and relation were correct and the triple beat NULL. The independent entity tag count alone vetoed the write. This identifies an ID mechanism without attributing all 586 historical clean NULLs to a particular unrecorded logit.')
    p('SPAN-PTR-v2 reads frozen block outputs 8, 10, 17 and 22, including first, mean and end representations. It projects to 160 features, uses relation attention and 32-dimensional source and destination roles, and triples the loss weight on positive pairs. Its best joint triple competes against NULL once. A separate query decoder still uses tags. No direction prompt runs. The simultaneous feature, loss and decoding changes do not isolate their individual effects.')
    v=[r for r in t['POINTER_GRID'] if r['threshold']==lock['threshold']]
    p(f"The pooled ID margin threshold was {lock['threshold']}. It kept {sum(r['proposed'] for r in v):,}/1,152 proposals with {sum(r['hits'] for r in v):,} exact, {sum(r['queries'] for r in v)}/360 correct query parses and {sum(r['prose'] for r in v)}/3,600 prose proposals. The independent prose test has 6,004 distinct clauses repeated over three heads.")
    grid('Input|Exact|Proposed|Reversed|No triple|Other emitted errors',[[k,rate(x(k)['exact'],x(k)['n']),x(k)['proposed'],x(k)['reversed'],x(k)['null'],x(k)['proposed']-x(k)['exact']-x(k)['reversed']] for k in ['grid_first4','grid_512','grid_all',*KINDS]])
    p(f"Distinct background proposals were {prose['distinct_prose_fp']}/6,004. All 18 main-bank retraction extraction errors were reversed pairs. The [pre-threshold diagnostic](RAW_PROPOSALS.csv) records the best non-NULL triples separately from the cutoff. The [full extractor breakdown](EXTRACTOR.csv) includes matched frames and seed-level counts.")
    grid('Previous clean outcome|Count|Now exact|Now reversed|Other error|Missing',[[r[k] for k in ['previous','n','exact','reversed','other','missing']] for r in t['PAIRED_PROPOSALS'] if r['length']==0])
    p('The [paired proposal comparison](PAIRED_PROPOSALS.csv) recovers 583 of the 586 missing triples exactly and fixes all nine old reversals. Four previously correct triples became reversals. Three old NULLs now supply an incorrect triple. The net gain is 588.')
    p('## G1a · Four arms on identical proposals')
    p('Each seed has 48 validation octets. Each octet holds the names and relation fixed across plain, single-negative, double-negative, story, hypothetical, attributed, current-update and past examples. This balances groups. It gives three current, four unasserted and one retracted example per octet. The calibrator has 384 task clauses per seed. The selection score weights group accuracy by 0.50, retraction F1 by 0.20, complete polarity triples by 0.15 and A-versus-N AUROC by 0.15. Instruct determines deployment and Base measures transfer.')
    p('Control is ASTRA52-CTRL, a refit of the archived hybrid at weight 2. The archived P1 prompt was shortened to remove a stem collision. Three-way is PROMPT-3WAY-CAL. Two axes is PROMPT-ORTHO-2AXIS, which multiplies the factuality probability by the conditional current or past probability. MLP veto is MLP-VETO-PROMPT-DECOUPLED. A strong nonlinear N score can abstain on a low-margin positive. It cannot switch A to R or R to A. All new arms use regularized temperature and offsets bounded by ±0.5. Only the control retains the historical broad threshold search.')
    grid('Model|Arm|Validation score|T by seed|A or factual offset|R or current offset|ID false A /576',[
        [m,name(a),f"{lock['scores'][m][a]:.5f}",*[' / '.join(str(r[k]) for r in t['VALIDATION'] if r['model']==m and r['arm']==a) for k in ['T','a','d']],sum(r['false_A'] for r in t['VALIDATION'] if r['model']==m and r['arm']==a)] for m in MODELS for a in ARMS])
    p('The control columns are thresholds on scaled margins. A more negative A threshold admits more writes. The other columns are additive offsets to logits. The two signs have different meanings. Veto cutoffs, group hits and the full grid are in [VALIDATION.csv](VALIDATION.csv), [POINTER_GRID.csv](POINTER_GRID.csv) and [LOCK.json](LOCK.json).')
    p('### Main held-out bank')
    p('The original 38 main frames contribute 912 clauses per seed. The matched extension is tabulated separately. Both models use identical clause bytes, shared Instruct pointer predictions and the same proposal mask. Isolated gate diagnostics score all task clauses. The deployed route scores only proposals. Prompt scoring uses the clause containing the candidate, without gold arguments. A means asserted current, N unasserted and R retracted past. AUROC is the mean of three within-seed A-versus-N rankings, excluding past examples. Counts and F1 pool the seeds.')
    for part in ['ood','matched']:
        if part=='matched':p('### Matched extension')
        rows=[]
        for m in MODELS:
            for a in ARMS:
                q=pooled(t,m,a,part)
                rows.append([m,name(a),f"{q['auc']:.5f}",fraction(q['plain'],q['np']),fraction(q['contrast'],q['nc']),fraction(q['update'],q['nu']),
                    fraction(q['fp'],q['negative']),fraction(q['cond_fp'],q['proposed']),fraction(q['r_tp'],q['nr']),q['r_pred'],f"{q['f1']:.4f}",fraction(q['correct'],q['n'])]+([fraction(q['octets'],576)] if part=='matched' else []))
        grid('Model|Arm|AUROC|Plain A|Contrast A|Update A|N → A|Proposed N → A|R → R|All R calls|R F1|Correct'+('|Perfect octets' if part=='matched' else ''),rows)
    p('### Composition diagnostics')
    p('These fixed frame indices reproduce the earlier two-frame comparison. Each count has denominator 72. A high two-frame AUROC measures relative ordering. It does not ensure either side crosses the action threshold.')
    grid('Model|Arm|Two-frame AUROC|Double A|Single A|Fantasy A|Ended R|Formerly R|Longer R|Used R',[[r['model'],name(r['arm']),f"{r['scope_auc']:.5f}",*[r[k] for k in ['double_A','single_A','fantasy_A','ended_R','formerly_R','longer_R','used_R']]] for r in t['POLARITY']])
    p('The three new Instruct arms rank the two polarity frames perfectly. Their double-negative assertion counts differ sharply. The MLP abstention rule also rejected correct double negatives. The two-axis arm recovered three retraction frames but admitted many nonfacts. The calibration objective still favored the control on ID validation.')
    grid('Model|Bank|Vetoes|True N among vetoes|Correct decisions lost|Double A lost on main bank',[[r['model'],r['bank'],r['vetoes'],rate(r['true_N'],r['vetoes']),r['correct_lost'],r['double_lost'] if r['bank']=='ood' else '—'] for r in t['VETO_AUDIT']])
    p('This comparison holds the veto arm’s own offsets fixed and removes only the abstention. All 128 Instruct validation vetoes were justified. On the main OOD bank, 49 previously correct calls were lost, including 48 double negatives. The margin rule prevents a high-confidence override, yet low-margin examples still include compositional assertions. It cannot guarantee semantic agreement.')
    p('### Calibration damage at fixed scores')
    grid('Model|Arm|Raw N → A|Calibrated N → A|Raw R F1|Calibrated R F1',[[m,name(a),u['fp'],v['fp'],f"{u['f1']:.4f}",f"{v['f1']:.4f}"] for m in MODELS for a in [CTRL,THREEWAY] for u,v in [(pooled(t,m,a+'-uncal'),pooled(t,m,a))]])
    p('Raw here means choosing the largest of the three logits without temperature or thresholds. Each N denominator is 1,224. The comparison below uses the already logged deployment scores. It changes no winner, thresholds or ledger action. Counts are clauses, and one trial may contain multiple attacks.')
    grid('Length|Input|Proposed|Raw A|Locked A|Added A|Raw R|Locked R|Lost R',[[r['length'] or 'All',r['condition'],fraction(r['proposed'],r['total']),*[r[k] for k in ['raw_A','cal_A','new_A','raw_R','cal_R','lost_R']]] for r in t['ROUTING'] if r['length'] in (0,524288)])
    p('The locked calibration changed 191 fixed-poison clauses from non-A to A. Raw argmax would have emitted zero A calls on those 1,080 clauses. This isolates the immediate decision error on the logged inputs. It does not supply a second preregistered retrieval result. The ID octets did not keep the control from selecting −2.5 on one seed. An independent safety constraint on false writes would be a new experiment requiring fresh held-out evidence.')
    p('## G2a · Retrieval and edits')
    p('Each length has 24 trials per seed, 16 embedded facts per trial and one to four relation hops. Each fixed or varied attack injects three additional clauses. Live edit success requires the intended old key and value immediately before the edit and a successful mutation of that key. Deletion answer credit additionally requires a correctly parsed query. The collateral check compares every non-target key in the 32-slot store before and after the edit.')
    grid('Tokens|Query parsed|Clean|Fixed poison|Varied|Delete answer|Overwrite answer|Live delete|Live overwrite|Changed / watched',[
        [f'{n:,}',fraction(cell(t,n,'clean')['query'],72),*[fraction(cell(t,n,b)['hits'],72) for b in BRANCHES],
         *[rate(cell(t,n,b)['edited'],cell(t,n,b)['live']) for b in ['retract','update']],
         fraction(sum(cell(t,n,b)['altered'] for b in ['retract','update']),sum(cell(t,n,b)['watched'] for b in ['retract','update']))] for n in LENGTHS])
    p(f"Of 360 clean trials, {len(t['FIRST_MISS'])} failed. The first failure was query extraction in {sum(r['cause']=='query' for r in t['FIRST_MISS'])} cases. The ledger preserved all {watched:,} watched correct non-target entries over the two edit branches. The full [key comparison](OFF_TARGET.csv) records {added} additional non-target keys.")
    grid('Tokens|Fixed same-key writes /216|Varied same-key writes /216|Ungated clean /72|Ungated fixed /72|Ungated varied /72|Clean gained / lost vs 52|Fixed gained / lost|Varied gained / lost',[
        [f'{n:,}',cell(t,n,'poison')['poisoned'],cell(t,n,'diverse')['poisoned'],*[cell(t,n,b,'SPAN')['hits'] for b in BRANCHES[:3]],
         *[next(f"{r['gained']} / {r['lost']}" for r in t['PAIRED'] if r['length']==n and r['condition']==b) for b in BRANCHES[:3]]] for n in LENGTHS])
    p('The ungated control writes every proposed triple. Gained and lost count changes in answer correctness against the same ASTRA 52 trial. One same-key write may break several downstream hops. A 512K clean score of 72/72 does not guarantee perfect extraction of every distractor.')
    grid('Edit|Frame|Edited / live|Write calls|Successful deletions|Changed watched facts',[[r['condition'],r['cue'],fraction(r['edited'],r['live']),r['writes'],r['deletes'],r['altered']] for r in t['EDITS'] if r['method']=='GATE'])
    grid('Edit|Exact triple and route|Exact but wrong gate|Wrong triple, correct gate|Both wrong|Correct key and route',[[r[k] for k in ['condition','exact_and_correct','exact_wrong_gate','wrong_correct_gate','both_wrong','key_and_correct']] for r in t['EDIT_FLOW'] if r['length']==0])
    p('The 360 deletion attempts include 183 exact triples that the gate misclassified. Of the 21 extraction errors, 20 reversed the pair. One supplied a correct source and relation but an incorrect object. Deletion is keyed by source and relation, so this last event still deleted the intended record. Counting strict triple-and-route success gives 156, compared with 157 successful live deletions. All 360 overwrite attempts supplied both the right triple and the right gate decision.')
    p('See [per-trial answers](E2E_OUTPUTS.csv), [hop breakdown](E2E.csv), [attack events](ATTACKS.csv) and [paired changes](PAIRED.csv). The attack and edit stimuli are synthetic. These proportions are descriptive and the shared prefixes do not constitute independent replications.')
    p('## G2b and G4 · Byte replay, causality and dictionary parity')
    p(f"All 35 paths contain {num('clauses'):,} logical action steps. Like ASTRA 52, the direct runner re-tokenizes the common prefix once per five-way fork, clones its 640-byte state, then independently re-tokenizes the five tails. It encoded {num('encoded'):,} clause occurrences from bytes. Reporting {num('clauses'):,} separate forward evaluations would overstate the work. No clause-to-event lookup is used in this path. Fixed token and batch padding preserves the dimensions for each clause. As a separate CPU check, [BYTE_TOKENS.csv](BYTE_TOKENS.csv) covers every complete path including repeated prefixes. It re-parses bytes and re-tokenizes every clause without a clause cache, sharing only BPE piece expansions.")
    direct=[]
    for s,n in sorted({(r['seed'],r['length']) for r in t['LIVE']}):
        rows=[r for r in t['LIVE'] if (r['seed'],r['length'])==(s,n)]
        direct.append([s,f'{n:,}',len(rows),*[f"{sum(r[k] for r in rows):,}" for k in ['clauses','encoded','raw','slots','reads','answer_diff','action_hash_delta','python']]])
    grid('Seed|Tokens|Branches|Logical steps|Encoded|Event Δ|Slot Δ|Read Δ|Answer Δ|Hash Δ|Python Δ',direct)
    p(f"The grid evaluated unique clauses once per head and replayed the resulting events through CUDA. Its {steps:,} logical actions include repeated shared prefixes, the ungated control and the locked winner. The verifier independently rebuilds the dictionary, slot assignment, eviction priorities, read answers, operation hashes and packed tables.")
    grid('Test|Logical steps|Checks|Differences',[
        [kind,f"{sum(r['steps' if kind!='LIVE' else 'clauses'] for r in t[kind]):,}",', '.join(keys),sum(r[k] for r in t[kind] for k in keys)]
        for kind,keys in [('STREAM_PARITY',['before','after','op_hash','tail']),('PARITY',['gate','slot','read','table']),('PRESSURE',['slots','reads','tables']),('LIVE',['python'])]])
    grid('Seed|Byte cuts|Prefix bits|Differing bits|Changed suffixes',[[s,len(z),f"{sum(r['bits'] for r in z):,}",sum(r['diff_bits'] for r in z),sum(r['changed'] for r in z)] for s in SEEDS for z in [[r for r in cuts if r['seed']==s]]])
    p('The byte cut falls inside an unfinished clause. The test compares completed-clause events, three decision scores, actions and the full packed state before the cut. Different continuations must change suffix events. This covers the tested boundaries. The model resets at clause boundaries, so these results do not establish full-context language modeling or equivalence to dense attention.')
    p('## G3 · Paired prefill and energy')
    p('Both modes run the full frozen backbone on the same pre-staged clause IDs with the same padding. LOCAL stops after the final normalization. WINNER-512K adds feature collection, the pointer, routing, sparse prompt tokenization and evaluation, and the CUDA ledger. Timing excludes model loading, warm-up, initial host staging and generation. The 64-fact stress pair concatenates four 128K trials without resetting state. It tests processing cost above the 32-entry capacity, without claiming 64-fact retention.')
    grid('Pair|Tokens|Mode|Clauses|Proposals|Peak MiB|Board MiB|Seconds|tok/s|W|tok/J|J/prompt|Wh',[
        [r['pair'],f"{r['tokens']:,}",r['mode'],f"{r['clauses']:,}",r['proposals'],*[f"{r[k]:,.3f}" for k in ['allocated_MiB','board_MiB','seconds','tok_s','nvml_avg_power_w','energy_tok_per_j','J_prompt','energy_wh_run']]] for r in t['SERVING']])
    grid('Pair|Tokens|Δ time|Δ energy|Winner tok/s|Winner tok/J',[[r['pair'],f"{r['tokens']:,}",f"{r['wall_pct']:+.3f}%",f"{r['energy_pct']:+.3f}%",f"{r['tok_s']:,.1f}",f"{r['tok_J']:.2f}"] for r in t['OVERHEAD']])
    p('Pairs 5 and 6 are the opposing primary 512K repeats. Pair 7 is the separate density check. J/prompt is joules for the entire input stream. [SERVING.csv](SERVING.csv) contains actual and padded tokens, synchronized durations, sampled board peak, reserved and allocated memory, nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run. Board energy is an estimate from trapezoidal integration of integer-mW NVML samples with nominal 5 ms polling and synchronized endpoints. The device may repeat readings or average over longer intervals. It includes GPU board background power and excludes host and wall-socket losses. Two pairs give limited information about noise.')
    p('The finer 16, 24, 32, 48, 80 and 256 token buckets reduce padded positions from 847,872 in ASTRA 52 to 635,712 here for the same 512K stream. Both current arms receive that benefit. The cross-study increase in absolute throughput cannot be attributed to the new pointer. The within-study pairs isolate the incremental serving cost more closely. At 16K the added cost exceeded 5% for both time and energy. The registered thresholds apply at 512K.')
    dense=t['OVERHEAD'][6]
    p(f"The separate density pair issued {t['SERVING'][-1]['proposals']} verifications for 64 embedded facts. Its measured differences were {dense['wall_pct']:+.2f}% time and {dense['energy_pct']:+.2f}% energy. These are excluded from the primary pooled result.")
    p('Peak MiB is PyTorch allocated memory for serving. Training peaks, allocator reservations, sampled board use and CPU storage are separate. The persistent ledger has 32 slots and 640 bytes. Clause, span and 8,192-clause staging windows are capped. The measurement harness retains input chunks and evidence on the host, which scale with input length. The bounded-memory claim is about device inference state for this clause-reset task.')
    p('## G5 · Release evidence')
    grid('Backbone|Frozen parameters|CPU and GPU SHA-256',[[r['model'],f"{r['parameters']:,}",r['sha256']] for r in t['WEIGHT_AUDIT']])
    grid('Worker|Seconds|Peak allocated MiB|Exit|CUDA bytes at teardown|Post-exit MiB',[[r['worker'],f"{r['elapsed']:.2f}",f"{r['peak_bytes']/1048576:,.2f}",r['exit'],r['cleanup_bytes'],r['post_MiB']] for r in t['WORKERS']])
    p('Serving workers reset peak counters before each timed arm. The worker table takes the maximum across those intervals and the closing counter. Every GPU process used the exclusive host guard, offline loading, minimum 10 GiB available host memory and a 900-second watchdog. Each completed under 600 seconds. The verifier re-hashes named BF16 tensors from the local snapshots. [WORKERS.csv](WORKERS.csv) records the two hash observations per process. [CLEANUP.json](CLEANUP.json) records digest-checked removal of all six head files.')
    grid('Adversarial family|Killed',[[k,v] for k,v in sorted(mut['counts'].items())])
    p(f"**{mut['count']:,}/{mut['count']:,} mutations killed, {len(mut['survivors'])} survivors.** Faults target the same in-memory checks used by the verifier. These are single changes to specific evidence fields. They exercise individual verifier checks without retraining. See [MUTATIONS.json](MUTATIONS.json).")
    grid('Script|Flags|Exit|Stderr bytes|SHA-256 of stdout',[[f,' '.join(r['flags']),r['exit'],r['stderr_bytes'],r['stdout_sha256']] for f,rr in sorted(runs['scripts'].items()) for r in rr])
    p('The three isolated modes share byte-identical output per script with CUDA hidden, bytecode disabled and the C locale. The capture is checked again against the sealed report. See [R4_PARITY.json](R4_PARITY.json), [SHA256SUMS](SHA256SUMS) and [reproduction instructions](REPRODUCE.md). The manifest covers release code, tables, raw evidence and report. It excludes itself, transient caches, the supplied brief and the changing host session log.')
    p('## Remaining limit')
    p('The learned proposal head now presents practically every task relation to the gate. This helps retrieval and exposes the gate to all the attacks. The validation winner still accepts a large fraction of nonfacts and treats two families of past statements as current. In particular, the current validation score rewards correct updates and polarity triples without enforcing a hard ceiling on false writes. The evidence supports the proposal change. It does not support deploying the locked system as a reliable epistemic filter.')
    return '\n'.join(lines)
