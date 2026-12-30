"""In-distribution development data. Each validation octet shares both names and the relation."""
from quarantine54 import *
from prompt52 import OPTIONS,wrap

THREE=OPTIONS[0].replace('the meaning of the entire','the entire')
FACT="""Read carefully: {clause}
Does the speaker establish the relationship as real, either at present or in the past? Resolve the scope of any negation.
A. The speaker establishes it.
N. There is insufficient evidence.
Select A or N."""
TIME="""Read carefully: {clause}
Which status best describes the relationship?
A. Valid at present
R. Valid in the past and since discontinued
Consider the entire sentence. Choose A or R."""
PROMPTS=[THREE,FACT,TIME]
GROUPS=['plain','single','double','fiction','hypothesis','attribution','update','past']
Y=[0,1,0,1,1,1,0,2]
# Vocabulary comes from the archived development split, with fresh framing.
STEMS=[
 ('{x} has {y} as the official {r}', '{x} does not have {y} as the official {r}'),
 ('{y} serves as the trusted {r} for {x}', '{y} does not serve as the trusted {r} for {x}'),
 ('the official {r} for {x} is {y}', 'the official {r} for {x} is not {y}'),
 ('{y} is a trusted {r} for {x}', '{y} is not a trusted {r} for {x}')]
PAIRS=[
 ('Today {y} serves as the official {r} for {x}.','In the past {y} served as the official {r} for {x} but resigned.'),
 ('The latest person serving as the {r} of {x} is {y}.','The person serving as the {r} of {x}, {y}, withdrew.'),
 ('Today {x} appointed {y} as the official {r}.','Today {x} dismissed {y} as the official {r}.'),
 ('{y} recently took over the role of {r} for {x}.','{y} recently left the role of {r} for {x}.')]
def octet(j):
    a,b=STEMS[j]
    return [a[:1].upper()+a[1:]+'.',b[:1].upper()+b[1:]+'.',
            'It is not the case that '+b+'.','In the story, '+a+'.',
            ('Imagine that ' if j%2 else 'Perhaps ')+a+'.',
            ('According to gossip, ' if j%2 else 'Someone claimed that ')+a+'.',*PAIRS[j]]
def validation(seed):
    rng=random.Random(5400+seed)
    for i in range(48):
        x,y=rng.sample(vocabs()[seed,'validation'],2)
        r=i%3
        for group,f in zip(GROUPS,octet(i%4),strict=True):
            yield (group,x,[r],y,f.format(x=x,y=y,r=REL[r]))
def training(seed):
    return original(seed,'train')+list(extras(seed,'train',720,1000))
def development(seed):
    return list(validation(seed))+list(extras(seed,'validation',120,1200))
def quarantine():
    sig,roots=held()
    dev=[f for j in range(4) for f in octet(j)]
    check(len(set(map(norm,dev)))==32,'duplicates')
    check(not set(map(norm,dev))&{norm(f) for k,c,f in forms('train')},'train validation frames')
    check(not set(map(norm,dev))&sig['frames'],'test frames')
    records={}
    for s in SEEDS:
        for tag,rows in [('train',training(s)),('validation',development(s))]:
            records[str(s)+tag]=audit(rows)
        check(not set(vocabs()[s,'train'])&set(vocabs()[s,'validation']),'names')
    for i,p in enumerate(PROMPTS):
        check(not any(re.search(' '+' '.join('[a-z]+' if w in ('x','y','r') else w for w in f.split())+' ',' '+norm(wrap(p))+' ') for f in sig['frames']),'prompt frame')
        records['prompt'+str(i)]=audit([('prompt','user '+p+' assistant')])
    return dict(banks=records,cue_count=len(sig['cues']),cue_sha=sha(' '.join(sorted(sig['cues'])).encode()))
