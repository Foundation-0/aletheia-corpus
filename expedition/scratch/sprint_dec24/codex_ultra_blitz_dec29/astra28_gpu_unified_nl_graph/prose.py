"""English data generator. Positions refer to the punctuation byte, zero based."""
import hashlib
import random
import re
import unicodedata

TRAIN = """Arthur Alice Aaron Anita Andy Amber Brian Bruce Betty Blake Chris Clara
Colin Carol Cathy Dale Diana Eric Emma Ethan Edna Fiona Faith Flora Grace Harry
Helen Henry Irene Jason Julia Kate Kevin Lily Laura Mary Miles Nancy Neil Nora
Oscar Peter Rose Ruth Sarah Simon Tara Zane""".split()
TEST = """Aiden Anya Ayla Adela Alina Ashlyn Bria Briony Briar Bonny Chloe Chaz
Cleo Cara Cassie Dora Elsa Eileen Elise Elora Enid Fleur Frida Gail Hallie Hailey
Ines Jada Joanie Kayla Kiara Kyla Lola Lexi Mila Maisie Maeve Margo Nell Noelle
Opal Orla Renee Rina Samir Silas Sadie Talia""".split()
REL = ['mentor', 'friend', 'partner']
WRITES = [
    ['{x} has {y} as a {r}.', '{x} considers {y} a {r}.', 'The {r} of {x} is {y}.'],
    ['For {x}, {y} now serves as a {r}.', 'The new {r} assigned to {x} is {y}.',
     '{x} now counts {y} as a trusted {r}.']
]
QUESTIONS = [
    ['Who is the {r} of {x}?', 'Can you name the {r} of {x}?'],
    ['Could you tell me who serves as the {r} of {x}?',
     'Do you know the name of the {r} of {x}?']
]
NEG = [
    'For now, the new plan is a secret.', 'Who has the map?', 'Do you know the time?',
    'The work assigned to me counts as a test.', 'Could the author be trusted?',
    'Can you tell me who serves on the board?', 'The person considers a new role.',
    'The name of the town is hard to say.', 'Do you know a friend of mine?',
    'The mentor is here.', 'Who is a good partner?', 'The trusted partner left.',
    'For once the plan worked!', 'Can you tell me a story?', 'The day is over.'
]
SUITES = ['one','two','three','overwrite']


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def validate():
    check(len(set(TRAIN+TEST))==96 and len(TRAIN)==len(TEST)==48,'vocab')
    check(all(x.isalpha() and x.isascii() and 4<=len(x)<=7 for x in TEST+TRAIN),'name')
    for items in [WRITES,QUESTIONS]:
        check(set(items[0]).isdisjoint(items[1]),'template')


def fact(rng,test,x,r,y):
    return rng.choice(WRITES[test]).format(x=x,y=y,r=REL[r])


def query(rng,test,x,chain):
    r=' of the '.join(REL[i] for i in reversed(chain))
    return rng.choice(QUESTIONS[test]).format(x=x,r=r)


def short(rng):
    h=rng.randint(1,3)
    names=rng.sample(TRAIN,6)
    chain=rng.choices(range(3),k=h)
    facts=[fact(rng,0,names[i],r,names[i+1]) for i,r in enumerate(chain)]
    rng.shuffle(facts)
    if rng.randrange(3)==0:
        facts.insert(0,fact(rng,0,names[0],chain[0],names[-1]))
    facts.insert(rng.randrange(len(facts)+1),rng.choice(NEG))
    text=' '.join(facts+[query(rng,0,names[0],chain),names[h]+'.'])
    check(len(text)<=256,'episode')
    return text


def pool(raw):
    text=unicodedata.normalize('NFKD',raw.decode()).encode('ascii','ignore').decode()
    text=re.sub(r'[^A-Za-z0-9 ,;:!?."\'()-]+',' ',text.replace('@-@','-'))
    text=re.sub(r' +([.,;:?!])',r'\1',re.sub(' +',' ',text))
    by_size={}
    for s in re.split(r'(?<=[.?!]) ',text):
        if (25<=len(s)<=380 and s[0].isupper() and s[-1] in '.?!'
            and s.count(' ')>=4 and not set(re.findall('[A-Za-z]+',s)).intersection(TRAIN+TEST)):
            by_size.setdefault(len(s)+1,[]).append(s+' ')
    return by_size


def filler(rng,p,n):
    out=''
    while n>300:
        k=rng.randint(90,210)
        if k in p:
            out+=rng.choice(p[k])
            n-=k
    if n in p:
        return out+rng.choice(p[n])
    for k in range(n//2,24,-1):
        if k in p and n-k in p:
            return out+rng.choice(p[k])+rng.choice(p[n-k])
    raise ValueError(('gap',n))


def generate(seed,t,d,suite,p,count=128):
    """Two versions differ only in the destination of the decisive edge."""
    rng=random.Random(1000000*seed+10*t+SUITES.index(suite))
    h=[1,2,3,1][SUITES.index(suite)]
    for pair in range(count):
        names=rng.sample(TEST,36)
        chain=rng.choices(range(3),k=h)
        x=names[0]
        latest=suite=='overwrite'
        stale=names[4] if latest else ''
        y=names[h]
        other=rng.choice([z for z in TEST if len(z)==len(y) and z not in names[:5]])
        unused=[z for z in TEST if z not in names[:5]+[other]]
        rng.shuffle(unused)
        edges=[(names[i],r,names[i+1]) for i,r in enumerate(chain)]
        if latest:
            edges.insert(0,(x,chain[0],stale))
        decisive=len(edges)-1
        edges.append((x,(chain[0]+1)%3,unused.pop()))
        while len(edges)<16:
            edges.append((unused.pop(),rng.randrange(3),unused.pop()))
        order=list(range(1,16))
        rng.shuffle(order)
        order.insert(0,0)
        q=query(rng,1,x,chain)
        prefix=''
        gold=[]
        for j,i in enumerate(order):
            a,r,b=edges[i]
            s=fact(rng,1,a,r,b)
            if j==0:
                end=t-d
            else:
                end=t-d+int(j*(d-len(q)-1)/16)+rng.randint(-35,35)
            prefix+=filler(rng,p,end-len(s)-len(prefix))
            if i==decisive:
                offset=len(prefix)+s.index(b)
            prefix+=s+' '
            gold.append([len(prefix)-2,a,[r],b])
        prefix+=filler(rng,p,t-len(q)-len(prefix))+q
        gold.append([t-1,x,chain,''])
        check(len(prefix)==t and prefix.isascii() and prefix.isprintable() and
              not set('|~').intersection(prefix) and gold[0][0]==t-1-d,'format')
        for variant,target in enumerate([y,other]):
            text=prefix[:offset]+target+prefix[offset+len(target):]
            labels=[row.copy() for row in gold]
            labels[order.index(decisive)][3]=target
            yield text.encode(),dict(pair=pair,variant=variant,gold=labels,target=target,
                stale=stale,offset=offset,pin=hashlib.sha256(text.encode()).hexdigest())


validate()
