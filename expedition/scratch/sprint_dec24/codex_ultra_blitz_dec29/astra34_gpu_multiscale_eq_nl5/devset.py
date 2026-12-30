"""Development only. New compositions, independent pseudowords, validation filler."""
import random
import prose

ACTIVE=['For {x}, {y} now is a trusted {r}.','The trusted {r} of {x} is {y}.',
        '{x} now considers {y} a close {r}.','The close {r} chosen by {x} is {y}.',
        'For {x}, {y} acts as a close {r}.','{x} picked {y} as a close {r}.']
PASSIVE=['{y} is a close {r} for {x}.','{y} was chosen as a close {r} by {x}.',
         'As a {r}, {y} was picked by {x}.','{y} is the trusted {r} of {x}.']
QUERY=['Please name the {r} of {x}?','Can you tell me the {r} of {x}?']

def rows(seed,pool):
    rng=random.Random(seed+870000)
    for fmts,orig in zip([ACTIVE,PASSIVE,QUERY],[prose.WRITES,prose.REVERSED,prose.QUESTIONS]):
        prose.check(set(fmts).isdisjoint(orig[0]+orig[1]),'dev overlap')
    names=[]
    while len(names)<96:
        word=''.join(rng.choice('bcdfghjklmnprstvwz' if j%2==0 else 'aeiou') for j in range(rng.choice([4,4,5,5,6,7]))).title()
        if word not in names+prose.TRAIN+prose.TEST:
            names.append(word)
    for i in range(768):
        people=rng.sample(names,4)
        chain=rng.choices(range(3),k=3)
        text=prose.filler(rng,pool,280)
        gold=[]
        for j,r in enumerate(chain):
            src,dst=people[j:j+2]
            text+=rng.choice(PASSIVE if j==2 and i%2 else ACTIVE).format(x=src,y=dst,r=prose.REL[r])
            gold.append([len(text)-1,src,[r],dst])
            text+=' '
        rel=' of the '.join(prose.REL[j] for j in reversed(chain))
        text+=rng.choice(QUERY).format(x=people[0],r=rel)
        gold.append([len(text)-1,people[0],chain,''])
        prose.check(len(text)<=512,'dev length')
        yield text.encode().ljust(512),gold
