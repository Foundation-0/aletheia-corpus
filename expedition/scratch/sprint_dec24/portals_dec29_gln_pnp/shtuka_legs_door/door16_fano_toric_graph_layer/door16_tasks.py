"""CPU-only generators. An evaluation batch contains the base and three relabelings."""
from itertools import permutations
import torch
from torch.nn.functional import one_hot

from verify_door16_fano_toric_exact import LINES

EVAL = {"T1": (3,), "T2": (32,64,128), "T3": (32,)}
VIEWS = 4
CLASSES = {"T1": 2, "T2": 24, "T3": 4}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def generator(seed):
    return torch.Generator(device="cpu").manual_seed(seed)


def det(m):
    a,b,c = m.unbind(1)
    return (a[:,0]*(b[:,1]*c[:,2]-b[:,2]*c[:,1])
            +a[:,1]*(b[:,2]*c[:,0]-b[:,0]*c[:,2])
            +a[:,2]*(b[:,0]*c[:,1]-b[:,1]*c[:,0]))


def gram_key(g):
    # Trace of primitive integral Gram, invariant under vertex permutations,
    # signed coordinate changes and common rational rescaling.
    entries = g.flatten(1).abs()
    divisor = entries[:,0]
    for col in entries.unbind(1)[1:]:
        divisor = torch.gcd(divisor,col)
    return g.diagonal(dim1=1,dim2=2).sum(1)//divisor.clamp_min(1)


def triples(n, g, test):
    require(n % 2 == 0, "T1 pairing")
    pool = []
    for _ in range(100):
        m = torch.randint(-4,5,(n*5,3,3),generator=g)
        gram = m @ m.transpose(1,2)
        volume = det(m)
        norms = gram.diagonal(dim1=1,dim2=2)
        valid = ((volume != 0) & (25*volume.square() >= 4*norms.prod(1))
                 & ((gram_key(gram) % 5 == 0) == test))
        pool.append(m[valid])
        if sum(len(t) for t in pool) >= n//2:
            break
    m = torch.cat(pool)[:n//2]
    require(len(m) == n//2, "T1 rejection bound")
    supports = torch.tensor(LINES)[torch.randint(7,(n//2,),generator=g)]
    x = m @ one_hot(supports,7)
    # Flip the first active coordinate and one unused coordinate, determinant +1.
    unused = (one_hot(supports,7).sum(1) == 0).long().argmax(1)
    signs = 1 - 2*(one_hot(supports[:,0],7) + one_hot(unused,7))
    raw = torch.cat((x, x*signs[:,None,:]))
    y = (det(m) > 0).long()
    labels = torch.cat((y,1-y))
    order = torch.randperm(n,generator=g)
    raw, labels = raw[order], labels[order]
    gs = raw @ raw.transpose(1,2)
    require(bool(((gram_key(gs) % 5 == 0) == test).all()), "T1 split")
    views = []
    for index, (a,b,t) in enumerate(((1,1,1),(-1,1,1),(1,-1,1),(1,1,-1))):
        sign = torch.tensor([a,b,a*b,t,a*t,b*t,a*b*t])
        require(bool((sign[torch.tensor(LINES)].prod(1) == 1).all()), "G2 sign")
        p = torch.tensor(tuple(permutations(range(3)))[index])
        views.append(((raw[:,p]*sign).float(), p.argsort().expand(n,3), labels))
        if not test:
            break
    return views


S4 = tuple(permutations(range(4)))
MATRICES = one_hot(torch.tensor(S4),4).flatten(1).float()
# For row vectors acting on the right, e_i P Q = e_{q(p(i))}.
PRODUCT = torch.tensor([[S4.index(tuple(q[i] for i in p)) for q in S4] for p in S4])
INVERSE = (PRODUCT == 0).long().argmax(1)
CONJ = torch.stack([PRODUCT[PRODUCT[i],INVERSE[i]] for i in (0,1,8,17)])


def prefixes(word):
    current = torch.zeros(word.size(0),dtype=torch.long)
    result = []
    for token in word.unbind(1):
        current = PRODUCT[current,token]
        result.append(current)
    return torch.stack(result,1)


def words(n, length, g, test):
    word = torch.randint(24,(n,length),generator=g)
    if test:
        require(n % 24 == 0, "S4 balance")
        target = torch.randperm(n,generator=g) % 24
        first = prefixes(word[:,:-1])[:,-1]
        word[:,-1] = PRODUCT[INVERSE[first],target]
    labels = prefixes(word)
    if test:
        require(torch.equal(labels[:,-1],target), "S4 target")
    views = []
    for mapping in CONJ:
        transformed = mapping[word]
        truth = mapping[labels]
        require(torch.equal(prefixes(transformed),truth), "conjugation")
        views.append((MATRICES[transformed], torch.empty((n,0),dtype=torch.long),
                      truth[:,-1] if test else truth))
        if not test:
            break
    return views


def graph_truth(flags, edges):
    # Independent successor walk. Count the first return even when N is a
    # multiple of a shorter cycle and the source is revisited several times.
    n,size = edges.shape
    ids = torch.arange(n)
    source = flags[:,:,1].argmax(1)
    target = flags[:,:,2].argmax(1)
    point = source
    period = torch.zeros_like(point)
    reached = torch.zeros_like(point)
    for k in range(1,size+1):
        point = edges[ids,point]
        period = torch.where((period == 0) & (point == source),k,period)
        reached |= (point == target).long()
    require(bool((period >= 3).all()), "missing cycle")
    return 2*reached + period%2


def graphs(n, size, g, test):
    require(n % 4 == 0 and size in (12,32), "graph sizes")
    labels = torch.randperm(n,generator=g)%4
    # Plant a distinguished cycle. The complement is an independent random
    # permutation. No edge type, IDs, period or rollout counter is exposed.
    base = torch.arange(size).expand(n,size)
    edges = torch.empty_like(base)
    roles = torch.zeros_like(edges)
    for i,y in enumerate(labels.tolist()):
        options = list(range(3 if y%2 else 4,size,2))
        k = options[int(torch.randint(len(options),(),generator=g))]
        edges[i,:k] = (torch.arange(k)+1)%k
        edges[i,k:] = k + torch.randperm(size-k,generator=g)
        target = int(torch.randint(2,k,(),generator=g) if y >= 2
                     else torch.randint(k,size,(),generator=g))
        roles[i,0],roles[i,target] = 1,2
    views = []
    for _ in range(VIEWS if test else 1):
        p = torch.rand((n,size),generator=g).argsort(1)
        order = p.argsort(1)
        successor = p.gather(1,edges).gather(1,order)
        flags = one_hot(roles.gather(1,order),3).float()
        require(torch.equal(successor.sort(1).values,base), "not a permutation")
        require(torch.equal(graph_truth(flags,successor),labels), "graph labels")
        views.append((flags,successor,labels))
    return views


def train_length(task, step):
    return {"T1":3,"T2":2+(step+10)%11,"T3":12}[task]


def batch(task, n, length, seed, test):
    g = generator(seed)
    if task == "T1":
        views = triples(n,g,test)
    elif task == "T2":
        views = words(n,length,g,test)
    else:
        views = graphs(n,length,g,test)
    x,edges,truth = (torch.cat(parts) for parts in zip(*views,strict=True))
    if not test:
        return x,edges,truth
    shuffles = []
    for labels in truth.view(VIEWS,n):
        require(bool((labels.bincount(minlength=CLASSES[task]) == n//CLASSES[task]).all()), "balance")
        for _ in range(128):
            perm = torch.randperm(n,generator=g)
            if bool((perm != torch.arange(n)).all()):
                shuffles.append(perm)
                break
        else:
            raise RuntimeError("null derangement")
    return x,edges,truth,torch.stack(shuffles)


def check_tables():
    m = MATRICES.view(24,4,4)
    require(torch.equal(m[:,None] @ m[None,:],m[PRODUCT]), "S4 matrix multiplication")
    require(bool((PRODUCT != PRODUCT.T).any()), "abelian table")
    require(len(CONJ.unique(dim=0)) == VIEWS, "conjugation count")
