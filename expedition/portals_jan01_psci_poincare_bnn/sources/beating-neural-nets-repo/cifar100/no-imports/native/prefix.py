# Assemble an existing classifier's positive and negative votes.
# No imports. All words, including constant terms, are in the file.
def constant(k):
    value=min(64,max(0,32-k))
    return bytes([0,0,0,0,value,4])
def votes(path):
    f=open(path,'rb')
    bias=list(f.read(100))
    records=[]
    while x:=f.read(19):records.append(x[:5:-1]+x[:6])
    return records,bias
def pay(bias):
    center=sorted(bias)[50]
    # Reuse words for the high bits, then spell out the low ones.
    for sign in (-1,1):
        n=[max(0,(v-center)*sign)for v in bias]
        for k in [12,8,4,2,1]:
            while max(n)>=k:
                mask=sum(1<<i for i,v in enumerate(n) if v>=k)
                n=[v-k if v>=k else v for v in n]
                yield mask.to_bytes(13,'little')+constant(k*sign)
def write(name,r):
    open(name,'wb').write(open('prefix','rb').read()+b''.join(r))
if __name__=='__main__':
    table,bias=votes('input.model')
    write('every-byte',table+list(pay(bias)))
