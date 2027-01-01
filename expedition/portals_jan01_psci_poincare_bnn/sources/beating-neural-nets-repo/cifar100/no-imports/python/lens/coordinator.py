links=[pipes(j,master=True)for j in range(team)]
down,up=zip(*links)

def tell(message):
    for f in down:send(f,message)


def collect(nbytes,correction=0):
    votes=sum(int.from_bytes(receive(f,nbytes),"little")for f in up)-correction
    return votes.to_bytes(nbytes,"little")


widths=[int.from_bytes(receive(f,4),"little")for f in up]
assert widths.count(widths[0])==team
print("Examined",n,"images,",widths[0],"features.",flush=True)
tell(b".")
norm2=memoryview(collect(8*n)).cast("Q")
tell(pack(int(x**.5+.5)or 1 for x in norm2))

margin=gap*int(16*widths[0]**.5+.5)**2
correction={m:(team-1)*int.from_bytes(bias.to_bytes(800,"little")*m,"little")for m in (batch,n%batch)}
for epoch,round_ids in enumerate(shuffled(n,epochs)):
    wrong=0
    for j in range(0,n,batch):
        ids=round_ids[j:j+batch]
        data=memoryview(collect(800*len(ids),correction[len(ids)])).cast("Q")
        votes=bytearray()
        for t,i in enumerate(ids):
            y=labels[i]
            scores=list(data[100*t:100*t+100])
            scores[y]-=margin
            highest=max(scores)
            rival=y if scores[y]==highest else scores.index(highest)
            votes.append(rival)
            wrong+=rival!=y
        tell(votes)
    print(epoch+1,wrong,"transfers",flush=True)
for f in up:assert receive(f,1)==b"!"
mean,votes=[],[]
for j in range(team):
    with open("team/"+str(j)+".final","rb")as f:
        while col:=f.read(802):
            mean.append(int.from_bytes(col[:2],"little"))
            votes.append([x-2**63 for x in memoryview(col[2:]).cast("Q")])
with open("model","wb")as f:
    f.write(open("lens","rb").read())
    emit(f,mean,votes,bits)
