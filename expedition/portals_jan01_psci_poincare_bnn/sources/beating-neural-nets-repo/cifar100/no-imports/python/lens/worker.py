rank=int(input())
up,down=pipes(rank)

# First share out the images, so no image needs to be examined twice.
with open("lens","rb") as f:lens=Lens(f)
path="team/"+str(rank)
files=[open(path+"."+str(j)+".votes","wb")for j in range(team)]
cuts=None
with open("train.x","rb") as images:
    start,end=share(n,rank),share(n,rank+1)
    images.seek(start*3072)
    for i in range(start,end):
        row=memoryview(lens(images.read(3072)))
        if cuts is None:
            d=len(row)
            cuts=[slice(share(d,j),share(d,j+1))for j in range(team)]
        for f,fragment in zip(files,cuts):
            f.write(row[fragment])
for f in files:f.close()
del lens
send(up,d.to_bytes(4,"little"))
receive(down,1) # everyone has finished writing

# Now share out the features. A texture will have exactly one voter.
size=share(d,rank+1)-share(d,rank)
raw=memoryview(b''.join(open("team/"+str(j)+"."+str(rank)+".votes","rb").read()for j in range(team)))
assert len(raw)==size*n
rows=[raw[i:i+size]for i in range(0,len(raw),size)]
mean=[ratio(256*sum(col),n)for col in zip(*rows)]
length=int(16*d**.5+.5)
send(up,pack(sum((256*v-m)**2 for v,m in zip(row,mean))for row in rows))
norms=memoryview(receive(down,8*n)).cast("Q")
features=[memoryview(bytes(uchar(ratio((256*v-m)*length,norm))^128 for v,m in zip(row,mean))).cast("b")
          for row,norm in zip(rows,norms)]
del raw,rows

# Sum the same ballot as in the serial game, collectively.
marks=[1<<(64*c)for c in range(100)]
W,A=[0]*size,[0]*size
for round_ids in shuffled(n,epochs):
    for j in range(0,n,batch):
        ids=round_ids[j:j+batch]
        support=(bias+sum(map(int.__mul__,features[i],W))for i in ids)
        send(up,b''.join(s.to_bytes(800,"little")for s in support))
        challengers=receive(down,len(ids))
        mistakes=[(i,c)for i,c in zip(ids,challengers)if labels[i]!=c]
        if mistakes:
            columns=zip(*(features[i]for i,c in mistakes))
            changes=[marks[labels[i]]-marks[c]for i,c in mistakes]
            W=[v+sum(map(int.__mul__,col,changes))for v,col in zip(W,columns)]
        A=list(map(int.__add__,A,W))
with open(path+".final","wb") as f:
    for m,weights in zip(mean,A):
        f.write(m.to_bytes(2,"little")+(bias+weights).to_bytes(800,"little"))
send(up,b"!")
