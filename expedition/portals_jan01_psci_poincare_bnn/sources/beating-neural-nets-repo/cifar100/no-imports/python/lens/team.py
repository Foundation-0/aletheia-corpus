def pipes(rank,master=False):
    p="team/"+str(rank)
    down=open(p+".in","wb"if master else"rb")
    up=open(p+".out","rb"if master else"wb")
    return (down,up)if master else(up,down)


def send(f,message):
    f.write(message)
    f.flush()


def receive(f,count):
    data=f.read(count)
    if len(data)!=count:raise IOError("lost worker")
    return data


def pack(values):
    return b''.join(x.to_bytes(8,"little")for x in values)


def share(size,j):
    return size*j//team


team=int(open("team/size").read())
labels=open("train.y","rb").read()
n=len(labels)
bias=repeated(100)<<63
epochs,batch,gap=game
