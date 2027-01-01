with open("model","rb") as f:
    lens = Lens(f)
    judge = read_rule(f)
with open("query.x","rb") as f,open("pred","wb") as out:
    while blob:=f.read(3072):
        scores = judge(lens(blob))
        out.write(bytes([scores.index(max(scores))]))
