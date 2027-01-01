labels = open("train.y","rb").read()
recipe = lens_program(images("train.x",min(learn_from,len(labels))),**options)
with open("lens","wb") as f:
    f.write(recipe)
print(*game,file=open("schedule","w"))
