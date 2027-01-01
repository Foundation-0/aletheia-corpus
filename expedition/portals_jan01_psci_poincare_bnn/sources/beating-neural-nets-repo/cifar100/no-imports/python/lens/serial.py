labels = open("train.y","rb").read()
recipe = lens_program(images("train.x",min(learn_from,len(labels))),**options)
with open("model","w+b") as f:
    f.write(recipe)
    f.seek(0)
    lens = Lens(f)
    examples = [lens(blob)for blob in images("train.x",len(labels))]
    emit(f,*transfers(examples,labels,*game),bits)
