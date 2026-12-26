import importlib.util
spec=importlib.util.spec_from_file_location("p","scripts/probe_w13a_changed_code_and_prefix_q.py")
p=importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
np=p.np
orig=p.w.prefixes
def trie(rows):
 ids,end,path,pos=orig([z+[-i-1] for i,z in enumerate(rows)])
 back=(ids>=0).long().cumsum(0)-1
 return ids[ids>=0],back[path[end,pos[end]-1]],back[path[ids>=0,:-1]],pos[ids>=0]
p.w.prefixes=trie
pan=np.r_[p.A,p.S]
for name in "BI":
 d=p.pin(name)
 tok=p.w8.tokenizers.Tokenizer.from_file(d["path"]+"/tokenizer.json")
 with p.torch.inference_mode(),p.w8.safetensors.safe_open(p.w8.PATHS[name]/"model.safetensors",framework="pt",device="cpu") as f:
  n=p.Decoder(name,f.get_tensor,d)
  rows=[]; labs=[]
  for mode in range(9):
   for k,fmt in enumerate(["a single digit","a single English word"]):
    ins=f"Write the answer as {fmt}.\n"
    alt=["digits","words"][k]
    ex="10 + 10 = {}\n20 - 10 = {}\n".format(*[("20","10"),("twenty","ten")][k])
    both="Digits:\n10 + 10 = 20\n20 - 10 = 10\nWords:\n10 + 10 = twenty\n20 - 10 = ten\n"
    prompts=[]
    for j in pan:
     s=p.DIGIT[j][:-1]
     gap="" if k else " "
     second = "Return the result using "+["one numeral","one English word"][k]+".\n"
     tail = s[:-2]+'\nAnswer: "'
     alt2 = s[:-2]+'\n'+["Digit","Word"][k]+': "'
     z=[ins+alt2,second+alt2,ins+tail,second+tail,ins+s[:-1],second+s[:-1],ins+s[:-2]+'\nAnswer in '+alt+': "',second+s[:-2]+'\nAnswer in '+alt+': "',second+ex.replace("= ","=")+s][mode]
     prompts.append(tok.encode(z,add_special_tokens=False).ids)
    rows.extend(prompts)
    labs.append((mode,k))
  top,_=p.score(n,p.native(n,rows)["Exit"],d["word"])
  for (m,k),t in zip(labs,top.reshape(-1,68)):
   code=np.array([d["answer"],[d['forms'][s][0] for s in p.WORDS] if True else d["word"]][k])
   hit=t==code[p.Y[pan]]
   print(name,m,k,hit[:36].sum(),hit[36:].sum(),np.isin(t,code).sum(),[tok.id_to_token(int(x)) for x in t[:5]],flush=True)
