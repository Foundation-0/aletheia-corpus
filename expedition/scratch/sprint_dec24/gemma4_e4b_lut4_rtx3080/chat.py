from common import *
from protocol import grade,repeated,protocol
from teacher import checked
import ast,re
questions={
    'arithmetic':'What is 17 + 25? Reply with just the number.',
    'python':'Write a Python function square(x) that returns x squared. Give only the two lines of Python code, without Markdown.',
    'science':'If the volume of a fixed quantity of ideal gas is halved at constant temperature, what happens to its pressure? Explain why in one sentence.',
    'prose':'In two short sentences, tell a story about a lighthouse keeper who finds a lost letter.'}
def code_ok(text):
    # Inspect syntax only. Never execute model output.
    try:
        fn,=ast.parse(text.replace("```python","").replace("```","").strip()).body
        statement,=fn.body
        if not (isinstance(fn,ast.FunctionDef) and fn.name=='square' and len(fn.args.args)==1 and fn.args.args[0].arg=='x' and isinstance(statement,ast.Return)): return False
        return ast.unparse(statement.value) in ('x * x','x ** 2','pow(x, 2)')
    except (TypeError,ValueError,AttributeError,SyntaxError): return False
def step(model,ids,past=None):
    y=model(input_ids=torch.tensor([ids],device='cuda'),cache=past,use_cache=True,logits_to_keep=1)
    return checked(y.logits[0,-1]),y.cache

def generate(model,ids,p):
    tokens=[]
    past=None
    for j in range(p['max_new_tokens']):
        logits,past=step(model,ids if j==0 else [t],past)
        t=int(logits.argmax())
        tokens.append(t)
        if t in p['stop']: break
    return tokens


def run(s,arm):
    tok=tokenizer()
    check(protocol(tok)==P,'template')
    m=load_model(arm)
    answers={}
    for i,ids in enumerate(P['prompt_ids']):
        tokens=generate(m,ids,P)
        text=tok.decode(tokens,skip_special_tokens=True)
        passed=grade(i,text) and tokens[-1] in P['stop']
        if arm in ('bf16','ih4'):
            check(tokens==PRIOR[arm]['examples'][f'P{i+1}']['token_ids'],'original prompt tokens')
        answers[f'P{i+1}']=dict(ids=tokens,completion=text,passed=passed,stopped=tokens[-1] in P['stop'],triple_repeat=repeated(tokens))
        print(i,repr(text),passed)
    sanity={}
    for name,prompt in questions.items():
        ids=tok.apply_chat_template([dict(role='user',content=prompt)],tokenize=True,add_generation_prompt=True,
                                    enable_thinking=False,return_dict=False)
        tokens=generate(m,ids,dict(P,max_new_tokens=96))
        text=tok.decode(tokens,skip_special_tokens=True)
        match={'arithmetic':text.strip()=='42','python':code_ok(text),
            'science':bool(re.search(r'doubl|twice|factor of (?:2|two)',text,re.I)),
            'prose':'letter' in text.lower() and 'keeper' in text.lower()}[name]
        sanity[name]=dict(prompt=prompt,input_ids=ids,completion=text,ids=tokens,
                          stopped=tokens[-1] in P['stop'],triple_repeat=repeated(tokens),screen=match)
        print(name,repr(text),match)
    save(f'chat-{arm}.json',dict(original=answers,sanity=sanity))
