from common import *
from decode import forward
from jinja2 import Environment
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
def run(s,arm):
    model,tok=load(arm),tokenizer()
    template=Environment().from_string((src/'chat_template.jinja').read_text())
    answers={}
    for k,prompt in questions.items():
        formatted=template.render(messages=[dict(role='user',content=prompt)],add_generation_prompt=True,enable_thinking=False)
        encoded=[1]+tok.encode(formatted,add_special_tokens=False).ids
        ids=torch.tensor([encoded],device='cuda')
        words=[]
        past=None
        for _ in range(96):
            ids,past=forward(model,ids,past)
            token=ids.item()
            if token in (2,11): break
            words.append(token)
        text=tok.decode(words,skip_special_tokens=False)
        repeats=[(i,w) for i in range(len(words)) for w in range(1,(len(words)-i)//3+1) if words[i:i+w]*3==words[i:i+w*3]]
        garble=any(c in text for c in ['<|','<think','</think','\ufffd','\x00']) or not text.strip()
        match={'arithmetic':text.strip()=='42','python':code_ok(text),
            'science':bool(re.search(r'doubl|twice|factor of (?:2|two)',text,re.I)),
            'prose':'letter' in text.lower() and 'keeper' in text.lower()}[k]
        answers[k]=dict(prompt=prompt,input_ids=encoded,completion=text,ids=words,stopped=token in (2,11),triple_repeats=repeats,garble_flag=garble,screen=match)
        print(k,repr(text),match,repeats)
    save(f'chat-{arm}.json',answers)
