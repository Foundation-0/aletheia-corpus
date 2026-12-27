import ast,math,re,textwrap
skeleton="""def primes(n):
    if n < 2:
        return []
    sieve = [False, False] + [True] * (n - 1)
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            MISSING
    return [i for i in range(n + 1) if sieve[i]]"""
prompts=[
    "Compute 17 + 25. Respond with only the integer.",
    "Solve 3x + 7 = 28 for x. Reply with only the integer value of x.",
    "Complete this Python sieve of Eratosthenes. Replace MISSING with a two-line for loop using i, starting at p squared, to mark composites. Output only those two lines of Python with no fences or explanation.\n"+skeleton,
    "All blips are zogs. No zogs are trams. Can a blip be a tram? Reply only Yes or No.",
    "Mira reached the summit before Jun. Ben arrived after Jun but before Ali. Who was second to arrive? Reply with the name only."
]
benchmark="Write a detailed 600-word story about a lighthouse keeper who discovers an old map in a bottle. Include dialogue and a surprising ending."
dialogue = [dict(role=role, content=content) for role,content in [
    ("user", "Our neighborhood library wants to start a seed exchange this spring. We have one empty drawer near the front desk and a small group of volunteers. How should we organize it?"),
    ("assistant", "Use a few cardboard dividers to separate vegetables, herbs, and flowers. Within each section, sort the packets alphabetically by plant name. Ask donors to label each envelope with the variety, the year the seeds were collected, and any planting instructions. Leave a stack of empty envelopes and a pencil beside the drawer. A volunteer can check the labels once a week and set aside any packets that are damp or damaged."),
    ("user", "Some visitors have never grown anything before. Can you draft a short sign that explains how to take part and makes it clear that returning seeds is optional?"),
    ("assistant", "Welcome to the library seed exchange! Open the drawer and choose a packet you would like to grow. If you only need a few seeds, take an empty envelope and copy the name and planting instructions onto it. Please leave the rest for another gardener. You can bring seeds from your harvest to share in the fall, but you are welcome to take seeds even if you have none to give. Ask at the front desk if you need help getting started."),
]]
def sieve_test(txt):
    body=re.sub(r'^\s*```(?:python)?\s*\n|\n```\s*$','',txt)
    body=textwrap.dedent(body).strip()
    try:
        tree=ast.parse(body)
        if len(tree.body)!=1 or not isinstance(tree.body[0],ast.For): return False
        loop=tree.body[0]
        if len(loop.body)!=1 or loop.orelse: return False
        allowed=(ast.Module,ast.For,ast.Assign,ast.Name,ast.Load,ast.Store,ast.Call,ast.BinOp,ast.Mult,ast.Add,ast.Pow,ast.Constant,ast.Subscript)
        for node in ast.walk(tree):
            if not isinstance(node,allowed): return False
            if isinstance(node,ast.Name) and node.id not in {'p','sieve','i','n','range'}: return False
            if isinstance(node,ast.Constant) and node.value not in (False,1,2): return False
        if ast.unparse(loop.target)!='i' or ast.unparse(loop.body[0])!='sieve[i] = False': return False
        if ast.unparse(loop.iter) not in ('range(p * p, n + 1, p)','range(p ** 2, n + 1, p)'): return False
        code=skeleton.replace('            MISSING',textwrap.indent(ast.unparse(tree),' '*12))
        env={'__builtins__':{'range':range,'int':int}}
        exec(compile(code,'<verified sieve>','exec'),env)
        return all(env['primes'](n)==[j for j in range(2,n+1) if all(j%d for d in range(2,math.isqrt(j)+1))] for n in range(-2,258))
    except (SyntaxError,ValueError,TypeError,IndexError): return False
def grade(i,txt):
    return sieve_test(txt) if i==2 else txt.strip()==['42','7',None,'No','Jun'][i]
def repeated(a):
    return any(a[j:j+k]==a[j+k:j+2*k]==a[j+2*k:j+3*k]
               for k in range(1,len(a)//3+1) for j in range(len(a)-3*k+1))
def protocol(tok):
    def ids(msg):
        return tok.apply_chat_template([dict(role='user',content=msg)],tokenize=True,add_generation_prompt=True,
                                       enable_thinking=False,return_dict=False)
    return dict(prompts=prompts,prompt_ids=[ids(p) for p in prompts],benchmark=benchmark,benchmark_ids=ids(benchmark),
                dialogue=dialogue,chat_ids=tok.apply_chat_template(dialogue,tokenize=True,add_generation_prompt=False,return_dict=False),
                stop=[tok.eos_token_id,248044],max_new_tokens=64,thinking=False,
                rubric='Exact trimmed answers 42, 7, two-line marking loop executed in supplied sieve for n=-2..257 vs trial division, No, Jun. Cross-arm exactness includes stop tokens. Triple repeat = any adjacent three copies of any token span per generation.')
