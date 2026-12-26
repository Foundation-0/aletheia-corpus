import json,subprocess,sys
SID=open('mcp_session.env').read().split('SID=')[1].strip()
def call(i,method,params):
    payload=json.dumps({"jsonrpc":"2.0","id":i,"method":method,"params":params})
    r=subprocess.run(["curl","-s","-m","25","-X","POST","https://mcp.autoprize.org/mcp",
        "-H","Content-Type: application/json","-H","Accept: application/json, text/event-stream",
        "-H",f"Mcp-Session-Id: {SID}","-d",payload],capture_output=True,text=True)
    for line in r.stdout.splitlines():
        if line.startswith("data: "):
            return json.loads(line[6:])
    try: return json.loads(r.stdout)
    except: return {"raw":r.stdout[:300],"err":r.stderr[:200]}
def show(d,maxlen=700):
    s=json.dumps(d,ensure_ascii=False)
    print(s[:maxlen])
