"""Intern repeated export nodes for Nanoda without changing declarations.

Only the extension over the original MIT file can contain repetitions.
Map its nodes into a dictionary, then stream the MIT DAG once to find
identical subterms. No hash alone establishes the equality of two terms.
"""
import json, os, re, shutil
from compose_bounds11 import loads
from pathlib import Path
from array import array
from compose_bounds11 import fullnames, emit, hashfile
os.chdir(Path(__file__).resolve().parents[2])
from compose_bounds11 import work, extension_only, campana_extra, counted
certificate=work/('unshared-extension.ndjson' if extension_only else 'composed.ndjson')
original=Path('tmp/Bounds11/solution.ndjson')
out=work/('rechecked.ndjson' if os.getenv('BOUNDS11_RECHECK')=='1' else 'interned.ndjson')
if campana_extra or counted:
    out = work / 'extension.ndjson'
proof=json.loads((work/'composition.json').read_bytes())
assert hashfile(certificate)==proof['unshared_extension_sha256' if extension_only else 'combined_sha256']
assert hashfile(original)==proof['solution_sha256']
N,L,E=988053,4847,35730395
pos=original.stat().st_size
assert pos==2008353318
if extension_only:
    pos=0
# All three index sorts in the extension are local or point to original data.
# Use the offset indices throughout, including when translating external nodes.
A=re.compile(rb'^\{"app":\{"arg":(\d+),"fn":(\d+)')
def exprkey(z):
    if 'app' in z:
        a=z['app']
        return (a['arg'],a['fn'])
    return json.dumps({k:v for k,v in z.items() if k!='ie'},sort_keys=True,separators=(',',':'))
def namekey(z):
    a=z.get('str') or z['num']
    return a['pre'],a.get('str',a.get('i'))
def levelkey(z):
    return str({k:v for k,v in z.items() if k!='il'})
def convert(z,n,l,e):
    if 'in' in z:
        t=z.get('str') or z['num']
        t['pre']=n[t['pre']]
    elif 'il' in z:
        if 'param' in z:z['param']=n[z['param']]
        elif 'succ' in z:z['succ']=l[z['succ']]
        elif 'max' in z:z['max']=[l[i] for i in z['max']]
        else:z['imax']=[l[i] for i in z['imax']]
    elif 'ie' in z:
        if 'app' in z:
            t=z['app']
            t['arg']=e[t['arg']]
            t['fn']=e[t['fn']]
        elif 'const' in z:
            t=z['const']
            t['name']=n[t['name']]
            t['us']=[l[j] for j in t['us']]
        elif 'proj' in z:
            t=z['proj']
            t['typeName']=n[t['typeName']]
            t['struct']=e[t['struct']]
        elif 'sort' in z:z['sort']=l[z['sort']]
        elif not {'natVal','strVal','bvar'}.intersection(z):
            t=z.get('forallE') or z.get('lam') or z['letE']
            t['name']=n[t['name']]
            for k in ['body','type','value']:
                if k in t:t[k]=e[t[k]]
    else:
        def rec(d):
            for k in ['name','induct','ctor']:
                if k in d:d[k]=n[d[k]]
            for k in ['all','ctors','levelParams']:
                if k in d:d[k]=[n[i] for i in d[k]]
            for k in ['rhs','type','value']:
                if k in d:d[k]=e[d[k]]
            for rule in d.get('rules',[]):rec(rule)
        for t in fullnames(z):rec(t)
def intern():
    nk,lk,ek={},{},{}
    with certificate.open('rb') as f:
        f.seek(pos)
        for b in f:
            z=loads(b)
            if 'in' in z:nk[namekey(z)]=z['in']
            elif 'il' in z:lk[levelkey(z)]=z['il']
            elif 'ie' in z:ek.setdefault(exprkey(z),z['ie'])
    print('Extension',len(nk),len(lk),len(ek),flush=True)
    known={}
    upstream_exprs=set()
    n,l,e={0:0},{0:0},array('I',[0])*E
    nn,ll,ee={0:0},{0:0},{}
    with original.open('rb') as f:
        next(f)
        j=0
        for b in f:
            if b.startswith(b'{"app"'):
                a,c=A.match(b).groups()
                # The membership proof is already a subexpression of the final MIT proof.
                if j >= 35730339 or (counted and int(a) in upstream_exprs and int(c) in upstream_exprs):
                    known[(int(a),int(c))]=j
                    upstream_exprs.add(j)
                u=e[int(a)]
                if u and (v:=e[int(c)]) and (x:=ek.get((u,v))):
                    e[j]=x
                    ee[x]=j
                j+=1
                continue
            z=loads(b)
            if 'in' in z:
                try:convert(z,n,l,e)
                except KeyError:continue
                if x:=nk.get(namekey(z)):
                    n[z['in']]=x
                    nn[x]=z['in']
            elif 'il' in z:
                try:convert(z,n,l,e)
                except KeyError:continue
                if x:=lk.get(levelkey(z)):
                    l[z['il']]=x
                    ll[x]=z['il']
            elif 'ie' in z:
                if 'const' in z and z['const']['name'] in proof['upstream_names'].values():
                    known[exprkey(z)]=j
                    upstream_exprs.add(j)
                assert z['ie']==j
                j+=1
                try:convert(z,n,l,e)
                except KeyError:continue
                if x:=ek.get(exprkey(z)):
                    e[z['ie']]=x
                    ee[x]=z['ie']
    assert j==E
    print('Shared',len(nn)-1,len(ll)-1,len(ee),flush=True)
    del n,l,e,nk,lk,ek
    # The final application terms also refer directly to the internal MIT declarations.
    for i in proof['upstream_names'].values():nn[i]=i
    nm,lv,expr=N,L,E-1
    with out.open('wb') as g, original.open('rb') as src,certificate.open('rb') as f:
        if not (campana_extra or counted):
            shutil.copyfileobj(src,g,4*1024*1024)
        f.seek(pos)
        for b in f:
            z=loads(b)
            if 'in' in z and z['in'] in nn:continue
            if 'il' in z and z['il'] in ll:continue
            if 'ie' in z and z['ie'] in ee:continue
            convert(z,nn,ll,ee)
            if 'in' in z:
                nm+=1
                nn[z['in']]=nm
                z['in']=nm
            elif 'il' in z:
                lv+=1
                ll[z['il']]=lv
                z['il']=lv
            elif 'ie' in z:
                key=exprkey(z)
                if key in known:
                    ee[z['ie']]=known[key]
                    continue
                expr+=1
                known[key]=expr
                ee[z['ie']]=expr
                z['ie']=expr
            emit(g,z)
    print('Interned',nm,lv,expr+1,hashfile(out))
if __name__=='__main__':intern()
