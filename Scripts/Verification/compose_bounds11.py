"""Compose two Lean 4.34.1 proof exports, with no new axioms.

Every emitted declaration, including the final applications, must be
checked by a kernel from an empty environment. This is a proof producer,
not a verifier. No trusted .olean files are created.
"""
from pathlib import Path
import json, hashlib, os
try:
    from ujson import loads
except ImportError:
    from json import loads
from array import array
from functools import lru_cache
root=Path(__file__).resolve().parents[2]
os.chdir(root)
closure = os.getenv('WITT_CLOSURE') == '1'
height = os.getenv('WITT_HEIGHT') == '1'
campana_extra = os.getenv('WITT_CAMPANA_EXTRA') == '1'
counted = os.getenv('WITT_COUNTED') == '1'
if sum((closure, height, campana_extra, counted)) > 1:
    raise ValueError("Select one proof export.")
work=Path('tmp/Height' if height else 'tmp/Closure' if closure else 'tmp/Bounds11')
if campana_extra:
    work = Path('tmp/CampanaExtra')
if counted:
    work = Path('tmp/Counted')
extension_only = height or campana_extra or counted
work.mkdir(exist_ok=True,parents=True)
MIT='ec9382a9cadcf0f44730a43495d9750c1b82c78ff462b8922d9fec7925a14b36'
URL='https://math.mit.edu/~drew/alpoge-anon-claude/exports/11-abc-roth-subspace-class-groups/AbcInequalityRationalsProved.solution.ndjson.zst'
proof='Arithmetic.AbcPolynomialMethod.uniformPrimeVanishing_of_lifting_inputs'
targets={'campana53449':'WittABC.Campana.OneRow.campana53449',
         'height525495':'WittABC.Excess.H16Bound.height525495'}
if closure:
    targets={'campanaClosed':'WittABC.Campana.OneRow.campanaClosed'}
if height:
    targets={'heightClosed':'WittABC.Excess.H16Bound.heightClosed'}
if campana_extra:
    targets = {goal: 'WittABC.Campana.Extra.' + goal
               for goal in ('campana245', 'campana237', 'hyperbolic')}
if counted:
    proof = 'ExplicitBounds.IntegerPointReduction.maxInProof_61'
    targets = {'assembleCounted': 'WittABC.Project11.assembleCounted',
               'heightCounted': 'WittABC.Excess.H16Bound.heightCounted'}
    targets.update({goal: 'WittABC.Campana.Refined.' + goal for goal in
                    ('campana334Refined','campana245Refined','campana237Refined','hyperbolicRefined')})
    targets.update({goal: 'WittABC.Campana.Merged.' + goal for goal in
                    ('campana334Merged','campana245Merged','campana237Merged','hyperbolicMerged')})
def hashfile(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def export(src):
    import zstandard
    dst=work/'solution.ndjson'
    if not dst.exists():
        with src.open('rb') as f,dst.open('wb') as out:
            zstandard.ZstdDecompressor().copy_stream(f,out)
    if hashfile(dst)!=MIT:
        raise ValueError('MIT proof export hash mismatch')
    return dst
def fullnames(z):
    if 'inductive' in z:
        return [v for k in ['types','ctors','recs'] for v in z['inductive'][k]]
    return [next(iter(z.values()))]
def newname(a):
    if 'num' in a:
        return a['num']['pre'],a['num']['i']
    return a['str']['pre'],a['str']['str']
def list_name(idx, ns):
    r=[]
    while idx:
        idx,s=ns[idx]
        r.append(s)
    return tuple(reversed(r))
def describe(a):
    return '.'.join(map(str,a))
def index(path):
    ns=[None]
    decl={}
    axioms=set()
    exprs=0
    lv=0
    with path.open('rb') as f:
        meta=loads(next(f))
        for b in f:
            if b.startswith((b'{"app"',b'{"ie"',b'{"const"',b'{"forallE"',b'{"bvar"')):
                exprs+=1
                continue
            z=loads(b)
            if 'in' in z:
                assert z['in']==len(ns)
                ns.append(newname(z))
            elif 'il' in z:
                lv+=1
                assert z['il']==lv
            else:
                assert 'ie' not in z
                for item in fullnames(z):
                    n=list_name(item["name"],ns)
                    assert n not in decl
                    decl[n]=item["name"]
                    if 'axiom' in z:axioms.add(describe(n))
    assert axioms=={'Classical.choice','propext','Quot.sound'}
    assert not any(n[0]=='WittABC' for n in decl)
    assert (len(ns),lv,exprs)==(988054,4847,35730395)
    print('External declarations',len(decl),sorted(axioms),flush=True)
    return meta,decl,len(ns)-1,lv,exprs
def emit(out,z):
    out.write(json.dumps(z,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode('utf8')+b'\n')
def compose(a,b):
    meta,decl,N,L,E=index(a)
    # Disjoint number ranges. Both Lean environments use a common Mathlib.
    # Retain only new declarations. Common constants resolve to the MIT copy.
    local=[None]
    refnames=set()
    newly={}
    goals={}
    etypes={}
    k=0
    def name(i):return i+N if i else i
    def lev(i):return i+L if i else i
    def ex(i):return i+E
    def rec(d):
        for key in ['name','induct','ctor']:
            if key in d:d[key]=name(d[key])
        for key in ['all','ctors','levelParams']:
            if key in d:d[key]=list(map(name,d[key]))
        for key in ['rhs','type','value']:
            if key in d:d[key]=ex(d[key])
        for rule in d.get('rules',[]):rec(rule)
    dst=work/('unshared-extension.ndjson' if extension_only else 'composed.ndjson')
    import shutil
    with a.open('rb') as incoming, dst.open('wb') as out,b.open('rb') as f:
        if not extension_only:
            shutil.copyfileobj(incoming,out,4*1024*1024)
        assert loads(next(f))==meta
        for line in f:
            z=loads(line)
            if 'in' in z:
                assert z['in']==len(local)
                local.append(newname(z))
                z['in']=name(z['in'])
                v=z.get('str') or z['num']
                v['pre']=name(v['pre'])
            elif 'il' in z:
                z['il']=lev(z['il'])
                if 'param' in z:z['param']=name(z['param'])
                elif 'succ' in z:z['succ']=lev(z['succ'])
                elif 'max' in z:z['max']=list(map(lev,z['max']))
                else:z['imax']=list(map(lev,z['imax']))
            elif 'ie' in z:
                assert z['ie']==k
                k+=1
                z['ie']=ex(z['ie'])
                if 'app' in z:
                    t=z['app']
                    t['arg']=ex(t['arg'])
                    t['fn']=ex(t['fn'])
                elif 'const' in z:
                    t=z['const']
                    t['name']=name(t['name'])
                    t['us']=list(map(lev,t['us']))
                elif 'proj' in z:
                    t=z['proj']
                    t['typeName']=name(t['typeName'])
                    t['struct']=ex(t['struct'])
                elif 'sort' in z:z['sort']=lev(z['sort'])
                elif not {'natVal','strVal','bvar'}.intersection(z):
                    t=z.get('forallE') or z.get('lam') or z['letE']
                    t['name']=name(t['name'])
                    for key in ['body','type','value']:
                        if key in t:t[key]=ex(t[key])
                    if 'forallE' in z:etypes[z['ie']]=(t['type'],t['body'])
            else:
                batch=fullnames(z)
                names=[list_name(x['name'],local) for x in batch]
                if all(n in decl for n in names):
                    continue
                assert not any(n in decl or n in newly for n in names)
                assert 'axiom' not in z and 'quot' not in z
                for n,x in zip(names,batch):
                    rec(x)
                    newly[n]=x['name']
                    if describe(n) in targets.values():
                        assert not x['levelParams'] and 'thm' in z
                        goals[describe(n).split('.')[-1]]=(x['name'],x['type'])
                assert 'inductive' in z or next(iter(z)) in ['opaque','def','thm']
            emit(out,z)
        print('Local contribution',len(newly),'declarations',goals,flush=True)
        assert set(goals)==set(targets)
        names=N+len(local)-1
        top=E+k
        def term(t):
            nonlocal top
            emit(out,dict(ie=top,**t))
            top+=1
            return top-1
        def const(n):
            return term({'const':dict(name=n,us=[])})
        def app(f,x):
            return term({'app':dict(arg=x,fn=f)})
        used={}
        def orig(n):
            used[n]=decl[tuple(n.split('.'))]
            return const(used[n])
        def ap(n,*args):
            u=orig(n)
            for x in args:u=app(u,x)
            return u
        ns = 'Arithmetic.AbcPolynomialMethod.'
        if counted:
            dep = orig(ns+'primeConditionDepCoeff')
            width = orig('Arithmetic.E.WidthExponentTheory.arithmeticInProof_60')
            # Follow the original tower construction to the pair criterion.
            # Keep the reduction to integer points separate so its carriers
            # are counted before any enlargement by a common upper bound.
            lifting = orig(ns+'arithmeticInProof_7')
            rule = ap(ns+'arithmeticCondition_19',orig(ns+'maxUnfold'),
                      ap(ns+'arithmeticCondition_10',width))
            card = ap(ns+'cardLeSelfPow',dep,lifting,rule)
            family = ap(ns+'constantFamilyComparisonConstant_2',lifting)
            pairs = ap('ExplicitBounds.AtomDepTheory_2.letILarge',
                       orig('Arithmetic.WittCoordinateVanishing.arithmeticInProof_46'),family,card)
            counted_args = [orig('Arithmetic.E.PairwiseIsCoprimeCondition'),pairs,orig(proof)]
            uniform = const(goals['assembleCounted'][0])
            for x in counted_args:
                uniform = app(uniform,x)
        else:
            uniform=ap(proof,orig('Arithmetic.AbcPolynomialMethod.primeConditionDepCoeff'),
                       orig('Arithmetic.E.WidthExponentTheory.arithmeticInProof_60'))
        if campana_extra:
            args = {goal: [uniform] for goal in targets}
        else:
            ns='ExplicitBounds.EffectiveInequalities.RationalAbc.'
            poly='ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.'
            ident=orig(ns+'arithmeticInProof_103')
            mem=ap(ns+'hkLeSelfPow',ident,ap(ns+'finrankBoundLeMulOfPosLeft',ident,
                 ap(ns+'outPrime_10',orig(ns+'aevalIdentityAeval_2'),orig(ns+'leRflUnivSig'))))
            args={'campana53449':[uniform],
                  'height525495':[uniform,mem,orig('Arithmetic.WittCoordinateVanishing.elim'),
                                  orig(poly+'grpOverMemSubmoduleDep'),orig(poly+'rMemSubmodule'),
                                  orig(poly+'depMembership'),orig(poly+'degreeNonneg'),
                                  orig(poly+'submoduleMembership_31'),
                                  orig('Arithmetic.ChartVanishingPolynomial.mapDvdMapPow')]}
            if closure:
                args={'campanaClosed':[uniform]}
            if height:
                args={'heightClosed':args['height525495']}
            if counted:
                hargs = args['height525495']
                args = {goal: [uniform] for goal in targets}
                args.update(assembleCounted=counted_args, heightCounted=hargs)
        names+=1
        emit(out,{'in':names,'str':dict(pre=0,str='WittABCIndependent')})
        parent=names
        for th in targets:
            f,ty=goals[th]
            body=const(f)
            for arg in args[th]:
                _,ty=etypes[ty]
                body=app(body,arg)
            names+=1
            emit(out,{'in':names,'str':dict(pre=parent,str=th)})
            emit(out,{'thm':{'name':names,'type':ty,'levelParams':[],'all':[names],'value':body}})
    audit=dict(verified_by_this_script=False,source=URL,solution_sha256=MIT,
               local_sha256=hashfile(b),combined_sha256=hashfile(dst),
               source_proof=proof,standard_axioms=['Classical.choice','propext','Quot.sound'],
               external_declarations=len(decl),additional_declarations=len(newly),
               upstream_names=used,
               bridge='Apply the exported internal lemmas. Keep all remaining local hypotheses.',
               applications={'WittABCIndependent.'+s:targets[s] for s in targets})
    if extension_only:
        audit['unshared_extension_sha256']=audit.pop('combined_sha256')
    (work/'composition.json').write_text(json.dumps(audit,indent=2)+'\n',encoding='utf8')
    print('Kernel replay required',audit.get('combined_sha256',audit.get('unshared_extension_sha256')))
if __name__=='__main__':
    if closure or extension_only:
        base=Path('tmp/Bounds11/solution.ndjson')
        if hashfile(base)!=MIT:
            raise ValueError('MIT proof export hash mismatch')
        compose(base,work/'local.ndjson')
    else:
        compose(export(work/'solution.ndjson.zst'),work/'local.ndjson')
