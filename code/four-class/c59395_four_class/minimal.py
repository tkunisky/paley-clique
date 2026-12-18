"""Direct c59395_four_class assembly with only the moderate kernel. Default: outer only."""
from fractions import Fraction as Q
from pathlib import Path
import sys,json,hashlib,types
assert __debug__
here=Path(__file__).resolve().parent
r=types.ModuleType('direct_four_class')
r.__file__=str(here/'replay.py')
raw=Path(sys.argv[1]).read_bytes()
print('input',sys.argv[1],hashlib.sha256(raw).hexdigest(),flush=True)
o=json.loads(raw,parse_float=Q)
c=o['c']
h=Q('.00161')
if o['lo']==0:
    assert c==Q('.59395')
    o['hi']=h
    target=Q('-9.683192899')
elif o['hi']:
    assert c==Q('.59395') and o['hi']==Q('.006')
    o['lo']=h
    target=Q('-2.791301295179')
else:
    assert c==Q('.59380') and o['lo']==Q('.006')
    target=Q('-1.278930583703')

def absorb(v):
    l,u=o['lo'],o['hi']
    assert v[55]>=0
    v[9]+=v[55]                          # H8 <= H6
    v[55]=0
    if not l:
        assert v[7]<=0 and v[8]>=0 and v[38]<=0 and v[48]>=0 and v[25]>=0
        v[1]+=v[8]/c**2+abs(v[11])/c+v[48]*h/c**2
        v[9]+=v[11]*c                    # T0 = c H6 + BC'
        v[22]+=v[25]                     # Y1_11 <= t3
        v[[7,8,11,25,38,48]]=0
        fee=h*max(0,v[1]-target)
        v[0]+=fee
        print('extra constant',fee,float(fee))
    else:
        assert v[8]<=0
        if u:
            v[7]+=2*v[8]                 # M2 >= 2 M1 - b
            v[1]-=v[8]*(l+u)/c**2
            v[0]+=v[8]*l*u/c**2
        else:
            v[7]+=v[8]                   # M2 >= M1
        v[8]=0
        change=target-v[1]
        assert o['lower']+change>=0
        v[0]-=change*l
        print('final lower multiplier',o['lower']+change)
    assert v[9]<=0
    v[9]=0
    v[1]=target
    print('constant and H coefficient',float(v[0]),v[1],flush=True)

r.absorb=absorb
source=(here/'replay.py').read_text()
assert source.count('exec(src)')==1
exec(source.replace('exec(src)',"""change('    delta_r = sum(', '    absorb(charges)\\n    delta_r = sum(')
exec(src)"""),r.__dict__)
assert r.EXTERIOR_KERNELS[1]==('moderate',Q('.0172'),Q('.3300'),Q('.0025'),Q('1.5777'))
n=len(o['q_07'])
assert n==len(o['p_07'])==len(o['w_507'])
r.EXTERIOR_KERNELS=[r.EXTERIOR_KERNELS[1]]*n
sys.path.append('../lib_interval_bounds')
import verify,fast
r.pd=verify.pd=fast.pd
class Done(Exception):pass
outer=r.check_outer
def partial(*args):
    outer(*args)
    raise Done

if sys.argv[2:]==['full']:
    # Same phase_inverse rule as in the original runs.
    import model
    v,A,b=Q('.2608'),Q('.2177'),Q('3.2')
    assert o['mix']==-Q(1,5)
    model.rule=lambda eta:[v,(v-A)*(b*b-v)/v,A*b*b/v]
    sys.argv.append('fast')
    r.check(o)
else:
    assert len(sys.argv)==2
    r.check_outer=partial
    try:r.check(o)
    except Done:print('DIRECT OUTER PASS, requires unchanged signed and tree checks')
    else:raise AssertionError
