"""Replay lib_mega9_replay with the extra terms of c59395_four_class. Restrict by the printed interval."""
from pathlib import Path
import sys
from forms import terms,increment
assert __debug__
src=(Path(__file__).resolve().parents[1]/'lib_mega9_replay'/'replay_mega9.py').read_text()
def change(s,t):
    global src
    assert src.count(s)==1
    src=src.replace(s,t)
change('charges += plus(c, ids, Lext)','''charges += plus(c, ids, Lext)
    lo,hi,lower,upper=[obj[key] for key in ('lo','hi','lower','upper')]
    assert lo>=0 and (hi==0 or hi>lo)
    print('Interval',lo,hi if hi else 'unbounded',flush=True)
    bound,addons=terms(c,ids,lo,hi)
    charges += increment(c,ids,bound,Lext)
    assert lower>=0 and upper>=0
    if lo:charges += lower*(ids[1]-lo*ids[0])
    if hi:charges += upper*(hi*ids[0]-ids[1])
    for w,V in zip(addons,obj['addons'],strict=True):
        v=np.array(V,object)
        assert w.shape[:2]==v.shape and np.array_equal(v,v.T) and pd(integers(v))
        charges += w.reshape(-1,len(ids)).T @ v.ravel()''')
change('(200 * D07) * ids[9]', '(200 * D07) * (ids[9]-ids[55])')
change('F07 * c * c * (ids[8] - ids[7])','F07 * c * c * (ids[8] - 2*ids[7] + bound)')
exec(src)
