from pathlib import Path
import sys, json
from itertools import product
from collections import Counter
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'cone_checks_sl3'))
import runpy
ns=runpy.run_path(str(root/"cone_checks_sl3"/"u3cones.py"))
for name in "act_all rank E physical orient diff verify".split():globals()[name]=ns[name]
from exact import exact
def cone(task, cut):
    kind, *a = task
    def row(side, key):
        v = Counter({key: 1})
        z = Counter()
        z['!', side] = v[E]
        for j in (1, 2):
            z['=', side, j] = rank(v, j) - rank(v)
        constraints = list(physical(v))
        if kind == 'prior':
            which, w, name, i, c, b = a
            if side == which:
                v = orient(act_all(v, name), i, c, b)
                constraints.extend(physical(v))
                for step in w[::-1]:
                    v = detstep(v, step)
                    constraints.extend(physical(v))
            out = act_all(v, 'R3' if side == 'V' else 'L2')
        elif kind == 'move':
            x, y, i, j = a
            out = orient(act_all(v, x), 1, 0, i) if side == 'V' else orient(act_all(v, y), 1, 1, j)
        elif kind == 'mixed':
            x, y = a
            out = act_all(v, x if side == 'V' else y)
        elif kind == 'start':
            x, i = a
            out = act_all(v, x)
            constraints.extend(physical(out))
            constraints.append(t(out) - t(detstep(out, i)))
        else:
            raise ValueError(kind)
        for j, val in enumerate(constraints):
            z['+', side, j] = val
        if kind == 'start':
            return z
        for (m, b, k), val in out.items():
            if side == 'S':
                val = -val
            if k <= cut:
                z['=', 'out', m, b, k] += val
            else:
                z['=', 'count', m, b] += val
                z['=', 'mass', m, b] += k * val
        return z
    rows = []
    lim = cut + 28
    for side in ('V' if kind == 'start' else 'VS'):
        rows.append(row(side, E))
        for m, b in product(range(3), range(2)):
            for k in range(1, lim + 3):
                x = row(side, (m, b, k))
                if k <= lim:
                    rows.append(x)
                elif k == lim + 1:
                    rows.append(diff(x, last))
                else:
                    assert diff(x, last) == rows[-1]
                last = x
    keys = sorted(set().union(*rows))
    for key in keys:
        if key[0] in '+!':
            rows.append({key: -1})
    return rows, keys


def tasks():
    for y in ['L2','L3','Q2','s10','s11','s20','t10','U10','U11']:
        for x in ['U10','U11']:
            for i,j in product(range(2),repeat=2):
                yield ('move',x,y,i,j)
if __name__=='__main__':
    path=Path(__file__).with_name('opp.jsonl')
    if '--fit' in sys.argv:
        with path.open('w') as f:
            for task in tasks():
                cert=exact(*cone(task,3))
                assert cert
                f.write(json.dumps([task,3,cert],separators=(',',':'))+'\n')
    records={tuple(k):(cut,v) for k,cut,v in map(json.loads,path.read_text().splitlines())}
    for task in tasks():
        cut,cert=records[task]
        assert cut==3
        verify(*cone(task,cut),cert)
    print('passed',len(records))
