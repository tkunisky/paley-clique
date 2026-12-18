"""All-length exact integer cone certificates for the SL_3 axis (k_2^-) alongside L, Q, and Sp_4.

Run with --fit to generate proof-u3-full.jsonl (uses cone_checks_sp4/exact.py).
Run without arguments to verify every certificate in exact integer arithmetic (no SciPy).
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json, sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base))
sys.path.insert(1, str(base.parent / 'cone_checks_sp4'))
from cones import info as sp4_info, act as sp4_act, verify, heads, t, rank, orient, detstep, physical, diff, E, cases
from sl3 import sl3_data, low_reps

def mad_of(name):
    if name[0] == 'U':
        return sl3_data(int(name[1]), int(name[2]))[4]
    return sp4_info(name)[3]

def act_all(v, name):
    if name[0] != 'U':
        return sp4_act(v, name)
    a, b = int(name[1]), int(name[2])
    w0, w1, jordan, d, _ = sl3_data(a, b)
    out = Counter()
    def shift(c, w, x):
        ws = w0 if c == 0 else w1
        for i, z in ws.items():
            u = w + i
            if u:
                out[0 if u < 0 else 2, c, abs(u)] += z * x
    h = heads(v)
    D0 = t(v) - h[1, 0]
    shift(0, 0, D0 - h[0, 0] - h[2, 0])
    shift(1, 0, D0 - h[0, 1] - h[2, 1])
    for (m, c, k), x in v.items():
        if m in (0, 2):
            shift(c, (m - 1) * k, x)
        elif m == 1:
            l = k - int(c == 0)
            for sz, z in jordan.items():
                for j in range(abs(l - sz) + 1, l + sz, 2):
                    out[1, c, j + int(c == 0)] += z * x
        elif m == 3:
            out[E] += d * x
    out[1, 0, 1] += rank(out, 0) - rank(out, 1)
    return out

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
            out = orient(act_all(v, x), 1, 0, i) if side == 'V' else orient(act_all(v, y), 0, 0, j)
        elif kind == 'd1':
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

def is_root_case(x, y, i, j):
    """The equal-orientation U10/U01 mark moves handled by the real-root test W(-2^{-1/3})."""
    if x not in ('U10', 'U01') or y not in ('U10', 'U01'):
        return False
    return (x == y and i == j) or (x != y and i != j)

def tasks(include_sp4=True):
    u_reps = [f'U{a}{b}' for a, b in low_reps(6)]
    others = ['L2', 'L3', 'L4', 'L5', 'Q2', 'Q3']
    if include_sp4:
        others += [
            s + str(a) + str(b)
            for s in 'st'
            for a in range(1, 10)
            for b in range(a + 1)
            if sp4_info(s + str(a) + str(b))[3] < 6
        ]
    # 1. First gains (conference steps i=1, 3 select sign 1 at center)
    for x in u_reps:
        _, _, j, d, mad = sl3_data(int(x[1]), int(x[2]))
        if 1 - Q(4, mad + 1) - Q(2 * sum(j.values()), mad * d) <= 0:
            for i in (1, 3):
                yield ('start', x, i)
    # 2. Ordinary switches R_n vs U(a,b)
    for x in u_reps:
        mad = mad_of(x)
        for n in range(2, 6):
            if mad * (n - 1) < 2 * n:
                yield ('mixed', f'R{n}', x)
    # 3. Same-center opposite distinguished signs (d_1): needed whenever 1/m1 + 1/m2 > 3/4
    for idx, x in enumerate(u_reps):
        mx = mad_of(x)
        if mx >= 4:
            continue
        for y in u_reps[:idx + 1] + others:
            my = mad_of(y)
            if Q(1, mx) + Q(1, my) <= Q(3, 4):
                continue
            for i, j in product(range(2), repeat=2):
                yield ('d1', x, y, i, j)
    # 4. Different centers (mark move): U vs U (up to symmetry) and U vs others
    for idx, x in enumerate(u_reps):
        mx = mad_of(x)
        for y in u_reps[:idx + 1] + others:
            my = mad_of(y)
            if my * (mx - 1) >= 2 * (mx + 1) or mx * (my - 1) >= 2 * (my + 1) or Q(2, my) + Q(2, mx) <= 1:
                continue
            for i, j in product(range(2), repeat=2):
                if is_root_case(x, y, i, j):
                    continue
                yield ('move', x, y, i, j)
    # 5. Predecessor checks for R_3 = L_2 (when preceded by U(a,b) with mad < 24/5)
    for q in cases():
        if q[0] == 'match' and q[3] == 'M' and q[4] == 2:
            for x in u_reps:
                if mad_of(x) < Q(24, 5):
                    yield ('prior', *q[1:3], x, *q[5:])

if __name__ == '__main__':
    include_sp4 = '--no-sp4' not in sys.argv
    search = '--fit' in sys.argv
    path = base / ('proof-u3-full.jsonl' if include_sp4 else 'proof-u3.jsonl')
    all_tasks = list(tasks(include_sp4=include_sp4))
    if '--count' in sys.argv:
        counts = Counter(t0[0] for t0 in all_tasks)
        print('Total tasks:', len(all_tasks), dict(counts))
        sys.exit(0)
    if search:
        from exact import exact
        f_out = path.open('w')
    else:
        records = {tuple(k): (cut, v) for k, cut, v in map(json.loads, path.read_text().splitlines())}
    done = Counter()
    failed = []
    for task in all_tasks:
        if search:
            for cut in (3, 7, 14, 24):
                rows, keys = cone(task, cut)
                cert = exact(rows, keys)
                if cert:
                    break
            else:
                print('FAILED', task, flush=True)
                failed.append(task)
                continue
            f_out.write(json.dumps([task, cut, cert], separators=(',', ':')) + '\n')
            f_out.flush()
        else:
            cut, cert = records[task]
            verify(*cone(task, cut), cert)
        done[task[0], cut] += 1
        if sum(done.values()) % 50 == 0:
            print('verified', sum(done.values()), done, flush=True)
    if search:
        f_out.close()
    print('totals', done, 'expected', len(all_tasks), 'failed', len(failed))
    assert not failed and sum(done.values()) == len(all_tasks)
