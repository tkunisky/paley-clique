"""Exact SL_3 representation data for the unitary Mellin axis N_2^- * K_s^{-1}."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

@lru_cache(None)
def sl3_data(a, b):
    """Return (w0, w1, jordan, d, mad) for SL_3 irrep V(a,b), (a,b) != (0,0).

    Cocharacters:
      c = 0: mu_0 = (-2, 1, 1)  (standard weights {-2, 1, 1})
      c = 1: mu_1 = (2, -1, -1) (standard weights {-1, -1, 2})
      mark 1 vanishing: principal SL_2 cocharacter (2, 0, -2) (standard J_3, trivial sign)
    """
    assert a >= 0 and b >= 0 and (a > 0 or b > 0)
    pts = Counter()
    for x1 in range(b, a + b + 1):
        for x2 in range(0, b + 1):
            for y in range(x2, x1 + 1):
                pts[(y, x1 + x2 - y, a + 2 * b - x1 - x2)] += 1
    d = sum(pts.values())
    assert d == (a + 1) * (b + 1) * (a + b + 2) // 2
    w0, w1, ch = Counter(), Counter(), Counter()
    for (u1, u2, u3), mult in pts.items():
        v0 = (a + 2 * b) - 3 * u1
        w0[v0] += mult
        w1[-v0] += mult
        ch[2 * (u1 - u3)] += mult
    # Verify exact zero first moment and exact Casimir variance
    assert sum(w * m for w, m in w0.items()) == 0
    assert 2 * sum(w * w * m for w, m in w0.items()) == d * (a * a + a * b + b * b + 3 * a + 3 * b)
    jordan = Counter({
        2 * k + 1: ch[2 * k] - ch[2 * k + 2]
        for k in range(a + b + 2)
        if ch[2 * k] > ch[2 * k + 2]
    })
    assert sum(sz * m for sz, m in jordan.items()) == d
    assert jordan[2 * (a + b) + 1] == 1
    assert jordan[1] == (1 if (a % 2 == 0 and b % 2 == 0) else 0)
    min0 = min(
        sum(abs(w + s) * m for w, m in w0.items())
        for s in range(-3 * (a + b) - 2, 3 * (a + b) + 3)
    )
    mad = Q(2 * min0, d)
    # Analytic Casimir lower bound: 2 * Var / (3 * (a+b)) >= (a+b)/4 + 1
    assert mad >= Q(a + b, 4) + 1
    return w0, w1, jordan, d, mad

def low_reps(limit=6):
    """All nontrivial SL_3 irreps with mad < limit (complete by Casimir bound for a+b >= 20)."""
    out = []
    for s in range(1, 20):
        for a in range(s + 1):
            b = s - a
            _, _, _, _, mad = sl3_data(a, b)
            if mad < limit:
                out.append((a, b))
    return out

if __name__ == '__main__':
    reps = low_reps(6)
    print(f'Total SL_3 irreps with mad < 6: {len(reps)}')
    for a, b in reps:
        w0, w1, j, d, mad = sl3_data(a, b)
        print(f'  U{a}{b}: d={d:2d}, mad={str(mad):5s} ({float(mad):.3f}), #J={sum(j.values())}, J={dict(sorted(j.items()))}, w0={dict(sorted(w0.items()))}')
