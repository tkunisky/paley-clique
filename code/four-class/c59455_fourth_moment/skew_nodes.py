"""Exact rational nodes and weights for the two mirror-image skew rules L_{+d}, L_{-d} of companion."""
from fractions import Fraction as Q
from math import lcm

def skew_params(mix_q):
    y = abs(mix_q)
    if y == 0:
        a = Q(37, 80)
        b = Q(5, 2)
        scale = 80
    elif y == Q(1, 5):
        a = Q(29, 60)
        b = Q(16, 5)
        scale = 60
    else:
        raise ValueError(f'Unsupported mix {mix_q}')
    m = (1 + y * y) / 4
    t = Q(23, 128) + 3 * y * y / 8 + 3 * y**4 / 16
    d = (1 + y**3) / 32
    w = Q(35, 512) * (1 + y**5) + Q(10, 128) * (y * y + y**3)
    A = a * a
    # Self-verify all exact companion dominance and positivity inequalities
    assert b * b > m > A > 0 and b * (m - A) > d and A * (b * b - m)**2 > d * d
    assert b * b >= Q(35, 16) + Q(5, 2) * max(Q(1), y * y)
    assert b * b * d > w and 2 * b * (b * b * m - t) > 3 * (b * b * d - w)
    g_end = (b * b * m - b * d - t + w / b) - A * (b * b - t / (b * b) + w / (b**3))
    assert g_end > 0, f'Endpoint check failed: {g_end}'
    pb = (m - A) / (b * b - A)
    pa = (b * b - m) / (b * b - A)
    db = d / (b * (b * b - A))
    da = -d / (a * (b * b - A))
    w_plus = [(pb - db) / 2, (pa - da) / 2, (pa + da) / 2, (pb + db) / 2]
    assert all(x > 0 for x in w_plus)
    nodes_q = [-b, -a, a, b]
    assert sum(w_plus) == 1
    assert sum(wi * xi for wi, xi in zip(w_plus, nodes_q)) == 0
    assert sum(wi * xi**2 for wi, xi in zip(w_plus, nodes_q)) == m
    assert sum(wi * xi**3 for wi, xi in zip(w_plus, nodes_q)) == d
    L = lcm(*(x.denominator for x in w_plus))
    mass_plus = tuple(int(x * L) for x in w_plus)
    mass_minus = mass_plus[::-1]
    kvals = tuple(int(xi * scale) for xi in nodes_q)
    assert all(Q(kv, scale) == xi for kv, xi in zip(kvals, nodes_q))
    return kvals, scale, mass_plus, mass_minus
