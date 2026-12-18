"""Exact rational signed checker for order-7 linear-h Lobatto + companion two-skew-rule L_{+d}, L_{-d}."""
import numpy as np
import sympy as sp
from math import comb, lcm
from fractions import Fraction as Q
from lobatto import blocks
from skew_nodes import skew_params

def controls(sample, n):
    A = sp.Matrix([[comb(n, j) * i**j * (n - i)**(n - j) for j in range(n + 1)] for i in range(n + 1)])
    R = np.array([[Q(int(x.p), int(x.q)) for x in row] for row in (n**n * A.inv()).tolist()], object)
    vals = np.array([sample(Q(2 * i, n) - 1) for i in range(n + 1)], object)
    return (R @ vals.reshape(n + 1, -1)).reshape(vals.shape)

def positive(a):
    n = len(a)
    assert (a.T == a).all()
    a = a * 10**19 // max(1, max(abs(x) for x in a.flat)) - np.eye(n, dtype=object) * (n + 1)**2
    while len(a):
        p = a[0, 0]
        if p <= 0:
            return False
        v = a[1:, 0]
        a = a[1:, 1:] - (v[:, None] * v[None, :]) // p
    return True

def border(X, q):
    H = np.block([[X, q.T], [q, np.zeros((4, 4), object)]])
    r = 1
    for _ in range(len(X)):
        p = H[0, 0]
        if p <= 0:
            return None
        a = H[1:, 0]
        H, rem = div_exact(H[1:, 1:] * p - np.outer(a, a), r)
        assert not np.any(rem)
        r = p
    return -H, r

def div_exact(X, r):
    return X // r, X % r

def test_all(sample, n, M, lam, order, korder, mix_q):
    b, u = blocks(order)
    B = np.diag(np.array(b, object))
    V = np.diag(np.array(u[1:], object), 1)
    J = V + V.T
    J2 = J @ np.diag([1 / x for x in np.diag(B)]) @ J
    kvals, scale, mass_plus, mass_minus = skew_params(mix_q)
    assert korder == len(kvals)
    mass_list = [np.array(mass_plus, object), np.array(mass_minus, object)]
    def clear(X):
        d = lcm(*(int(z.denominator) for z in X.flat))
        return np.array([int(z * d) for z in X.flat], object).reshape(X.shape), d
    h_mats, den_h = clear(np.array([B, J, J2]))
    B_i, J_i, J2_i = h_mats
    nblock = order * 6
    sc2 = scale * scale
    memo = set()

    def test(row, d):
        key = (d, tuple(row.flat))
        if key in memo:
            return True
        q = row[:4, 0, 6:]
        assert not np.any(row[1:, 6:, 6:]) and not np.any(row[:, 1:6, 6:])
        pair = border(row[0, 6:, 6:], q)
        if pair is None:
            return False
        g, r = pair
        Y = row[:5, :6, :6] * r
        H_blocks = []
        for k in kvals:
            H_a = scale * (np.kron(B_i, scale * Y[0] + k * Y[2]) + np.kron(J_i, scale * Y[1] + k * Y[3]))
            c00 = sc2 * g[0, 0] + 2 * scale * k * g[0, 2] + k * k * g[2, 2]
            c01 = sc2 * g[0, 1] + scale * k * (g[1, 2] + g[0, 3]) + k * k * g[2, 3]
            c11 = sc2 * g[1, 1] + 2 * scale * k * g[1, 3] + k * k * g[3, 3]
            H_a[::6, ::6] -= c00 * B_i + 2 * c01 * J_i + c11 * J2_i
            H_blocks.append(H_a)
        for mass in mass_list:
            tot = sum(mass)
            full = np.zeros((nblock * korder, nblock * korder), object)
            for a in range(korder):
                part = slice(a * nblock, (a + 1) * nblock)
                full[part, part] = H_blocks[a] * mass[a] * tot
            for i in range(korder):
                for j in range(korder):
                    full[i * nblock:i * nblock + 6, j * nblock:j * nblock + 6] -= sc2 * den_h * mass[i] * mass[j] * Y[4]
            if not positive(full):
                return False
        memo.add(key)
        return True

    def visit(a, d, depth=0):
        if all(test(row, d) for row in a):
            return 1, depth
        assert depth < 17 and test(a[0], d) and test(a[-1], d), depth
        left = []; right = []
        while len(a):
            sc = 1 << (len(a) - 1)
            left.append(a[0] * sc); right.append(a[-1] * sc)
            a = a[1:] + a[:-1]
        i, u_d = visit(np.array(left), d << n, depth + 1)
        j, v_d = visit(np.array(right[::-1]), d << n, depth + 1)
        return i + j, max(u_d, v_d)

    print('signed_four_skew', n, order, korder, visit(*clear(controls(sample, n))), len(memo), flush=True)
