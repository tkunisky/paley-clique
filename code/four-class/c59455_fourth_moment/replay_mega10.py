"""Exact rational replay for mega10.py:
lib_mega9_replay mega9 exterior stack + companion two-pole rational vertex budget + phase_inverse sharp four-node inverse rule.
Self-verifies the phase_inverse four-node Bernstein inequality directly inside check().
"""
from pathlib import Path
import sys, json, time
base = Path(__file__).resolve().parent
for path in ('lib_signed_axis', 'lib_outer_blocks', 'lib_exchange_replay', 'lib_vertex_cross', 'lib_four_class_fit', 'lib_four_class_replay', 'lib_projection_slots', 'lib_square_columns', 'lib_root_dilation', 'lib_extended_paths', 'lib_mega10_replay', 'phase_inverse'):
    sys.path.append(str(base.parent / path))
from words import Small, source as contrast_source, adjust
import phase as phase_mod
sys.path.insert(0, str(base.parent / 'lib_tree_axes'))
from verify import Q, np, blocks, evaluate, bernstein, pd, integers

EXTERIOR_KERNELS = [
    ('small',    Q(284, 10000), Q(2623, 10000), Q(168, 10000), Q(17126, 10000)),
    ('moderate', Q(172, 10000), Q(3300, 10000), Q(25, 10000),  Q(15777, 10000)),
]

def pole_denominator(t, r):
    return (1 + r * r) ** 2 - r * r * t * t

def pole_weights(d, r):
    return [(Q(1) if j == 0 else Q(0) if j % 2 else (r ** j - r ** (j - 2)) / 2) / (1 + r * r)
            for j in range(d + 1)]

def to_Q(x):
    return x if isinstance(x, Q) else Q(x)

def check_tree(g, powers, R, T, K, Z, rho):
    assert K.shape == Z.shape == (g.p, g.p)
    for V, G in zip((K, Z), g.groups):
        assert np.all(V == V.T)
        for p in G:
            assert np.array_equal(V[np.ix_(p, p)], V)
    sys.path.append(str(base.parent / 'lib_fourth_moment_compare'))
    import direct
    D = direct.build(g, powers, R, T, K, Z)
    u = contrast_source(g, True)
    for name, H in zip(('axis', 'branch', 'root', 'second root'), [*D, D[2] + direct.source(g.W, R) - u @ rho @ u.T]):
        print('tree', name, H.shape, flush=True)
        assert pd(integers(H)), f'Tree {name} failed'

def check_outer(c, theta, R, H, obj, p_07_sum, W_h, w_492, pole_r):
    alpha, pen, a, beta = obj['pars']
    gamma = obj['gamma']
    zeta, delta, xi, rho = [obj[k] for k in ('zeta', 'delta', 'xi', 'rho')]
    xi, rho = map(lambda arr: np.array(arr, object), (xi, rho))
    assert xi.shape == rho.shape == (5, 5) and np.array_equal(xi, xi.T) and np.array_equal(rho, rho.T)
    ZV = np.zeros((5, 5), object)
    ZV[0, :] = ZV[:, 0] = [zeta, *obj['extraZ'], obj['second']]
    assert pd(integers(np.block([[xi, -ZV], [-ZV, 3 * rho]]))), '5-col dissenting block failed'
    eff = beta + 4 * gamma + 3 * zeta
    assert eff >= 0 and w_492 >= 0 and pen > 0 and alpha * pen > w_492**2 / 128
    a0, b1, cap = obj['bounds']
    a0 -= 6 * theta * c**3
    b1 -= 12 * theta * c
    M = obj['matrix']
    x = np.array(obj['x'], object)
    L = np.array(obj['L'], object)
    coeff = np.array(obj['coeff'], object)
    degree = len(coeff) - 1
    assert degree >= 6 and coeff.shape == (degree + 1, 9, 9)
    assert Q(0) <= pole_r < Q(1)
    pw = pole_weights(degree, pole_r)
    assert pd(integers(R)) and pd(integers(R - sum(wt * P_j for wt, P_j in zip(pw, coeff))))
    PP = np.array(obj['P'], object)
    assert PP.shape == (2, 3, 3) and np.array_equal(PP, PP.transpose(0, 2, 1))
    mix_q = to_Q(obj['mix'])

    def sample(s, interior):
        t = 2 * s
        V = evaluate(s, coeff) / pole_denominator(t, pole_r)
        P = PP[0] + t * PP[1]
        D = t - c
        f = np.array([1, D, t * t - 1, t**3 - 2 * t], object)
        e = np.eye(4, dtype=object)
        J = np.outer(e[0], e[0])
        W = np.vstack([np.outer(f, e[0]), c * e, [(1 + 3 * c * c) / 4, 3 * c / 4, 0, 0]])
        Wd = W[:, 1:].copy()
        Wd[-1, 0] = -c / 4
        k = a * (1 - c * c + 3 * c * D) / 4 + (1 - c * c) * (f[1:] @ x) / 2 - alpha * D
        k -= (c * pen + p_07_sum + W_h / 3) * D * D
        k += -3 * zeta * c * c * D - a0 - b1 * c * D - (2 * gamma - Q(3, 4) * eff) * c * c * D
        Z = np.zeros((4, 4), object)
        Z[0, 1:] = Z[1:, 0] = x
        G = (np.outer(f[1:], e[0]) - e[1:]).T @ L
        A = np.zeros((4, 4), object)
        A[0, :] = A[:, 0] = obj['lam'][:4]
        fee = np.zeros((4, 4), object)
        fee[0, 0] = 2 * sum(f[i - 6] * (M[2, i] + c * M[3, i] + c * c * M[6, i]) for i in (8, 9))
        fee[1:, 1:] = M[np.ix_([0, 8, 9], [0, 8, 9])]
        fee[1, 1] = cap
        pk = f[2] + mix_q * f[3]
        I = W.T @ (R - H) @ W + k * J + G + G.T + Q(3, 4) * c * D * Z - fee + c * pk * A
        E = R[4:, 4:] - H[4:, 4:]
        E[:4, :4] -= Z + (a + beta * t - 2 * delta * pk) * J
        added = np.array([t, pk], object) @ np.array(obj['exchange'], object)
        E[0, 1:] += added
        E[1:, 0] += added
        if interior == 2:
            Y = R @ Wd
            return np.block([[V, Y], [Y.T, I[1:, 1:] - P - W[:, 1:].T @ (R - H) @ W[:, 1:] + Wd.T @ (R - H) @ Wd]])
        I[1:, 1:] += 3 * P
        if interior:
            return np.block([[V, R @ W], [W.T @ R, I]])
        return np.block([[V, R[:, 4:]], [R[4:, :], E]])

    outer_deg = max(degree, 8) if pole_r > 0 else degree
    for flag in (True, False, 2):
        bernstein(lambda s: sample(s, flag) * pole_denominator(2 * s, pole_r), outer_deg)
    print('outer PASS', flush=True)

def signed(c, d, T, U, M, F, order, gamma, sigma, lam, korder, delta, eta, slopeM, high, ext, P, exchange, second, extraZ, mix_q, k_jac):
    b, u = blocks(order)
    def chain(s):
        a, t = evaluate(s, d), evaluate(s, T)
        from model import links_matrix, lift
        pol = [Q(1), s]
        while len(pol) < len(high) + 4:
            pol.append(2 * s * pol[-1] - pol[-2])
        a[0, 0] -= np.array(pol[4:], object) @ high
        more = np.array(pol[2:-1], object) @ ext @ links_matrix(c, None, np.eye(19, dtype=object))
        fd = len(F) // 4
        left = evaluate(s, F[:fd])
        right = evaluate(s, F[fd:2 * fd])
        last = evaluate(s, F[2 * fd:3 * fd])
        mixed = evaluate(s, F[3 * fd:])
        def mat(z, k):
            f, g, w, z2, z3 = left + z * right + k * last + z * k * mixed
            p = s * s + c * s + (1 + c * c) / 2
            r = f - c * w / 2
            y = g + z * gamma + k * delta - (s + c / 2) * w
            B = np.zeros((19, 19), object)
            B[:6, :6] = a + t - z * U
            B[6:, 6:] = M
            for i in (1, 2, 3):
                for j, coef in ((1, -k), (2, z - c * s), (3, mix_q * (z - c * s))):
                    B[i, j] += coef * lam[3 + i] / 2
                    B[j, i] += coef * lam[3 + i] / 2
                B[0, i] -= k * lam[i] + s * z * sigma[i]
                B[i, 0] = B[0, i]
            B[0, 0] -= k * lam[0] + s * z * sigma[0]
            B[0, 0] += 2 * ((s + c) * y + p * w)
            row = [-r, -z2, -z3, -2 * y, -4 * w, f, g, 0, 0, 0, 0, w, w, z2, z3, *(np.array([1, s, 2 * s * s - 1, z], object) @ eta)]
            B[0, 1:] += more[1:]
            B[1:, 0] += more[1:]
            B[0, 1:] += row
            B[1:, 0] += row
            L = lift(s)
            B[6, 6] += s * slopeM
            for i in (8, 9):
                B[6, i + 6] -= s * (M[5, i] + M[6, i])
                B[i + 6, 6] = B[6, i + 6]
            B[np.ix_([6, 14, 15], [6, 14, 15])] -= 3 * (s * P[0] + (2 * s * s - 1) * P[1]) / c
            add = np.array([(2 * s * s - 1 + z) * Q(1, 2), k], object) @ exchange
            add[3] -= 2 * second * (z - 2 * s * s + 1)
            B[0, 7] -= Q(3, 4) * c * add[3]
            B[7, 0] = B[0, 7]
            B[0, 13] -= Q(3, 2) * add[3]
            B[13, 0] = B[0, 13]
            add = add[:3] - Q(3, 2) * (z - 2 * s * s + 1) * extraZ
            B[0, 1:4] += (s + c) * add
            B[1:4, 0] += (s + c) * add
            B[4, 1:4] -= 2 * add
            B[1:4, 4] -= 2 * add
            return L.T @ B @ L
        D = mat(0, 0)
        return np.array([D, mat(1, 0) - D, mat(0, 1) - D, mat(1, 1) - mat(1, 0) - mat(0, 1) + D, np.pad(t, ((0, 9), (0, 9)))])
    bernstein(lambda s: evaluate(s, T), len(d) - 1)
    sys.path.insert(0, str(base.parent / 'lib_mega10_replay'))
    import model as model_mod
    import four as joint
    model_mod.rule = lambda _eta: k_jac
    if 'fast' in sys.argv[2:]:
        import fast
        joint.positive = fast.pd
    joint.test_all(chain, max(len(F) // 4 + 1, len(high) + 3, len(d) - 1), M, lam, order, korder, mix_q)

def check(obj):
    t0 = time.time()
    c = to_Q(obj['c'])
    m = obj['m']
    mix_q = to_Q(obj['mix'])
    excess_q = to_Q(obj['excess'])
    A_q = to_Q(obj['krule_A'])
    pole_r = to_Q(obj['pole_r'])
    gamma = obj.get('gamma', Q(0))

    # Self-verify phase_inverse sharp four-node inverse rule
    y_q = abs(mix_q)
    b_q = (5 + 7 * y_q) / 2
    v_q = (1 + y_q * y_q) / 4 + excess_q
    k_pieces = phase_mod.verify(y_q, excess_q, A_q)
    assert k_pieces > 0, f'phase-inverse rule verification failed for y={y_q}, e={excess_q}, A={A_q}'
    k_jac = [v_q, (v_q - A_q) * (b_q * b_q - v_q) / v_q, A_q * b_q * b_q / v_q]
    print(f'MEGA10 replay target c={c} ({float(c):.6f}), m={m}, mix={mix_q}, e={excess_q}, A={A_q} (phase pieces={k_pieces}), pole_r={pole_r}', flush=True)

    assert Q(1, 2) < c < 1 and obj['n'] == 6 and m >= 4
    A, B, C, U, d, T, R, K, Z, M, F = [np.array(obj[k], object) for k in ('A', 'B', 'C', 'U', 'd', 'T', 'R', 'K', 'Z', 'M', 'F')]
    assert d.shape == T.shape == (m + 1, 6, 6) and F.shape == (4 * (obj['fd'] + 1), 5)
    for q in [A, B, C, U, R, K, Z, M, *d, *T]:
        assert np.all(q.T == q)
    assert M.shape == (13, 13)
    obj['matrix'] = M
    from path import coefs, dimensions
    sigma = obj['sigma']
    extent = obj['extent']
    off, na, nh = dimensions(extent)
    links, exterior_blocks, cross = coefs(c, extent)
    ext = np.array(obj['ext'], object)
    assert ext.shape == (extent - 1, 5)
    old = [*range(8), 10, 11, 12]
    eta = np.array(obj['eta'], object)
    assert eta.shape == (4, 3)
    dual = [M[np.ix_(old, old)]] + [np.array(x, object) for x in obj['dual']]
    assert len(dual) == len(exterior_blocks)
    charges = np.array([Q(0)] * len(exterior_blocks[0]))
    for idx_b, (w, v) in enumerate(zip(exterior_blocks, dual)):
        assert w.shape[1:] == v.shape and all(isinstance(x, (int, Q)) for x in w.flat)
        if idx_b > 0:
            if w.ndim == 3:
                assert pd(integers(v)), f'dual block {idx_b} failed'
            else:
                assert np.all(v >= 0), 'mu >= 0 failed'
        charges += w.reshape(len(w), -1) @ v.ravel()
    charges += cross.reshape(len(cross), -1) @ ext.ravel()
    charges += 2 * links.reshape(len(links), -1) @ eta.ravel()
    ids = np.eye(len(charges), dtype=object) * Q(1)

    # companion M3
    W_m3 = np.array(obj['W_m3'], object)
    assert W_m3.shape == (2, 2) and np.all(W_m3 == W_m3.T) and pd(integers(W_m3)), 'W_m3 PD failed'
    charges += W_m3[0, 0] * ids[0] + 2 * W_m3[0, 1] * (ids[1] / c) + W_m3[1, 1] * (ids[2] - 3 * ids[8] + 3 * ids[7])

    # companion + lib_exterior_kernels split
    alpha = obj['pars'][0]
    total = obj['pars'][3] + 4 * gamma + 3 * obj['zeta']
    w_507 = [obj['w_507'][i] for i in range(len(EXTERIOR_KERNELS))]
    p_07 = [obj['p_07'][i] for i in range(len(EXTERIOR_KERNELS))]
    q_07 = [obj['q_07'][i] for i in range(len(EXTERIOR_KERNELS))]
    for wk, pk, qk in zip(w_507, p_07, q_07):
        assert wk >= 0 and pk >= 0 and qk >= 0 and 64 * pk * qk >= wk * wk, 'exterior kernel Cauchy-Schwarz failed'
    p_07_sum = sum(p_07)
    w_492 = total - sum(w_507)
    assert w_492 >= 0

    sys.path.insert(0, str(base.parent / 'lib_alternating_gram'))
    from sharp import plus as oldplus
    def plus(c, ids, L):
        return oldplus(c, ids, L) + 2 * L[0, 6] * ids[21] + 2 * L[1, 6] * ids[22] + 2 * L[3, 6] * ids[25] + L[6, 6] * c * c * (ids[7] - ids[48])
    Lext = np.array(obj['Lext'], object)
    assert Lext.shape == (7, 7) and np.all(Lext == Lext.T)
    Lext[0, 0] = c * obj['pars'][1]
    Lext[2, 2] = 2 * alpha / c
    Lext[0, 2] = Lext[2, 0] = w_492 / 8
    Lext[0, 5] = Lext[5, 0] = Lext[3, 4] = Lext[4, 3] = 0
    Lext[1, 4] = Lext[4, 1] = -Lext[2, 3]
    Lext[[2, 4, 5], 6] = Lext[6, [2, 4, 5]] = 0
    assert pd(integers(Lext)), 'Lext PD failed'
    charges += plus(c, ids, Lext)
    charges[8] += c * (alpha + obj['slopeM'])
    charges[9] -= c * (alpha + w_492 / 4)

    for (_, A07, B07, D07, F07), wk, qk in zip(EXTERIOR_KERNELS, w_507, q_07):
        N_vec = ((A07 / 200) * ((1 - c * c) * ids[0] - ids[1])
                 + B07 * (ids[1] - ids[9]) + (200 * D07) * ids[9] + F07 * c * c * (ids[8] - ids[7]))
        charges += qk * N_vec - (wk / 4) * ids[11]

    # lib_mega9_replay 3-term Holder
    U_h, V_h, W_h, mu_h = obj['U_h'], obj['V_h'], obj['W_h'], obj['mu_h']
    assert U_h >= 0 and V_h >= 0 and W_h >= 0 and mu_h >= 0
    assert U_h * V_h * W_h >= (1 - c * c) * mu_h**3, '3-term Holder AM-GM failed'
    charges += (U_h / 3) * ids[9] + (V_h / 3) * ids[1] - mu_h * ids[21]

    delta_r = sum(4 * abs(t) for t in charges[7:off])
    print('rounding charge', float(delta_r), flush=True)
    charges[0] += delta_r
    obj['bounds'] = charges[:3]
    z, rr, j, l = charges[3:7]
    theta = (z + 2 * gamma) / 6 + obj['zeta'] / 2 - total / 8
    qr = -rr

    H = np.block([[A + U / 3, B / 2], [B / 2, C - 4 * U / 3]])
    e = np.eye(6, dtype=object) * Q(1)
    L = e[:, :4]
    pad = lambda z: L @ z @ L.T
    a, b, cc = map(pad, (A, B, C))
    L0, L1 = -e[[4, 5]], e[[0, 4]]
    D0, D1 = np.array(obj['D0'], object), np.array(obj['D1'], object)
    shift = obj['shift']
    both = lambda Y: Y + Y.T
    src = np.array(obj['source'], object)
    assert src.shape == (9, 1)
    H = np.pad(H, ((0, 1), (0, 1))) + both(src @ np.eye(9, dtype=object)[8:])
    a += both(e[:, [0, 1, 2, 3, 5]] @ src[[0, 1, 2, 3, 8]] @ e[5:])
    b += both(e[:, :4] @ src[4:8] @ e[5:])
    a += both(L0.T @ D0)
    b += both(L0.T @ D1 + L1.T @ D0) + shift * (7 * np.outer(e[0], e[0]) - 16 * np.outer(e[4], e[4]))
    cc += both(L1.T @ D1)
    powers = [a + cc / 4 - d[0], (b - d[1]) / 4, cc / 16 - d[2] / 12] + [-x / 12 for x in d[3:]]
    E = np.outer(e[0], e[0])
    powers[3] += ((c * j + qr + sigma[0]) * E + sum(sigma[i] * (np.outer(e[0], e[i]) + np.outer(e[i], e[0])) for i in [1, 2, 3])) / 12
    g = Small(m, 6, extent)
    powers[3] += shift * E / 4
    powers.extend([(shift - theta) * E / 4, -j * E / 48, -l * E / 24] + [-charges[-nh + i] * E / g.sizes[m + 4 + i] for i in range(nh)])
    powers.extend([-ext[i, 2] * E / g.sizes[m + 4 + nh + i] for i in range(extent - 1)])
    W = np.eye(12, dtype=object)[:, [0, 1, 2, 3, 6, 7, 8, 9, 5]]
    adjust(powers, g, np.array(obj['xi'], object), True)
    check_outer(c, theta, R, H, obj, p_07_sum, W_h, w_492, pole_r)
    signed(c, d, T, pad(U), M, F, obj['order'], gamma, sigma, obj['lam'], obj['korder'], obj['delta'], eta, obj['slopeM'],
           charges[off:off + na], ext, np.array(obj['P'], object), np.array(obj['exchange'], object), obj['second'], np.array(obj['extraZ'], object), mix_q, k_jac)
    check_tree(Small(m, 6, extent), powers, W @ R @ W.T, T, K, Z, np.array(obj['rho'], object))
    print(f'PASS MEGA10 c={c} ({float(c):.6f}) mix={mix_q} e={excess_q} pole_r={pole_r} in {time.time() - t0:.1f}s', flush=True)

if __name__ == '__main__':
    assert __debug__
    if 'fast' in sys.argv[2:]:
        sys.path.append(str(base.parent / 'lib_interval_bounds'))
        import verify, fast
        pd = verify.pd = fast.pd
    p = Path(sys.argv[1])
    if not p.is_absolute():
        p = base / p
    check(json.loads(p.read_text(), parse_float=Q))
