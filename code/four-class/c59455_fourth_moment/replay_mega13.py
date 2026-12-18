"""Exact rational replay for mega13.py (lib_mega9_replay + c59395_four_class + companion + c59395_low_interval + companion + companion skew in order-7 Lobatto)."""
from pathlib import Path
import sys, json, time
base = Path(__file__).resolve().parent
for path in ('lib_signed_axis', 'lib_outer_blocks', 'lib_exchange_replay', 'lib_vertex_cross', 'lib_four_class_fit', 'lib_four_class_replay', 'lib_projection_slots', 'lib_square_columns', 'lib_root_dilation', 'lib_extended_paths', 'lib_mega10_replay', 'c59395_four_class'):
    sys.path.append(str(base.parent / path))
from words import Small, source as contrast_source, adjust
from forms import terms as form_terms, increment as form_inc
sys.path.insert(0, str(base.parent / 'lib_tree_axes'))
from verify import Q, np, blocks, evaluate, bernstein, pd, integers
from replay_mega10 import pole_denominator, pole_weights, to_Q, check_tree, check_outer

FOURTH_MOMENT_KERNELS = [
    ('new',      Q(170, 10000), Q(2738, 10000), Q(242, 10000), Q(14785, 10000)),
    ('small',    Q(284, 10000), Q(2623, 10000), Q(168, 10000), Q(17126, 10000)),
    ('moderate', Q(172, 10000), Q(3300, 10000), Q(25, 10000),  Q(15777, 10000)),
]

def signed_skew_lin(c, d, T, U, M, F, order, gamma, sigma, lam, korder, delta, eta, slopeM, high, ext, P, exchange, second, extraZ, mix_q):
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
    import four_skew as joint
    if 'fast' in sys.argv[2:]:
        sys.path.append(str(base.parent / 'lib_interval_bounds'))
        import fast
        joint.positive = fast.pd
    joint.test_all(chain, max(len(F) // 4 + 1, len(high) + 3, len(d) - 1), M, lam, order, korder, mix_q)

def check(obj):
    t0 = time.time()
    c = to_Q(obj['c'])
    m = obj['m']
    mix_q = to_Q(obj['mix'])
    pole_r = to_Q(obj['pole_r'])
    lo = to_Q(obj['lo'])
    hi = to_Q(obj['hi'])
    d_0590 = to_Q(obj['d_0590'])
    assert lo >= 0 and (hi == 0 or (hi > lo and d_0590 > 0 and d_0590 * d_0590 >= hi))
    gamma = obj.get('gamma', Q(0))
    print(f'MEGA13 replay c={c} ({float(c):.6f}) H=[{lo}, {hi if hi else "inf"}] d90={d_0590} mix={mix_q} pole_r={pole_r}', flush=True)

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

    # c59395_four_class H-interval + D, C-D, K
    bound_vec, form_addons = form_terms(c, ids, lo, hi)
    lower_H, upper_H = obj['lower'], obj['upper']
    assert lower_H >= 0 and upper_H >= 0
    if lo > 0:
        charges += lower_H * (ids[1] - lo * ids[0])
    if hi > 0:
        charges += upper_H * (hi * ids[0] - ids[1])
    for w_mat, V_raw in zip(form_addons, obj['addons'], strict=True):
        v_mat = np.array(V_raw, object)
        assert w_mat.shape[:2] == v_mat.shape and np.array_equal(v_mat, v_mat.T) and pd(integers(v_mat)), 'exterior form addon PD failed'
        charges += w_mat.reshape(-1, len(ids)).T @ v_mat.ravel()

    # companion + c59395_four_class + companion
    alpha = obj['pars'][0]
    total = obj['pars'][3] + 4 * gamma + 3 * obj['zeta']
    w_507 = [obj['w_507'][i] for i in range(len(FOURTH_MOMENT_KERNELS))]
    p_07 = [obj['p_07'][i] for i in range(len(FOURTH_MOMENT_KERNELS))]
    q_07 = [obj['q_07'][i] for i in range(len(FOURTH_MOMENT_KERNELS))]
    added_gram = obj['added_gram']
    assert len(added_gram) == len(FOURTH_MOMENT_KERNELS)
    for wk, pk, qk, xyz in zip(w_507, p_07, q_07, added_gram):
        xk, yk, zk = xyz
        assert wk >= 0 and pk >= 0 and qk >= 0
        assert pd(integers(np.array([[pk, wk / 8, xk], [wk / 8, qk, yk], [xk, yk, zk]], object))), 'fourth-moment 3x3 dual PD failed'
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
    comm_mode = obj.get('comm_mode', '0590')
    assert comm_mode in ('0590', '0592')
    charges += plus(c, ids, Lext) + form_inc(c, ids, bound_vec, Lext)
    if hi > 0:
        if comm_mode == '0592':
            charges -= Lext[6, 6] * (c * c) * (ids[48] - ids[38] - c * hi * (ids[8] - ids[7] + bound_vec / 2))
        else:
            charges -= Lext[6, 6] * (c * c) * (ids[48] - ids[38] - d_0590 * (ids[22] - ids[25]))
    charges[8] += c * (alpha + obj['slopeM'])
    charges[9] -= c * (alpha + w_492 / 4)

    for (_, A07, B07, D07, F07), wk, qk, xyz in zip(FOURTH_MOMENT_KERNELS, w_507, q_07, added_gram):
        xk, yk, zk = xyz
        N_vec = ((A07 / 200) * ((1 - c * c) * ids[0] - ids[1])
                 + B07 * (ids[1] - ids[9])
                 + (200 * D07) * (ids[9] - ids[55])
                 + F07 * c * c * (ids[8] - 2 * ids[7] + bound_vec))
        mixN = F07 * c * c * (ids[7] - bound_vec)
        normN = (1 - c * c) * ((A07 / 200) * ids[1] + B07 * ids[9] + (200 * D07) * ids[55]) + F07 * c * c * bound_vec
        charges += qk * N_vec - (wk / 4) * ids[11] + 2 * xk * (ids[11] - c * ids[9]) + 2 * yk * mixN + zk * normN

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
    signed_skew_lin(c, d, T, pad(U), M, F, obj['order'], gamma, sigma, obj['lam'], obj['korder'], obj['delta'], eta, obj['slopeM'],
                    charges[off:off + na], ext, np.array(obj['P'], object), np.array(obj['exchange'], object), obj['second'], np.array(obj['extraZ'], object), mix_q)
    check_tree(Small(m, 6, extent), powers, W @ R @ W.T, T, K, Z, np.array(obj['rho'], object))
    print(f'PASS MEGA13 c={c} ({float(c):.6f}) H=[{lo},{hi if hi else "inf"}] mix={mix_q} in {time.time() - t0:.1f}s', flush=True)

if __name__ == '__main__':
    assert __debug__
    if 'fast' in sys.argv[2:]:
        sys.path.append(str(base.parent / 'lib_interval_bounds'))
        import verify, fast
        import replay_mega10
        pd = verify.pd = replay_mega10.pd = fast.pd
    p = Path(sys.argv[1])
    if not p.is_absolute():
        p = base / p
    check(json.loads(p.read_text(), parse_float=Q))
