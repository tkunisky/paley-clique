"""Exact SL_3 representation data for the untwisted cubic Mellin axis N_3^+ = j_{!*} Sym^3(F_Leg)(2)[1]."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

@lru_cache(None)
def sl3_k3_data(a, b):
    """Return (w0, w1, jordan, d, mad, shift_k) for SL_3 irrep V(a,b) of N_3^+, (a,b) != (0,0).

    Raw standard weights of N_3^+:
      c = 0: {-4, 0, 0}  (from J_4 at x=0, character 1)
      c = 1: {0, 0, +4}  (from chi * J_4 at x=infty, character chi)
      mark 1 vanishing: J_3 with trivial sign (principal SL_2 cocharacter (2, 0, -2))

    For each V(a,b), twisting by K_s^{*k} shifts all c=0 weights by -k and all c=1 weights by +k,
    preserving w1 = -w0 and opposite first moments; twisting by an EVEN power K_s^{*(2j)} also
    preserves the trivial vanishing sign at mark 1 (since K_s has vanishing sign chi at mark 1).
    We pick the canonical EVEN integer shift k = 2 * round(-2*(a+2b)/3) closest to zero mean;
    every twist V(a,b) * K_s^{*m} (m in Z, even or odd) then equals
      (V(a,b) * K_s^{*k}) * (K_s^{*(m-k)} * v),
    where K_s^{*(m-k)} * v is a genuine physical perverse sheaf with the same defect E > 0
    (and trivial/chi sign already tracked by the companion sheaf), so excluding this single
    even-shift representative excludes every twist V(a,b) * K_s^{*m} (m in Z) simultaneously.
    """
    assert a >= 0 and b >= 0 and (a > 0 or b > 0)
    pts = Counter()
    for x1 in range(b, a + b + 1):
        for x2 in range(0, b + 1):
            for y in range(x2, x1 + 1):
                pts[(y, x1 + x2 - y, a + 2 * b - x1 - x2)] += 1
    d = sum(pts.values())
    assert d == (a + 1) * (b + 1) * (a + b + 2) // 2
    # On raw diag(z^{-4}, 1, 1), weight of (u1, u2, u3) at c=0 is -4*u1 (and +4*u1 at c=1).
    # Mean raw weight at c=0 is -4*(a+2b)/3. Nearest EVEN integer k satisfies -4*u1 - k centered near 0
    # and preserves trivial vanishing sign at mark 1.
    shift_k = 2 * round(-2 * (a + 2 * b) / 3)
    assert shift_k % 2 == 0
    w0, w1, ch = Counter(), Counter(), Counter()
    for (u1, u2, u3), mult in pts.items():
        v0 = -4 * u1 - shift_k
        w0[v0] += mult
        w1[-v0] += mult
        ch[2 * (u1 - u3)] += mult
    # Check exact Casimir variance (invariant under translation!)
    mean_raw = Q(-4 * (a + 2 * b), 3) - shift_k
    var_sum = sum((Q(w) - mean_raw)**2 * m for w, m in w0.items())
    # Since w_raw = (4/3)*((a+2b) - 3*u1) + const, variance is (16/9) times cone_checks_sl3's variance
    assert 9 * 2 * var_sum == 16 * d * (a * a + a * b + b * b + 3 * a + 3 * b)
    jordan = Counter({
        2 * k + 1: ch[2 * k] - ch[2 * k + 2]
        for k in range(a + b + 2)
        if ch[2 * k] > ch[2 * k + 2]
    })
    assert sum(sz * m for sz, m in jordan.items()) == d
    assert jordan[2 * (a + b) + 1] == 1
    assert jordan[1] == (1 if (a % 2 == 0 and b % 2 == 0) else 0)
    # Exact continuous minimum mean absolute weight over ALL real/rational shifts (translation-invariant!):
    # Since c=0 weights are spaced by 4, minimum over real t is attained at a median weight (integer).
    min0 = min(
        sum(abs(w + s) * m for w, m in w0.items())
        for s in range(-4 * (a + b) - 4, 4 * (a + b) + 5)
    )
    mad = Q(2 * min0, d)
    # Analytic Casimir lower bound: (4/3)*((a+b)/4 + 1) = (a+b)/3 + 4/3
    assert mad >= Q(a + b, 3) + Q(4, 3)
    return w0, w1, jordan, d, mad, shift_k

def low_reps(limit=6):
    """All nontrivial SL_3(N_3^+) irreps with mad < limit (complete by Casimir bound for a+b >= 14)."""
    out = []
    for s in range(1, 16):
        for a in range(s + 1):
            b = s - a
            _, _, _, _, mad, _ = sl3_k3_data(a, b)
            if mad < limit:
                out.append((a, b))
    return out

if __name__ == '__main__':
    reps = low_reps(6)
    print(f'Total SL_3(N_3^+) irreps with mad < 6: {len(reps)}')
    for a, b in reps:
        w0, w1, j, d, mad, sk = sl3_k3_data(a, b)
        print(f'  V{a}{b}: d={d:2d}, mad={str(mad):6s} ({float(mad):.3f}), shift_k={sk:+d}, #J={sum(j.values())}, J={dict(sorted(j.items()))}, w0={dict(sorted(w0.items()))}')
