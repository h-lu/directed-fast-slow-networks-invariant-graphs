"""Finite acyclic networks with the same weak limit, Section 9.

The graph threshold calculation is interval arithmetic. The survival curves
are floating samples from finite Poisson sums. All variables are as in
VERIFY.md. This script needs no files from the parent project.
"""
from fractions import Fraction
import math

from flint import arb, ctx
import numpy as np
from scipy.special import pdtr

from common import save


BITS = 320
DEN = 10**24
SIZES = [2**j for j in range(5, 21)]
ctx.prec = BITS


def network(n, rare):
    """N=n exactly for both weights, as is checked by a second calculation."""
    stages = n*n
    r = 1 + (n+stages-1).bit_length()
    exponent = (n+7)//8 if rare else 4*n
    delta = arb(2)**(-exponent)
    a = 1 - arb(1)/n
    c = (n-1)/(n*(1-a**stages))
    assert 0 < c < 1
    return r, delta, a, arb(n), c, exponent


def geometric(t, terms):
    """Return the geometric sum and its derivative using repeated doubling."""
    assert terms > 0 and terms & (terms-1) == 0
    v, dv, s, ds = t, 1, 1, 0
    for _ in range(terms.bit_length()-1):
        s, ds = (1+v)*s, (1+v)*ds+dv*s
        v, dv = v*v, 2*v*dv
    return s, ds


def transform(n, rare, y):
    r, delta, a, N, c, _ = network(n, rare)
    assert y > 0 and N > y
    q = 1/(1-y/N)
    dq = q*q/N
    main = q**n
    F, dF = main, n*main*q/N
    s, ds = geometric(a*q, n*n)
    # In the second outcome the observer absorbs with probability 1-c
    # and otherwise transmits into the geometrically killed path.
    G = q*(1+c*(q-1)*s)
    dG = dq*(1+c*((2*q-1)*s+q*(q-1)*ds*a))
    F, dF = (1-delta)*F+delta*G, (1-delta)*dF+delta*dG
    # E(T_N)=1 exactly. The tree contributes the factor q^r.
    phase = q**r
    M = phase*(F-1-y)/y**2
    dM = phase*(dF-1)/y**2 + (r*q/N-2/y)*M
    assert M > 0 and dM > 0
    return M, dM


def bracket(n, rare):
    """b=l=1. Isolate the maximizing rate and N^3 epsilon_c^2."""
    r, _, _, N, _, exponent = network(n, rare)
    def test(grid):
        y = arb(grid)/DEN
        M, dM = transform(n, rare, y)
        j = N**3*dM
        assert j > 1
        return N/(j-1).sqrt() + M/dM-y

    lo, hi = DEN//100, 3*DEN
    assert test(lo) > 0 and test(hi) < 0
    while hi-lo > 1:
        mid = (lo+hi)//2
        value = test(mid)
        if value > 0:
            lo = mid
        else:
            assert value < 0, (n, rare, mid, value)
            hi = mid

    def scaled(grid):
        return N**3/(N**3*transform(n, rare, arb(grid)/DEN)[1]-1)

    left, right = scaled(hi), scaled(lo)
    assert test(lo) > 0 and test(hi) < 0 and left < right
    lower = int((left.lower()*DEN).floor().unique_fmpz())
    upper = int((right.upper()*DEN).ceil().unique_fmpz())
    assert arb(lower)/DEN < left and arb(upper)/DEN > right
    if n == 1024:
        assert (5*upper < 8*DEN if rare else 5*lower > 8*DEN)
    return dict(n=n, rare=int(rare), r=r, neg_log2_delta=exponent, N=n,
                y_lo_1e24=lo, y_hi_1e24=hi,
                scaled_sq_lo_1e24=lower, scaled_sq_hi_1e24=upper,
                y=float(arb(lo)/DEN), scaled_sq=float(left))


def rational_check():
    """Direct solution of (D-y/N) v=h at rational shifts in small systems.

    In the order running from the ends to the observer the system is
    triangular. This calculation has no probability transforms or geometric
    series. The derivative uses a second solve with the same matrix.
    """
    Q = Fraction
    rows = []
    for n in [4, 8, 16]:
        for rare in [False, True]:
            edges = [[]] + [[(i-1, Q(1))] for i in range(1, n-1)]
            parent = n-2
            delta = Q(1, 2**((n+7)//8 if rare else 4*n))
            a = 1-Q(1, n)
            c = Q(n-1, n)/(1-a**(n*n))
            start = len(edges)
            edges.append([])
            for i in range(start+1, start+n*n):
                edges.append([(i-1, a)])
            edges.append([(parent, 1-delta), (len(edges)-1, delta*c)])
            depth = (len(edges)-1).bit_length()+1

            def solve(eta, rhs):
                out = []
                for i, sources in enumerate(edges):
                    temp = rhs[i] + sum(x*out[k] for k, x in sources)
                    out.append(temp/(1-eta))
                return out

            h = solve(Q(0), [Q(1)]*len(edges))
            N = max(h)
            assert N == h[-1]
            def includes(ball, exact):
                # Exact rational comparisons with the two outward endpoints.
                a, b = ball.lower().man_exp()
                c, d = ball.upper().man_exp()
                return int(a)*Q(2)**int(b) <= exact <= int(c)*Q(2)**int(d)
            assert N == n and includes(network(n, rare)[3], N)
            for y in [Q(1, 8), Q(1), Q(3, 2), Q(5, 2)]:
                v = solve(y/N, h)
                dv = solve(y/N, v)
                M = v[-1]/(N*N*(1-y/N)**depth)
                dM = (dv[-1]/N + v[-1]*depth/(N-y))/(N*N*(1-y/N)**depth)
                f, df = transform(n, rare, arb(y.numerator)/y.denominator)
                assert includes(f, M) and includes(df, dM)
                rows.append(dict(n=n, rare=int(rare), sites=len(edges),
                                 shift=str(y), M=float(M), dM=float(dM)))
    save("branch_rational", rows)
    return len(rows)


def survival(n=1024):
    """Log survival from finite Poisson sums, keeping tiny weights in logs."""
    _, _, a, N, c, _ = (float(x) for x in network(n, True))
    t = np.linspace(.7, 2.2, 1501)
    rest = pdtr(n-1, N*t)
    no_jump = np.exp(-N*t)
    conditional = no_jump+c*(np.exp(-t)*pdtr(n*n, a*N*t)-no_jump)/a
    assert min(rest) > 0 and min(conditional) > 0
    curves = []
    for rare in [False, True]:
        log_delta = -network(n, rare)[-1]*math.log(2)
        p = np.log1p(-math.exp(log_delta)) + np.log(rest)
        # exp(log_delta) may round to 0 in 1-delta. Keep log_delta itself.
        curves.append(np.logaddexp(p, log_delta + np.log(conditional))/math.log(10))
    for curve in curves:
        assert max(curve) <= 1.e-14 and max(np.diff(curve)) < 1.e-14
    for j in [0, 100, 500, 800, 1200, 1500]:
        # Sum directly by probabilities indexed by jump count at selected times.
        v = N*t[j]
        z = math.fsum(math.exp(-v + k*math.log(v) - math.lgamma(k+1)
                               + (k-1)*math.log(a))
                      for k in range(1, min(int(2*v+160), n*n)+1))
        assert abs((no_jump[j]+c*z)/conditional[j]-1) < 3.e-11
    print(n, "upper bound on absolute survival difference", 2**(-n//8))
    save("branch_survival", [dict(n=n, t=ti, log10_light=p, log10_heavier=m)
                            for ti, p, m in zip(t, *curves)])


if __name__ == "__main__":
    print("Direct rational resolvent and derivative comparisons", rational_check())
    rows = [bracket(n, rare) for n in SIZES for rare in [False, True]]
    save("branch_threshold", rows)
    print("Pairs of tangency brackets", len(rows), "precision", BITS)
    for d in rows:
        if d["n"] in [32, 128, 1024, 2**20]:
            print(d["n"], d["rare"], d["y"], d["scaled_sq"])
    survival()
