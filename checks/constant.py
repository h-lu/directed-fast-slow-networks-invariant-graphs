"""Check the constant in (6.22) against the original boundary problem.

Each example is one mixed component with a double rate 3. Work over the
rationals. Extract the leading exponential coefficient of the untransformed
boundary determinants, allowing different numbers of fast and slow rows.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


def matrix(n, m, f):
    return [[Q(f(i, j)) for j in range(m)] for i in range(n)]


def eye(n):
    return matrix(n, n, lambda i, j: int(i == j))


def ones(n, m):
    return matrix(n, m, lambda i, j: 1)


def add(a, b, c=1):
    return [[x+c*y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def scale(c, a):
    return [[c*x for x in r] for r in a]


def mul(a, b, *rest):
    result = [[sum(x*y for x, y in zip(r, s, strict=True))
               for s in zip(*b, strict=True)] for r in a]
    return mul(result, *rest) if rest else result


def det(a):
    n = len(a)
    assert all(len(r) == n for r in a)
    def term(p):
        count = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        return (-1)**count * prod(a[i][p[i]] for i in range(n))
    return sum(term(p) for p in permutations(range(n)))


def example(s, f, seed):
    # Slow and fast spectral projections at 3 are constant row averaging.
    p, v = ones(s, 1), ones(f, 1)
    wt, qt = scale(Q(1, s), ones(1, s)), scale(Q(1, f), ones(1, f))
    ps, pf = mul(p, wt), mul(v, qt)
    rs, rf = add(eye(s), ps, -1), add(eye(f), pf, -1)
    t, h = add(scale(2, eye(s)), ps), add(scale(4, eye(f)), pf, -1)
    slope = matrix(f, s, lambda i, j: Q(1, s) + Q((2*i+j*j+seed) % 7-3, 500))
    u = matrix(s, f, lambda i, j: (Q(1, 6)+Q((i*i+3*j+seed) % 7, 70))/f)
    a = add(t, mul(u, slope), -1)
    d = add(h, mul(slope, u))
    gain = add(mul(d, slope), mul(slope, t), -1)
    assert min(min(map(min, x)) for x in (slope, u, a, gain)) > 0
    assert all(sum(r) > 0 for r in d)
    assert all(d[i][j] < 0 for i in range(f) for j in range(f) if i != j)
    # Null vectors on the right and left of W(3), with zero first derivative.
    block = [r+y for r, y in zip(a, u, strict=True)] + [
        r+y for r, y in zip(scale(-1, gain), d, strict=True)]
    b = add(block, eye(f+s), -3)
    right = p + mul(slope, p)
    left = [mul(qt, slope)[0] + scale(-1, qt)[0]]
    assert mul(b, right) == scale(0, right)
    assert mul(left, b) == scale(0, left)
    assert mul(left, right) == [[0]]

    # Coefficient obtained from the normalized Sylvester equation.
    kappa = mul(wt, u, v)[0][0]
    z = add(add(mul(ps, u, rf), mul(rs, u, pf)), mul(rs, u, rf), Q(1, 2))
    assert add(mul(t, z), mul(z, h), -1) == add(scale(kappa, mul(p, qt)), u, -1)
    assert mul(wt, z, v) == [[0]]
    base, inc = add(eye(f), mul(slope, z)), mul(slope, p, qt)
    d0 = det(base)
    d1 = det(add(base, inc)) - d0
    assert d1 > 0 and det(add(base, inc, -2)) == d0-2*d1
    constant = d0/d1

    # Independently use exp(b L), without the change of variable by S.
    # b^4=b^2, so exp(b L)=exp(L) P+ + I-b^2 + L(b-b^3) + exp(-L) P-.
    b2, b3 = mul(b, b), mul(b, b, b)
    assert mul(b3, b) == b2
    plus = scale(Q(1, 2), add(b2, b3))
    assert mul(plus, plus) == plus
    assert sum(r[i] for i, r in enumerate(plus)) == f-1
    constant_part, nil = add(eye(f+s), b2, -1), add(b, b3, -1)
    assert mul(nil, nil) == scale(0, nil) and nil != scale(0, nil)

    # The coefficient of exp((f-1)L) in each fast boundary minor uses
    # f-1 columns from P+ and one from the affine part. All faster terms
    # vanish by rank. Cross multiplication has degree at most two in L.
    for length in (0, 1, 2):
        affine = add(constant_part, nil, length)
        def leading(cols):
            return sum(det(matrix(f, f, lambda i, j: (affine if j == col else plus)
                                  [s+i][cols[j]])) for col in range(f))
        cols = list(range(s, s+f))
        denom = leading(cols)
        assert denom != 0
        for i, j in product(range(f), range(s)):
            substituted = cols.copy()
            substituted[i] = j
            # S_L = - (fast-to-fast block)^(-1) (slow-to-fast block).
            loss = slope[i][j] + leading(substituted)/denom
            assert loss*(constant+kappa*length) == Q(1, s)
    return constant, Q(1)/mul(qt, slope, p)[0][0]


if __name__ == "__main__":
    for s, f in ((1, 2), (2, 1), (2, 3), (3, 2), (3, 3)):
        pairs = [example(s, f, k) for k in range(7)]
        print("Slow", s, "fast", f, "exact boundary checks", len(pairs),
              "shifts from reciprocal initial projection", sum(x != y for x, y in pairs),
              "first d", pairs[0][0])
