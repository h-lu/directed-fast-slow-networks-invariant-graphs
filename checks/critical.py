"""An independent finite check of the rational matrix in Theorem 6.6.

In the square tests the inverse of the loss has a linear evolution.
Extract its full nondecaying part by spectral projectors. Use fractions
only. This does not assume that the loss is invertible in the theorem.
"""
from fractions import Fraction as Q
from itertools import product, combinations

I = range(4)


def matrix(entry):
    return [[Q(entry(i, j)) for j in I] for i in I]


def diagonal(v):
    return matrix(lambda i, j: v[i] if i == j else 0)


def add(a, b, factor=1):
    return matrix(lambda i, j: a[i][j] + factor*b[i][j])


def mul(a, b, *rest):
    p = matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in I))
    return mul(p, *rest) if rest else p


eye = diagonal([1]*4)
zero = diagonal([0]*4)


def projectors(a, rates):
    answer = {}
    for r in sorted(set(rates)):
        p = eye
        for s in sorted(set(rates) - {r}):
            factor = add(a, eye, -s)
            p = mul(p, matrix(lambda i, j: factor[i][j]/(r-s)))
        assert mul(p, p) == p and mul(a, p) == add(zero, p, r)
        answer[r] = p
    assert matrix(lambda i, j: sum(v[i][j] for v in answer.values())) == eye
    return answer


def test(rates, edges):
    # One slow and one fast coordinate in each of four critical components.
    slopes = [Q(2), Q(1, 3), Q(3, 2), Q(4, 3)]
    s = diagonal(slopes)
    a = diagonal([Q(r, 2) for r in rates])
    d = diagonal([Q(3*r, 2) for r in rates])
    u = diagonal([a[i][i]/slopes[i] for i in I])
    v = diagonal([a[i][i]*slopes[i] for i in I])
    for j, i in edges:
        a[j][i], d[j][i] = Q(i+1, 12), -Q(j+1, 16)
        u[j][i], v[j][i] = Q(i+j+1, 24), Q(i*j+1, 18)
    # Compute S by solving the lower triangular equations.
    def residual():
        return add(add(v, mul(s, add(a, mul(u, s)))), mul(d, s), -1)
    for gap in range(1, 4):
        for j in range(gap, 4):
            i = j-gap
            if rates[j] > rates[i]:
                s[j][i] = residual()[j][i]/(rates[j]-rates[i])
    assert residual() == zero and min(map(min, s)) >= 0
    h, t = add(d, mul(s, u), -1), add(a, mul(u, s))
    sinv = diagonal([1/r for r in slopes])
    for i, j in combinations(I, 2):
        sinv[j][i] = -sum(s[j][k]*sinv[k][i] for k in range(i, j))/s[j][j]
    assert mul(s, sinv) == eye

    # G = (S-S_L)^(-1) has G' = GH - TG + U and G(0) = S^(-1).
    # Compute the constant and linear coefficients directly in the original
    # basis by integrating exp(-T t) U exp(H t).
    pt, ph = projectors(t, rates), projectors(h, rates)
    constant, linear = zero, zero
    for r, q in product(pt, ph):
        initial = mul(pt[r], sinv, ph[q])
        source = mul(pt[r], u, ph[q])
        if r < q:
            assert initial == source == zero
        elif r == q:
            constant = add(constant, initial)
            linear = add(linear, source)
        else:
            constant = add(constant, source, Q(1, r-q))
    # Compare with the formula in the lifted basis (X = V_*, Y = W_*^t).
    x, y = diagonal([1]*4), diagonal([1]*4)
    for gap in range(1, 4):
        for j in range(gap, 4):
            i = j-gap
            if rates[j] > rates[i]:
                x[j][i] = -sum(h[j][k]*x[k][i] for k in range(i, j))/(rates[j]-rates[i])
                y[j][i] = sum(y[j][k]*t[k][i] for k in range(i+1, j+1))/(rates[j]-rates[i])
    assert mul(h, x) == mul(x, diagonal(rates))
    assert mul(y, t) == mul(diagonal(rates), y)
    kstar = mul(y, u, x)
    c0 = diagonal([1/r for r in slopes])
    for i, j in combinations(I, 2):
        if rates[j] != rates[i]:
            c0[j][i] = kstar[j][i]/(rates[j]-rates[i])
        else:
            assert kstar[j][i] == 0
    assert mul(y, constant, x) == c0
    assert mul(y, linear, x) == diagonal([kstar[i][i] for i in I])


if __name__ == "__main__":
    for rates in [(1, 2, 3, 4), (1, 1, 2, 2)]:
        possible = [(j, i) for i, j in combinations(I, 2) if rates[i] < rates[j]]
        for bits in product((0, 1), repeat=len(possible)):
            test(rates, [edge for edge, bit in zip(possible, bits) if bit])
        print("Rates", rates, "exact inverse-loss comparisons", 2**len(possible))
