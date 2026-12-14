"""Exact finite checks for the monomial Stirling inequality. Python 3.8+, stdlib only."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb as C, factorial as fac, prod


def eulerian(n):
    # The successive fractional parts of T, T+u1, ..., T+sum(u)
    # are i.i.d. uniform. A carry occurs precisely at a descent.
    counts = [0] * n
    for perm in permutations(range(n)):
        counts[sum(a > b for a, b in zip(perm, perm[1:]))] += 1
    return counts


def second(n, k):
    # Count surjections by inclusion-exclusion.
    return sum((-1)**(k-i) * C(k, i) * i**n for i in range(k+1)) // fac(k)


def first_row(n):
    # Coefficients of x(x+1)...(x+n-1) in ascending degree.
    row = [1]
    for i in range(n):
        row = [i*a+b for a, b in zip(row+[0], [0]+row)]
    return row


def weights(p):
    d = p + 1
    counts = eulerian(d)
    w = [F(r, fac(d)*C(p, i)) for i, r in enumerate(counts)]
    assert sum(counts) == fac(d) and min(w) > 0
    assert sum(C(p, i)*w[i] for i in range(p+1)) == 1
    # For a lattice point with z zero coordinates, only the p-z
    # positive coordinates can be upper endpoints of incident boxes.
    c = [sum(w[sum(bits)] for bits in product((0, 1), repeat=p-z))
         for z in range(p+1)]
    assert c[0] == 1 and c[-1] == F(1, fac(d))
    assert all(x > y > 0 for x, y in zip(c, c[1:]))
    a = [sum((-1)**(j-z)*C(j, z)*c[z] for z in range(j+1))
         for j in range(p+1)]
    for j in range(p+1):
        assert a[j] == F((-1)**j * fac(d-j) * second(d, d-j), fac(d)*C(p, j))
        assert sum(C(j, i)*a[i] for i in range(j+1)) == c[j]
    for n in range(1, d+3):
        assert sum(a[j]*C(p, j)*C(n+p-j, d-j) for j in range(p+1)) == F(n**d, fac(d))
    print('p=%d  Eulerian=%s  c=[%s]' % (p, counts, ', '.join(map(str, c))))
    return c, a


def check_inverse():
    # After averaging over coordinate sections, the signed second-kind
    # matrix acts on the vector of factorial-scaled section lengths.
    for d in range(1, 10):
        for k in range(1, d+1):
            assert sum(first_row(d)[i] * (-1)**(i-k) * second(i, k)
                       for i in range(k, d+1)) == int(k == d)
            assert sum((-1)**(d-i) * second(d, i) * first_row(i)[k]
                       for i in range(k, d+1)) == int(k == d)
            # Coefficient of any fixed codimension d-k section, including
            # both averaging factors and the number of intermediate sections.
            coeff = sum(F(first_row(d)[i]*C(d-k, d-i)*fac(i), C(d-1, d-i))
                        * tables[i-1][1][i-k] for i in range(k, d+1))
            assert coeff == (fac(d) if d == k else 0)
    print('Stirling inverses and section coefficients: OK (dimensions 1..9)')


def example(name, box, height, multiplicity, equality):
    p = len(box)
    c, a = tables[p]
    sections = [0] * (p+1)
    positive = F(0)
    for u in product(*(range(b) for b in box)):
        h, z = height(u), u.count(0)
        positive += h*c[z]
        # The column belongs to exactly C(z,j) codimension-j sections.
        for j in range(z+1):
            sections[j] += h*C(z, j)
    rhs = fac(p+1)*sum(ai*li for ai, li in zip(a, sections))
    assert rhs == fac(p+1)*positive
    assert (multiplicity == rhs) if equality else (multiplicity < rhs)
    print('%s: length=%d  e=%s %s %s' %
          (name, sections[0], multiplicity, '=' if equality else '<', rhs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that checks are active.')
    tables = {0: ([F(1)], [F(1)])}
    for p in range(1, 9):
        tables[p] = weights(p)
    check_inverse()
    # Pure-power complete intersection. The Newton complement is a simplex.
    for b in [(2, 2), (2, 3, 4), (2, 3, 4, 5)]:
        example('pure powers %s' % (b,), b[1:], lambda u: b[0], prod(b), False)
    # Convex radial height is affine between integer sums, so the Newton
    # boundary is exactly its graph. Integrating the two simplex heights
    # gives N^(p+1)+2*K^(p+1). The two slopes rule out maximal-ideal powers.
    for p, N, K in [(1, 3, 1), (2, 3, 1), (3, 4, 2), (8, 3, 1)]:
        example('two slopes p=%d N=%d K=%d' % (p, N, K), (N,)*p,
                lambda u: max(N-sum(u), 0) + 2*max(K-sum(u), 0),
                N**(p+1)+2*K**(p+1), True)
    print('All checks passed.')
