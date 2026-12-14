#!/usr/bin/env python3
"""Exact tests of the regular local inequality. Standard library, no input files."""
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Do not disable assertions")


def rising(d, t):
    return prod(t + i for i in range(d))


def check_coefficients(size=18):
    # Build the two Stirling tables recursively and compare with direct convolutions.
    first, second = [[0] * (size + 1) for _ in range(size + 1)], [[0] * (size + 1) for _ in range(size + 1)]
    first[0][0] = second[0][0] = 1
    for d in range(1, size + 1):
        for k in range(1, d + 1):
            first[d][k] = first[d-1][k-1] + (d-1)*first[d-1][k]
            second[d][k] = second[d-1][k-1] + k*second[d-1][k]
    checks = 0
    for m in range(1, size + 1):
        y = [0] + [(-1)**(i+1)*comb(m, i) for i in range(1, size + 1)]
        power = [1] + [0]*size
        for k in range(1, size + 1):
            power = [sum(power[i]*y[j-i] for i in range(j)) for j in range(size + 1)]
            for d in range(k, size + 1):
                rhs = sum(first[d][r]*m**r*(-1)**(r-k)*second[r][k]*factorial(k)
                          for r in range(k, d + 1))
                assert factorial(d)*power[d] == rhs, (d, k, m)
                checks += 1
    print("Coefficient identities:", checks)


def polygon_multiplicity(h):
    # h[x] is the least y in the ideal at x. Include the first zero.
    hull = []
    for x, y in enumerate(h):
        while len(hull) >= 2:
            a, b = hull[-2]
            c, f = hull[-1]
            if (c-a)*(y-b) > (f-b)*(x-a):
                break
            hull.pop()
        hull.append((x, y))
    return sum((c-a)*(b+f) for (a, b), (c, f) in zip(hull, hull[1:]))


def plane_product(h, g):
    out = [h[0] + g[0]]*(len(h) + len(g) - 1)
    for x, y in enumerate(h):
        for i, j in enumerate(g):
            out[x+i] = min(out[x+i], y+j)
    return out


def check_plane(side=7):
    ideals = tests = equal = 0
    for nondecreasing in combinations_with_replacement(range(side + 1), side):
        h = [i for i in reversed(nondecreasing) if i] + [0]
        if len(h) == 1:
            continue
        ideals += 1
        e = polygon_multiplicity(h)
        is_power = h == list(range(h[0], -1, -1))
        heights = [[], h]
        for m in range(2, 7):
            heights.append(plane_product(heights[-1], h))
            # Compare 2(m^2 L_1-L_m) >= (m^2-m) sqrt(e) without rounding.
            lhs = 2*(m*m*sum(h) - sum(heights[m]))
            rhs2 = (m*m-m)**2*e
            assert lhs >= 0 and lhs**2 >= rhs2, (h, m)
            assert (lhs**2 == rhs2) == is_power, (h, m)
            equal += int(lhs**2 == rhs2)
            tests += 1
        for a, b in ((2, 4), (2, 6), (3, 6)):
            k = b//a
            lhs = 2*(k*k*sum(heights[a]) - sum(heights[b]))
            rhs2 = (k*k-k)**2*a*a*e
            assert lhs >= 0 and lhs**2 >= rhs2
            assert (lhs**2 == rhs2) == (heights[a] == list(range(heights[a][0], -1, -1)))
    assert ideals == comb(2*side, side) - 1
    print("Plane ideals, powers checked, equalities, additional divisibility checks:", ideals, tests, equal, 3*ideals)
    hole = [4, 3, 3, 1, 0]
    assert sum(hole) == 11 and polygon_multiplicity(hole) == 16
    assert plane_product(hole, hole) == list(range(8, -1, -1))


def colength(gens, bound, d):
    # Generate the upward closure in a finite cube. Pure powers ensure sufficiency.
    cube = list(product(range(bound), repeat=d))
    ideal = set(gens)
    count = 0
    for z in cube:  # lex order puts all immediate predecessors first
        if z in ideal or any(z[:i] + (v-1,) + z[i+1:] in ideal for i, v in enumerate(z) if v):
            ideal.add(z)
        else:
            count += 1
    return count


def check_layers(d, q):
    # Any subset of the degree-q monomials, with all pure powers compulsory.
    # The Newton complement is always the q-simplex, so T=q exactly.
    layer = [z for z in product(range(q + 1), repeat=d) if sum(z) == q]
    forced = {z for z in layer if q in z}
    optional = [z for z in layer if z not in forced]
    tests = equal = 0
    for mask in range(1 << len(optional)):
        gens = forced | {z for i, z in enumerate(optional) if mask & (1 << i)}
        g1 = factorial(d)*colength(gens, q, d) - rising(d, q)
        power = gens
        for m in range(2, 5):
            power = {tuple(a+b for a, b in zip(x, y)) for x in power for y in gens}
            gm = factorial(d)*colength(power, m*q, d) - rising(d, m*q)
            assert 0 <= gm <= m**d*g1
            assert (gm == m**d*g1) == (len(gens) == len(layer))
            equal += int(gm == m**d*g1)
            tests += 1
    print("Layer d, q, ideals, powers checked, equalities:", d, q, 1 << len(optional), tests, equal)


def multiply_f2(f, g):
    out = set()
    for a, b in f:
        for c, d in g:
            out.symmetric_difference_update({(a+c, b+d)})
    return out


def check_nonmonomial():
    # I = (x^2+y^b, xy) in F_2[[x,y]]. Its generators imply x^3,y^(b+1) in I.
    # Hence truncating x,y separately at 3m,(b+1)m preserves the quotient.
    for b in (2, 3):
        f, g = {(2, 0), (0, b)}, {(1, 1)}
        generators = [{(0, 0)}]
        lengths = []
        for m in range(1, 7):
            generators = [multiply_f2(h, f) for h in generators] + [multiply_f2(generators[-1], g)]
            rows = {}
            width, height = 3*m, (b+1)*m
            for h in generators:
                for i, j in product(range(width), range(height)):
                    row = sum(1 << ((i+a)*height+j+c) for a, c in h if i+a < width and j+c < height)
                    while row:
                        lead = row.bit_length() - 1
                        if lead not in rows:
                            rows[lead] = row
                            break
                        row ^= rows[lead]
            L = width*height - len(rows)
            lengths.append(L)
            assert L == (b+2)*comb(m+1, 2)
            if m > 1:
                lhs = 2*(m*m*lengths[0]-L)
                assert lhs > 0 and lhs**2 > (m*m-m)**2*(b+2)
        print("Nonmonomial b, lengths:", b, lengths)


def check_singular():
    # k[[u,x_1,...,x_d]]/(u^2), I = maximal ideal. Normalized T=1.
    for d in range(1, 19):
        length2 = comb(d+1, d) + comb(d, d)
        assert factorial(d)*length2 - rising(d, 2) == factorial(d)
    print("Singular normalized counterexamples checked: dimensions 1 to 18")


if __name__ == "__main__":
    check_coefficients()
    check_plane()
    check_layers(3, 3)
    check_layers(4, 2)
    check_nonmonomial()
    check_singular()
