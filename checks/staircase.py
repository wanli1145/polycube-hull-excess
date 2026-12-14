"""核对三维斜楼梯的凸包体积。仅用 Python 3 标准库和整数、分数运算。

输入限定为构造好的有限样例。枚举支撑平面，按平面去重，
再把每个面投影到坐标面，取二维凸包后用有向四面体计算体积。
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def boundary(points, n):
    # 删去法向量不为零的一维，在另外两维的投影上求凸包。
    k = max(range(3), key=lambda i: abs(n[i]))
    i, j = (k+1) % 3, (k+2) % 3
    seq = sorted(points, key=lambda p: (p[i], p[j]))

    def half(path):
        out = []
        for p in path:
            while len(out) > 1:
                turn = cross(sub(out[-1], out[-2]), sub(p, out[-1]))
                if turn[k] > 0:
                    break
                out.pop()
            out.append(p)
        return out[:-1]

    face = half(seq) + half(reversed(seq))
    return face if n[k] > 0 else face[::-1]


def volume(vertices):
    points = sorted(set(vertices))
    seen = set()
    total = 0
    for a, b, c in combinations(points, 3):
        normal = cross(sub(b, a), sub(c, a))
        scale = gcd(*normal)
        if not scale:
            continue
        n = tuple(v // scale for v in normal)
        h = dot(n, a)
        # 同一平面的两个朝向只处理一次。
        if (n, h) in seen:
            continue
        seen.add((n, h))
        opposite = tuple(-v for v in n)
        seen.add((opposite, -h))
        signs = [dot(n, p)-h for p in points]
        if min(signs) < 0 < max(signs):
            continue
        if max(signs) > 0:
            n = opposite
        face = boundary([p for p, s in zip(points, signs) if s == 0], n)
        for i in range(1, len(face)-1):
            total += dot(face[0], cross(face[i], face[i+1]))
    return Fraction(total, 6)


def measure(cells):
    cells = set(cells)
    # 面连通性
    visited = {min(cells)}
    stack = list(visited)
    while stack:
        x = stack.pop()
        for i, direction in product(range(3), (-1, 1)):
            y = list(x)
            y[i] += direction
            y = tuple(y)
            if y in cells and y not in visited:
                visited.add(y)
                stack.append(y)
    assert visited == cells
    box = 1
    for axis in zip(*cells):
        box *= max(axis) - min(axis) + 1
    # 各 (x-z,y-z) 相同的格点共线，取最外两个端点保持凸包。
    columns = {}
    for x, y, z in cells:
        for i, j, k in product(range(2), repeat=3):
            p = x+i, y+j, z+k
            columns.setdefault((p[0]-p[2], p[1]-p[2]), []).append(p)
    points = {p for group in columns.values() for p in (min(group), max(group))}
    return volume(points) - len(cells), box - len(cells)


def stairs(t):
    x = [0, 0, 0]
    yield tuple(x)
    for _ in range(t):
        for i in range(3):
            x[i] += 1
            yield tuple(x)


if __name__ == "__main__":
    assert measure([(0, 0, 0)]) == (0, 0)
    cut = set(product(range(2), repeat=3)) - {(0, 0, 0), (1, 1, 1)}
    assert measure(cut) == (Fraction(5, 3), 2)
    assert measure([(i, j, 0) for i in range(4) for j in range(i+1)]) == (Fraction(3, 2), 6)
    print("t    n     D        H")
    for t in (1, 2, 3, 5, 10, 21, 100):
        d, h = measure(stairs(t))
        assert (d, h) == (Fraction(21*t-11, 6), t**3 + 3*t*t)
        print(f"{t:3} {3*t+1:4} {str(d):>8} {h:8}")
