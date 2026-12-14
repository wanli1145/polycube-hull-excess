"""Exercise collapse order, reconstruction and split runs in small labelled boxes."""
from itertools import permutations, product
from math import prod
from kernels import connected


def box(sides):
    return set(product(*map(range, sides)))


def runs(sides, cells, axis):
    size = prod(sides) // sides[axis]
    full = [sum(p[axis] == i for p in cells) == size for i in range(sides[axis])]
    groups = []
    for i, flag in enumerate(full):
        if flag and i and full[i-1]:
            groups[-1].append(i)
        else:
            groups.append([i])
    return groups


def compress(sides, cells, order):
    maps = [None] * len(sides)
    sides = list(sides)
    for i in order:
        groups = runs(sides, cells, i)
        maps[i] = groups
        index = {x: j for j, group in enumerate(groups) for x in group}
        cells = {p[:i] + (index[p[i]],) + p[i+1:] for p in cells}
        sides[i] = len(groups)
    expanded = {q for p in cells for q in product(*(maps[i][x] for i, x in enumerate(p)))}
    return tuple(sides), cells, maps, expanded


def check(sides, cells):
    results = [compress(sides, cells, order) for order in permutations(range(3))]
    assert all(x == results[0] for x in results)
    shape, core, _, expanded = results[0]
    assert expanded == cells
    assert connected(core)
    assert prod(shape)-len(core) == prod(sides)-len(cells)
    assert all(len(g) == 1 for i in range(3) for g in runs(shape, core, i))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    shape = (2, 2, 3)
    sites = sorted(box(shape))
    count = 0
    for bits in range(1, 1 << len(sites)):
        cells = {p for i,p in enumerate(sites) if bits >> i & 1}
        if all(len({p[i] for p in cells}) == shape[i] for i in range(3)) and connected(cells):
            check(shape, cells)
            count += 1
    # Two or three separated runs, both shorter and longer than one, on each axis.
    for shape in ((5, 6, 7), (8, 9, 10)):
        check(shape, box(shape) - {(2, 2, 2)})
        check(shape, box(shape) - {(2, 2, 2), (5, 5, 5)} if shape[0] > 5
              else box(shape) - {(1, 1, 1), (3, 3, 3)})
    print(count, 'spanning patterns and 4 split-run cases passed in all 6 orders')
