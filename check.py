"""Independent row-subset permanent and first-block recurrence. Python 3.8+."""
from itertools import permutations
from math import factorial


def direct(b, row):
    n = len(row)
    dp = {0: 1}
    for i in range(n):
        new = {}
        for mask, count in dp.items():
            for j in range(max(0, i-1), n):
                if mask >> j & 1:
                    continue
                entry = b if j == i-1 else row[j-i]
                key = mask | (1 << j)
                new[key] = new.get(key, 0) + count * entry
        dp = new
    return dp[(1 << n)-1]


def blocks(b, row):
    weights = [x*b**j for j, x in enumerate(row)]
    p = [1]
    for m in range(1, len(row)+1):
        p.append(sum(weights[j]*p[m-1-j] for j in range(m)))
    return p[-1]


def check(n):
    first, second = None, None
    winners, runners = [], []
    for perm in permutations(range(1, n+2)):
        b, *row = perm
        p = blocks(b, row)
        if n <= 6:
            assert direct(b, row) == p
        if first is None or p < first:
            second, runners = first, winners
            first, winners = p, [perm]
        elif p == first:
            winners.append(perm)
        elif second is None or p < second:
            second, runners = p, [perm]
        elif p == second:
            runners.append(perm)
    if n >= 3:
        ascending = tuple(range(1, n+2))
        assert winners == [ascending]
        assert second == first + 3
        assert runners == [ascending[:-2] + ascending[-2:][::-1]]
    else:
        assert first == 7 and len(winners) == 4
    print(n, factorial(n+1), first, len(winners), second, len(runners))


if __name__ == '__main__':
    print('size  assignments  minimum  multiplicity  second  multiplicity')
    for size in range(2, 9):
        check(size)
    a, c = 2, 7
    for n in range(3, 101):
        a, c = c, 4*c-2*a
        r = list(range(2, n+2))
        assert blocks(1, r) == c
        r[-2:] = reversed(r[-2:])
        assert blocks(1, r) == c+3
        if 16 <= n <= 20:
            print('n =', n, 'minimum =', c)
