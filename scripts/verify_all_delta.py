"""Finite certificates for Lemmas 7.2 and 8.2, arithmetic checks, and the model of Theorem 4."""

import ast
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceil_div(n, d):
    return -(-n // d)


@lru_cache(None)
def trees(n):
    if n == 1:
        return ((),)
    return tuple(multisets(n - 1, 1, None, False))


def multisets(remaining, min_size, min_tree, components):
    if remaining == 0:
        yield ()
        return
    for cost in range(min_size, remaining + 1):
        for tree in trees(cost + int(components)):
            if cost == min_size and min_tree is not None and tree < min_tree:
                continue
            for tail in multisets(remaining - cost, cost, tree, components):
                yield (tree,) + tail


def forest_data(forest):
    parents, sizes = [], []

    def visit(tree, parent):
        u = len(parents)
        parents.append(parent)
        sizes.append(1)
        for child in tree:
            sizes[u] += visit(child, u)
        return sizes[u]

    for tree in forest:
        visit(tree, -1)
    return parents, sizes


@lru_cache(None)
def tree_matching(tree):
    children = [tree_matching(child) for child in tree]
    free = sum(max(pair) for pair in children)
    used = free + max(
        (1 + unmatched - max(unmatched, matched) for unmatched, matched in children),
        default=0,
    )
    return free, used


def matching(forest):
    return sum(max(tree_matching(tree)) for tree in forest)


def code(tree):
    return "(" + "".join(sorted(code(child) for child in tree)) + ")"


def feasible_pairs(r, g):
    """Structural size and solo bounds (S) and (G), with the matching bound (N)."""
    for b in range(1, r):
        a = r + 1 + g - b
        for bp in range(1, b + 1):
            d = a - bp + g
            high = b + bp >= r
            if 2 * bp < a + 2 * g + 1 or max(d + 1, 2 if high else 0) > a - 2:
                continue
            yield a, b, bp


@lru_cache(None)
def transfer_weights(bp):
    return tuple(sorted({0, bp, 2 * bp} | {2 * d for d in range(1, bp)}))


@lru_cache(None)
def full_costs(b, g, bp, d, known, leaf, children):
    """Proposition 8.1, equation (D1): full-class cost for each incoming price."""
    weights = transfer_weights(bp)
    scale = 2 * bp
    C = b - g + d
    mixes = [
        (alpha, (d - 1) * scale - (bp + 1) * alpha, children[i])
        for i, alpha in enumerate(weights)
        if d * scale <= alpha * bp
    ]
    costs = []
    for incoming in weights:
        raw = incoming * C
        if leaf and d <= bp:
            raw -= (2 + bp - d) * scale
            if not known:
                raw = max(0, raw)
        best = raw + children[0]
        for alpha, constant, below in mixes:
            fee = constant + max(0, incoming + alpha - scale) * C
            if not known:
                fee = max(0, fee)
            best = min(best, fee + below)
        costs.append(best)
    return tuple(costs)


def support_bound(r, g, b, bp, par, size, active, unknown_matching=False):
    """Proposition 8.1, equation (D2): minimize root fees with enough sources."""
    a = r + 1 + g - b
    delta = r - b - bp
    roots = [v for v, p in enumerate(par) if p < 0]
    z = a - len(par) + len(roots)
    seed = int(0 < b - bp <= g + 1)
    missing = (b if b > bp and 2 * b >= r else seed) + seed
    needed = (
        max(0, len(roots) - 2 * g - 2)
        if unknown_matching
        else max(0, delta - sum(par[par[v]] >= 0 for v in active))
    )
    weights = transfer_weights(bp)
    scale = 2 * bp
    costs = [[0] * len(weights) for _ in par]
    for v in reversed(range(len(par))):
        p = par[v]
        if p >= 0:
            row = full_costs(
                b, g, bp, size[p] - 1, v in active, size[v] == 1, tuple(costs[v])
            )
            costs[p] = [x + y for x, y in zip(costs[p], row)]
    dp = {0: 0}
    for root in roots:
        # Equation (D2) uses the grid symmetry f -> 1-f.
        available = min(
            needed, 1 if unknown_matching else sum(par[v] == root for v in active)
        )
        no_source = min(
            (r + 2) * f + v for f, v in zip(weights[:-1], reversed(costs[root][1:]))
        )
        omitted = (r + 2) * scale + costs[root][0]
        nxt = {}
        for q, val in dp.items():
            nq = min(needed, q + available)
            retain_cost = val + no_source
            omit_cost = val + omitted
            nxt[q] = min(nxt.get(q, retain_cost), retain_cost)
            nxt[nq] = min(nxt.get(nq, omit_cost), omit_cost)
        dp = nxt
    check(needed in dp, "adaptive root source count")
    return dp[needed] - (2 * z + r + missing) * scale


def allocation_test(r, g, b, bp, forest, counters):
    """Lemma 8.2: test each support and x with the two root recurrences."""
    a = r + 1 + g - b
    d = a - bp + g
    beta, delta = b + bp, r - b - bp
    par, size = forest_data(forest)
    roots = [v for v, p in enumerate(par) if p < 0]
    kids = [[v for v, p in enumerate(par) if p == u] for u in range(len(par))]
    edges = [v for v, p in enumerate(par) if p >= 0]
    c, u = len(edges), len(roots)
    seed = int(0 < b - bp <= g + 1)
    mmin = b if b > bp and 2 * b >= r else seed
    if seed and u == 2 and c + u == a and 2 * b >= r:
        counters["singleton_Hall"] += 1
        return
    cap = [r - a + n for n in size]
    total = sum(cap[par[v]] for v in edges)
    cover = matching(forest)
    k0 = 3 * g + c + 2 + seed
    shape_span = [1, (total - k0) // d]
    for coeff, rhs in (
        ((r - 1) * (bp - g) - r * d, r * k0 + (r - 1) * (3 * g + 1)),
        (cover - d, k0 - cover),
        (-r * d, r * k0 - (r - 1) * total),
    ):
        at_least(shape_span, coeff, rhs)
    xmin, xmax = shape_span
    if xmin > xmax:
        counters["initial_x_interval_shapes"] += 1
        return
    level = bp + g
    root_fractions = [
        Fraction(size[v] - 1, level) if 2 * (size[v] - 1) <= level else Fraction(1)
        for v in roots
    ]
    root_base = 2 * (a - c) + beta + mmin + seed - (beta + 2) * sum(root_fractions)
    pair_saving = 1 + level - max(0, b - bp - 2 * g + 2)
    smax = (u - 1) // (c + u - a) if c + u > a else None
    if smax is not None:
        pairs = sum(size[v] == 2 for v in roots)
        confirmed = max(0, d + 1 - (cover - pairs))
        root_hits = max(confirmed, 2 * (d + 1) - c)
        empty_limit = (a - c) * smax - 1 - root_hits
        pair_gain = max(0, Fraction(beta + 2, level) + pair_saving)
        if root_base + confirmed * pair_gain > delta * empty_limit:
            counters["short_capacity_shapes"] += 1
            return
    # Additional known dominated edges can only improve the support bound.
    # Every positive support contains a matching of exactly d+1 edges.
    if support_bound(r, g, b, bp, par, size, set(), True) < 0:
        counters["static_shapes"] += 1
        return
    good_masks = []
    bad_masks = []
    for chosen in combinations(range(c), d + 1):
        active = {edges[i] for i in chosen}
        if len(active | {par[v] for v in active}) != 2 * (d + 1):
            continue
        mask = sum(1 << i for i in chosen)
        if support_bound(r, g, b, bp, par, size, active) < 0:
            good_masks.append(mask)
        else:
            bad_masks.append(mask)
    if not bad_masks:
        counters["static_shapes"] += 1
        return

    # Only supersets of an unresolved matching can survive. A negative
    # certificate on any support also excludes every larger support.
    def supersets(mask):
        available = ((1 << c) - 1) ^ mask
        sub = available
        while True:
            yield mask | sub
            if sub == 0:
                break
            sub = (sub - 1) & available

    candidates = {mask for bad in bad_masks for mask in supersets(bad)}
    for good in good_masks:
        candidates.difference_update(supersets(good))
    supports = []
    for mask in sorted(candidates):
        if mask not in candidates:
            continue
        active = {v for i, v in enumerate(edges) if mask & (1 << i)}
        if support_bound(r, g, b, bp, par, size, active) >= 0:
            supports.append(active)
        else:
            candidates.difference_update(supersets(mask))
    if not supports:
        counters["static_shapes"] += 1
        return
    counters["surviving_shapes"] += 1
    counters["remaining_supports"] += len(supports)

    for active in supports:
        parents_used = {par[v] for v in active}
        active_capacity = sum(cap[par[v]] for v in active)
        short_demand = root_base
        for root, fraction in zip(roots, root_fractions):
            if size[root] == 2 and kids[root][0] in active:
                short_demand += max(0, (beta + 2) * fraction + pair_saving)
        least_short = max(
            0, ceil_div(short_demand.numerator, delta * short_demand.denominator)
        )
        if smax is not None and least_short > (a - c) * smax - 1 - len(
            parents_used.intersection(roots)
        ):
            counters["short_capacity_supports"] += 1
            continue
        counters["surviving_supports"] += 1
        place_need = k0 + len(parents_used) + least_short
        xspan = [xmin, min(xmax, (active_capacity - place_need) // d)]
        at_least(xspan, bp - g - d, place_need + 3 * g + 1)
        # Leaf-first matching number of the positive support.
        occupied = set()
        for v in reversed(edges):
            if v in active and v not in occupied and par[v] not in occupied:
                occupied.update((v, par[v]))
        tau = len(occupied) // 2
        at_least(xspan, tau - d, k0 - tau)
        for x in range(xspan[0], xspan[1] + 1):
            counters["support_x_visits"] += 1
            needed = d * x + k0
            mumax = (bp - g) * x - 3 * g - 1

            # Equation (I). None denotes an impossible amount assignment.
            @lru_cache(None)
            def options(v, i, free_short=False):
                sub = kids[v]
                if not sub:
                    return min(0, x + 1 - i)
                vals = {0: 0}
                for child in sub:
                    more = {}
                    for amount in (
                        range(1, min(cap[v], mumax) + 1) if child in active else (0,)
                    ):
                        child_gain = options(child, amount)
                        if child_gain is None:
                            continue
                        for old, score in vals.items():
                            tot = old + amount
                            candidate = score + child_gain
                            if tot <= mumax and (
                                tot not in more or candidate > more[tot]
                            ):
                                more[tot] = candidate
                    vals = more

                def gain(o):
                    first = o - ceil_div(o, cap[v])
                    return first if free_short else min(first, x + 1 - i)

                return max((gain(o) + val for o, val in vals.items()), default=None)

            root_scores = [options(v, 0) for v in roots]
            if None in root_scores or sum(root_scores) < needed:
                counters["ordinary_recurrence_exclusions"] += 1
                continue
            # Adding all actual empty short places to N cancels their local
            # subtraction. This yields a second, simultaneous tree upper bound.
            with_empty = sum(options(v, 0, True) for v in roots)
            if with_empty < needed + least_short:
                counters["short_empty_recurrence_exclusions"] += 1
                continue
            counters["surviving_support_x_visits"] += 1
            check(
                False,
                f"Both root recurrences admit r={r}, b={b}, b'={bp}, "
                f"forest={forest}, support={sorted(active)}, x={x}.",
            )


def finite_degree(r, g):
    report = {}
    for a, b, bp in feasible_pairs(r, g):
        if b + bp >= r:
            continue
        d = a - bp + g
        counters = Counter()
        for c in range(d + 1, a - 1):
            for forest in multisets(c, 1, None, True):
                if 3 * c + 2 * len(forest) > 3 * a - 1 or matching(forest) <= d:
                    continue
                counters["shapes"] += 1
                allocation_test(r, g, b, bp, forest, counters)
        report[f"{b}/{bp}"] = dict(counters)
    return report


def at_least(interval, coefficient, rhs):
    """Intersect an integer interval with coefficient*x >= rhs."""
    if coefficient > 0:
        interval[0] = max(interval[0], ceil_div(rhs, coefficient))
    elif coefficient < 0:
        interval[1] = min(interval[1], rhs // coefficient)
    elif rhs > 0:
        interval[1] = interval[0] - 1


@lru_cache(None)
def worst_tree(g, b, bp, s, n, used):
    # Equation (B): values in half units, indexed by designated matching size.
    d = n - 1
    dp = {(0, 0, 0): 0}
    for filled in range(d):
        for (old, hit, number), fee in list(dp.items()):
            if old != filled:
                continue
            for sub in range(1, d - old + 1):
                for yes in range(2 - int(used or hit)):
                    part = worst_tree(g, b, bp, s, sub, yes)
                    coeff = 2 * d - bp + g
                    cost = -3 - 3 * g * s + coeff * (s if coeff > 0 else 1)
                    if sub == 1 and d <= bp + g:
                        # A dominated terminal always saves the witness and
                        # min(2g,bp+g-d) on each of its other members.
                        raw = -2 * (
                            2 + bp + g - d + (s - 1) * min(2 * g, bp + g - d)
                        ) + min(b - g + d, bp * s + 1)
                        cost = min(cost, raw)
                    if not yes:
                        cost = max(0, cost)
                    for j, x in part:
                        key = (old + sub, int(bool(hit or yes)), number + yes + j)
                        candidate = fee + cost + x
                        dp[key] = max(dp.get(key, candidate), candidate)
    res = {}
    for (filled, hit, number), fee in dp.items():
        if filled == d:
            res[number] = max(res.get(number, fee), fee)
    return tuple(sorted(res.items()))


def half_cost(r, g, b, bp, c, u, s, ds):
    a = r + 1 + g - b
    z = a - c
    h = r - b - bp + 2 * g + 2
    dp = {0: 0}
    for d in ds:
        more = {}
        for n, x in dp.items():
            for j, y in worst_tree(g, b, bp, s, d + 1, False):
                candidate = x + y
                more[n + j] = max(more.get(n + j, candidate), candidate)
        dp = more
    if h not in dp:
        return True
    F = Fraction(u, 2)
    seed = int(0 < b - bp <= 1 + g)
    miss = (b if 2 * b >= r and b > bp else seed) + seed
    # With all f=1/2: combine both the ordinary root bound and the reverse one.
    budget = min(
        (b + bp + 2) * F + (r - b - bp) * (z * s - 1 - (s - 1) * F),
        (b + bp + h + 2) * F
        - h
        - 2 * g * (z * s - 1 - (s - 1) * F)
        + Fraction(s * min(u, h), 2),
    )
    return 2 * z + b + bp + miss > budget + Fraction(dp[h], 2)


def nearby_trees(r, g, b, bp, c, u, s, small, medium, big, small_mass, medium_mass):
    """Enumerate component orders, then maximize the charge over their tree shapes."""
    a = r + 1 + g - b
    z = a - c
    h = r - b - bp + 2 * g + 2
    d1 = (bp - g) // 2
    d2 = (bp + g) // 2

    def parts(total, length, low, high):
        if length == 0:
            if total == 0:
                yield ()
            return
        for first in range(
            max(low, total - high * (length - 1)), min(high, total // length) + 1
        ):
            for tail in parts(total - first, length - 1, first, high):
                yield (first,) + tail

    for v0 in parts(small_mass, small, 1, d1):
        for v1 in parts(medium_mass, medium, d1 + 1, d2):
            for v2 in parts(c - small_mass - medium_mass, big, d2 + 1, c):
                ds = v0 + v1 + v2
                if sum((d + 1) // 2 for d in ds) < h:
                    continue
                worst = max(ds)

                # All classes use alpha=1/2. One unit of a direct child's
                # subtree-size bound disappears at each further depth.
                def fee(d):
                    return (
                        Fraction(1 - g * s, 2)
                        + max(0, Fraction(2 * d - bp - g, 2)) * s
                        - 2
                    )

                direct, deeper = fee(worst), fee(worst - 1)
                # At least h-u dominated matching children have a full parent.
                parents_max = c - (h - u)
                penalty = parents_max * max(0, direct) + (c - parents_max) * max(
                    0, deeper
                )
                penalty += (h - u) * min(0, deeper)
                F = Fraction(u, 2)
                rhs = (b + bp + h + 2) * F + Fraction(s * u, 2)
                lhs = 2 * z + b + bp + h + 2 * g * (z * s - 1 - (s - 1) * F)
                if lhs <= rhs + penalty and not half_cost(r, g, b, bp, c, u, s, ds):
                    return False
    return True


def bridge_row(g, rmax):
    """Lemma 7.2: apply (T), then the three-tier bounds (J), (W), (U) and (B)."""
    last = set()
    for delta in range(1, (rmax - 6 * g - 4) // 3 + 1):
        for bp in range(3 * g + delta + 2, (rmax - delta) // 2 + 1):
            a = bp + g + delta + 1
            h = delta + 2 * g + 2
            m1, m2 = bp - g, bp + g
            d1, d2 = m1 // 2, m2 // 2
            den = m1 * m2
            bmax = rmax - delta - bp
            for c in range(h, a - 1):
                z = a - c
                wave_max = (c * (bmax - g + c) // (h - 1) - 1) // g
                # Two-tier analytic test. For K positive the signed comparison
                # is affine in the small-tree mass, so both endpoints suffice.
                coefficient = rmax + 2 * g + 4
                coarse = (2 + 3 * g) * h * m2 >= 2 * coefficient * (c - m2)
                twice_tail = 3 * g * (g // 4) if g >= 12 else 0
                coarse = coarse or twice_tail * m2 >= 2 * coefficient * (c - m2)
                for kbig in range(1, c // (d2 + 1) + 1):
                    upper_mass = c - kbig * (d2 + 1)
                    lower_mass = max(
                        0, twice_tail * m2 // (2 * coefficient) - (kbig - 1) * m2 + 1
                    )
                    if lower_mass > upper_mass:
                        continue
                    for mass in (lower_mass, upper_mass):
                        twice_p = 2 * h - c + mass + kbig * (d2 - 1)
                        if (2 + 3 * g) * twice_p * m2 < 4 * coefficient * (
                            (kbig - 1) * m2 + mass
                        ):
                            coarse = False
                if coarse:
                    continue
                for u in range(max(1, 2 * h - c), min(c, (3 * z - 1) // 2) + 1):
                    smax = min(wave_max, (u - 1) // (u - z)) if u > z else wave_max
                    for k1 in range(min(u, (c - u) // d1) + 1):
                        for k2 in range(min(k1, (c - u - k1 * d1) // (d2 - d1)) + 1):
                            medium = k1 - k2
                            for sm in range(
                                u - k1,
                                min(
                                    (u - k1) * d1, c - k2 * (d2 + 1) - medium * (d1 + 1)
                                )
                                + 1,
                            ):
                                if not k1 and sm != c:
                                    continue
                                mid = min(medium * d2, c - sm - k2 * (d2 + 1))
                                if not k2 and sm + mid != c:
                                    continue
                                fn = k2 * den + sm * m2 + mid * m1
                                large = (
                                    min(h, k1 + c - h, (c - sm - k1 * d1 + k1) // 2)
                                    if k1
                                    else 0
                                )
                                P = h - large
                                twice = 3 * P - min(P, u - k1)
                                B = bmax + bp if fn > den else 2 * bp
                                # All three right sides are affine in the actual s.
                                iv = [3, smax]
                                fmin = (
                                    fn
                                    if not k2
                                    else k2 * den + sm * m2 + medium * (d1 + 1) * m1
                                )
                                at_least(
                                    iv,
                                    2 * delta * (z * den - fmin) - twice * g * den,
                                    2
                                    * (
                                        (2 * z + B + delta) * den
                                        - (B + 2) * fn
                                        - delta * fmin
                                    )
                                    + twice * den,
                                )
                                if iv[0] > iv[1]:
                                    continue
                                at_least(
                                    iv,
                                    2 * ((2 * g - 1) * fn + (u - 2 * g * z) * den)
                                    - twice * g * den,
                                    2
                                    * (
                                        (2 * z + B + h - 2 * g) * den
                                        - (B + h + 2 - 2 * g) * fn
                                    )
                                    + twice * den,
                                )
                                at_least(
                                    iv,
                                    2 * (bp * fn + (min(h, u) - 2 * g * z) * den)
                                    - twice * g * den,
                                    2 * ((2 * z + 2 * bp + h - 2 * g) * den - fn)
                                    + twice * den,
                                )
                                if iv[0] > iv[1]:
                                    continue
                                # Now use actual b, s, and every possible medium mass.
                                for b in range(bp, bmax + 1):
                                    r = b + bp + delta
                                    beta = b + bp
                                    seed = int(0 < b - bp <= g + 1)
                                    omin = b if 2 * b >= r and b > bp else seed
                                    for s in range(iv[0], iv[1] + 1):
                                        for mv in range(medium * (d1 + 1), mid + 1):
                                            if not k2 and sm + mv != c:
                                                continue
                                            f = k2 * den + sm * m2 + mv * m1
                                            lhs = 2 * den * (
                                                2 * z + beta + omin + seed
                                            ) + den * twice * (1 + g * s)
                                            short = z * s - 1
                                            if lhs > 2 * (
                                                (beta + 2) * f
                                                + delta * (short * den - (s - 1) * f)
                                            ):
                                                continue
                                            if lhs > 2 * (
                                                (beta + h + 2) * f
                                                - (h + 2 * g * short) * den
                                                + 2 * g * (s - 1) * f
                                                + s * (u * den - f)
                                            ):
                                                continue
                                            cover = min(c, (c + u) // 2)
                                            cap = c * (b - g) + (c - u + 1) ** 2 + u - 1
                                            k0 = g * s + c + 2 + seed
                                            needed_empty = max(
                                                0,
                                                ceil_div(
                                                    lhs - 2 * (beta + 2) * f,
                                                    2 * den * delta,
                                                ),
                                            )
                                            found = False
                                            for x in range(
                                                1, (cap - k0) // (h - 1) + 1
                                            ):
                                                n = (h - 1) * x + k0
                                                mu = min(cap, (bp - g) * x - g * s - 1)
                                                if (
                                                    n <= cover * (x + 1)
                                                    and mu >= n + h + needed_empty
                                                    and (r - 1) * mu >= r * n
                                                    and (a - 2) * mu
                                                    >= r
                                                    + 1
                                                    + g * a * s
                                                    + omin
                                                    + (a - 1) * (n - c)
                                                ):
                                                    found = True
                                                    break
                                            if found:
                                                last.add((r, b, bp, c, u, s))
                                                check(
                                                    nearby_trees(
                                                        r,
                                                        g,
                                                        b,
                                                        bp,
                                                        c,
                                                        u,
                                                        s,
                                                        u - k1,
                                                        medium,
                                                        k2,
                                                        sm,
                                                        mv,
                                                    ),
                                                    f"uncertified bridge {r, g, b, bp, c, u, s}",
                                                )
    return sorted(last)


def zero_surplus_model():
    """Theorem 4: construct one maximal independent transversal and evaluate its bounds."""
    s = x = 3000
    b, bp, r = 4000, 18, 4031
    a = r + 1 - b
    par = []
    sizes = []
    pairs = []
    roots = []
    for length in (13, 13, 3):
        root = len(par)
        roots.append(root)
        for pos in range(length + 1):
            v = root + pos
            par.append(v - 1 if pos else -1)
            sizes.append(length - pos + 1)
            if pos % 2:
                pairs.append((v - 1, v))
    nr = s + x
    amount = 3374
    assigned_count = [0] * nr
    witness_rows = []
    for j, (parent, child) in enumerate(pairs):
        assigned = {(j * amount + i) % nr for i in range(amount)}
        witness_rows.append(assigned)
        for y in assigned:
            assigned_count[y] += 1
        # Parent: one shared occupied place and a distinct place for each other row.
        # Child: one forbidden witness and one distinct solo place per other row.
        check(1 + nr - amount <= s - 1 and nr - amount <= s - 1, "pair occupancy")
        check(amount <= b + sizes[parent] - 1, "column and repeated-recipient degree")
    groups = [9] * nr
    groups[next(y for y, n in enumerate(assigned_count) if n <= 8)] = 10
    check(sum(groups) == bp * s + 1, "forward graph size")
    colors = Counter()
    offset = 0
    for group in groups:
        names = {(offset + i) % bp for i in range(group)}
        check(len(names) == group, "proper clique with cyclic forward names")
        colors.update(names)
        offset += group
    check(sorted(colors.values()) == [s] * (bp - 1) + [s + 1], "forward class sizes")
    for y, group in enumerate(groups):
        nonsolo = assigned_count[y]
        solo = a - nonsolo
        degree = group - 1 + (b - bp) + solo + 2 * nonsolo
        check(
            group >= 1 and degree <= r and nonsolo <= bp - group, "individual payer row"
        )
        check(solo >= a - bp + group, "solo requirement")
    # Complete each representative's nonsolo incidence in its child with
    # the fixed witness and another slot. Rotate the latter over the nonwitnesses.
    max_column_degree = 0
    for j, (p, v) in enumerate(pairs):
        ns = witness_rows[j]
        other = sorted(set(range(nr)) - ns)
        loads = [0] * s
        loads[0] = len(ns)
        for idx, y in enumerate(sorted(ns)):
            loads[1 + idx % (s - 1)] += 1
        for idx, y in enumerate(other):
            loads[1 + idx] += 1
        max_column_degree = max(max_column_degree, max(loads))
        check(max(loads) <= b + sizes[p] - 1, "child representative degree")
        check(max(loads[1:]) <= b, "single-hit recipient degrees")
    c = len(par) - len(roots)
    z = a - c
    delta = r - b - bp
    active = {w for _, w in pairs}
    h = a - bp + 1
    mu = sum(assigned_count)
    vacancy = amount - x - 2
    v = [vacancy + int(i in active) for i in range(len(par))]
    N = nr * a - mu - (a * s - 1 - c)
    K = (h - 1) * x + c + 2
    check(
        mu == 53984
        and N >= K
        and mu <= bp * x - 1
        and mu - len(pairs) - sum(v) - 2 == N,
        "transversal totals",
    )
    check((r - 1) * mu >= r * N and N <= len(pairs) * (x + 1), "cover and multiplicity")
    check(len(pairs) >= h and len(par) == a and 2 < s, "core and isolated pair")
    check((b - bp) * s >= b and b - bp >= 2 and b <= r, "outside omissions")
    # This upper allowance even caps EVERY full class by its actual forest parent.
    empty_cap = [(sizes[p] - 1 if p >= 0 else a - 1) for p in par]
    witness = sum(empty_cap[i] for i, p in enumerate(par) if p >= 0)
    selected = sum(sizes[p] - 1 for p, _ in pairs)
    capacity = (
        witness + selected + sum(n * e for n, e in zip(v, empty_cap)) + 2 * (a - 1)
    )
    demand = r + 1 + b + mu
    check(capacity >= demand, "one-unit actual-place allowance")
    f = [Fraction(1), Fraction(1), Fraction(3, bp)]
    F = sum(f)
    weight = 1 - f[-1]
    unhit = weight * vacancy + 2
    generous = (bp + 2) * c
    E = 2 * z + b + bp + b + generous
    ordinary = (b + bp + 2) * F + delta * unhit
    # For any h' >= delta, the reverse RHS minus the source contribution is
    # at least (beta+2)F + delta(F-1); all exceptional witnesses may be ignored.
    reverse = (b + bp + 2) * F + delta * (F - 1)
    raw = (bp * s + 1) * F - c
    check(min(ordinary, reverse, raw) >= E, "root allowances with witness savings")
    signed = support_bound(
        r, 0, b, bp, par, sizes, {i for i, p in enumerate(par) if p >= 0}
    )
    check(signed >= 0, "adaptive transfer test with all edges declared dominated")
    # Equation (D1) on the three paths, with enough full-parent sources.
    grid = transfer_weights(bp)
    component_costs = []
    for length in (13, 13, 3):
        row = (0,) * len(grid)
        for d in range(1, length + 1):
            row = full_costs(b, 0, bp, d, True, d == 1, row)
        minimum = min((r + 2) * f + below for f, below in zip(grid, reversed(row)))
        component_costs.append(Fraction(minimum, 2 * bp))
    check(
        component_costs == [Fraction(35662, 9), Fraction(35662, 9), 648],
        "Theorem 4 individual path costs",
    )
    wave = (a - bp) * (1 + Fraction(bp * (1 + c), a))
    check(wave <= mu <= c * (b + c), "reciprocal-degree interval")
    check(
        (
            capacity - demand,
            ordinary - E,
            reverse - E,
            raw - E,
            Fraction(signed, 2 * bp),
        )
        == (42970, 4162, Fraction(727, 6), Fraction(650215, 6), Fraction(4823, 9)),
        "Theorem 4 margins",
    )
    check(N == 42046 and max_column_degree == 3374, "Theorem 4 loads")
    return {
        "r": r,
        "g": 0,
        "b": b,
        "b_prime": bp,
        "a": a,
        "k": r + 1,
        "p": 0,
        "delta": delta,
        "c": c,
        "u": len(roots),
        "z": z,
        "h": h,
        "matching_edges": len(pairs),
        "J_size": nr,
        "adaptive_path_costs": [str(t) for t in component_costs],
        "capacity_s": s,
        "x": x,
        "path_edge_counts": [13, 13, 3],
        "clique_size_counts": dict(Counter(groups)),
        "marked_per_edge": amount,
        "marked_total": mu,
        "net_hits": N,
        "extra_parent_vacancies": vacancy,
        "extra_child_vacancies": vacancy + 1,
        "max_representative_column_degree": max_column_degree,
        "unit_charge_capacity_minus_demand": capacity - demand,
        "unit_charge_capacity": capacity,
        "unit_charge_demand": demand,
        "reciprocal_lower": str(wave),
        "reciprocal_upper": c * (b + c),
        "root_J_margin_after_blanket_saving": str(ordinary - E),
        "reverse_margin_after_blanket_saving": str(reverse - E),
        "raw_root_margin_after_blanket_saving": str(raw - E),
        "adaptive_gap_with_all_edges_dominated": str(Fraction(signed, 2 * bp)),
        "scope": "One independent transversal and scalar receiving capacities.",
    }


def local_checks():
    # Proposition 3.1: the two selective root costs, including zero overcharged recipients.
    count = 0
    for b in range(1, 28):
        for g in range(b + 1):
            for m in range(2, b + g + 1):
                sav = b + g + 1 - m
                cap = b - g - 1 + m
                for j in range(1, m):
                    t = m - j
                    a_cost = 2 * b + 2 * t - j * sav
                    zero = 2 * (t - 1) - j * sav
                    positive = 2 * (t - 1) + j * (2 * cap - 2 * b) - sav
                    goal = 4 * m - 5 - 2 * g
                    check(
                        min(a_cost, zero) <= goal and min(a_cost, positive) <= goal,
                        "selective costs",
                    )
                    count += 1
    for level in range(1, 50):
        for d in range(level + 1):
            rho = Fraction(d, level)
            check(-rho * (level - d) + (1 - rho) * d == 0, "weighted cancellation")
            if 2 * d <= level:
                check(2 * rho <= 1, "internal transfer coefficient")
                for budget in (4, 19):
                    for o in (0, budget - 1, budget, budget + 1, 3 * budget):
                        check(
                            min(o, budget) - (1 - rho) * o <= rho * budget, "root cap"
                        )
    # Independently count small shapes by adding labelled vertices after roots.
    for c in range(1, 6):
        keys = set()
        for u in range(1, c + 1):
            for tail in product(*(range(i) for i in range(u, c + u))):
                if not set(range(u)).issubset(tail):
                    continue
                parent = (-1,) * u + tail

                def shape(v):
                    return (
                        "("
                        + "".join(
                            sorted(shape(w) for w, p in enumerate(parent) if p == v)
                        )
                        + ")"
                    )

                keys.add("".join(sorted(shape(v) for v in range(u))))
        expected = {
            "".join(sorted(code(t) for t in f)) for f in multisets(c, 1, None, True)
        }
        check(keys == expected, "independent forest inventory")
    return count


def matching_checks():
    """Lemma 5.2: check (A) on every matching of the small forests."""
    cases = forests = 0
    branches = Counter()
    for c in range(1, 7):
        for forest in multisets(c, 1, None, True):
            par, size = forest_data(forest)
            roots = [i for i, p in enumerate(par) if p < 0]
            edges = [i for i, p in enumerate(par) if p >= 0]
            best = 0
            for h in range(c + 1):
                for subset in combinations(edges, h):
                    if len(set(subset) | {par[i] for i in subset}) != 2 * h:
                        continue
                    best = max(h, best)
                    root_pairs = sum(par[par[i]] < 0 for i in subset)
                    check(
                        c - root_pairs <= 2 * (c - h), "full classes outside root pairs"
                    )
                    for threshold in range(c + 1):
                        big = [v for v in subset if size[par[v]] - 1 > threshold]
                        kr = sum(par[par[v]] < 0 for v in big)
                        kf = len(big) - kr
                        k = sum(size[v] - 1 > threshold for v in roots)
                        c0 = sum(size[v] - 1 for v in roots if size[v] - 1 <= threshold)
                        check(
                            kr <= k
                            and kf <= c - h
                            and 2 * kf + kr + k * threshold + c0 <= c,
                            "matching with component mass",
                        )
                        if kr:
                            check(kr * threshold <= 2 * (c - h), "large root pair gap")
                            branches["large_root"] += 1
                        elif kf:
                            check(
                                threshold <= c - root_pairs and 2 * kf + threshold <= c,
                                "deepest vertex gap",
                            )
                            branches["only_large_full"] += 1
                        else:
                            branches["no_large_edge"] += 1
                        cases += 1
            check(best == matching(forest), "matching recurrence")
            forests += 1
    return {
        "forests": forests,
        "matching_threshold_cases": cases,
        "branches": dict(branches),
    }


def arithmetic_checks():
    half = Fraction(1, 2)
    # Check exact coefficients of the full-class mixtures and the weighted short-side identity.
    identities = 0
    for g in range(4):
        for bp in range(3 * g + 3, 3 * g + 9):
            for d in range(bp + g + 1):
                for alpha in (Fraction(0), half, Fraction(d, bp + g), Fraction(1)):
                    for s in (3, 8):
                        for l in (1, s):
                            i, o = 3, 7
                            first = -2 * g * s - (bp - g - d) * l + o
                            weak = -(bp + g - d) * l + o
                            second = 1 - g * s + d * l - i
                            transfer = -(1 - alpha) * i + alpha * o
                            check(
                                alpha * first + (1 - alpha) * second
                                == 1
                                - alpha
                                - (1 + alpha) * g * s
                                + (d - alpha * (bp - g)) * l
                                + transfer,
                                "strong mixture",
                            )
                            check(
                                alpha * weak + (1 - alpha) * second
                                == 1
                                - alpha
                                - (1 - alpha) * g * s
                                + (d - alpha * (bp + g)) * l
                                + transfer,
                                "weak mixture",
                            )
                            identities += 2
                            F = 1 + alpha
                            h = 2 * g + 4
                            z = 4
                            p = l - 1
                            U = z * s - 1 - p - (s - 1) * F
                            check(
                                (h - 2 * g) * U - h * s * (z - F)
                                == -2 * g * U + h * (F - 1 - p),
                                "reverse count",
                            )
                            identities += 1
    zero_based = [0, 4]
    at_least(zero_based, 0, 1)
    check(zero_based[1] < zero_based[0], "impossible zero slope on [0, 4]")
    for coef in range(-9, 10):
        for rhs in range(-20, 21):
            span = [1, 25]
            at_least(span, coef, rhs)
            check(
                list(range(span[0], span[1] + 1))
                == [n for n in range(1, 26) if coef * n >= rhs],
                "signed integer interval",
            )
    # Coefficients after translating g=16+t in the two tail comparisons.
    # Both polynomials have nonnegative coefficients on t >= 0.
    for g in (16, 17, 28):
        t = g - 16
        check(
            9 * g * (g - 3) - 4 * (22 * g + 24) == 9 * t * t + 173 * t + 368,
            "tail at one sixth",
        )
        check(
            2 * g + 3 * g * g - 2 * (22 * g + 24) == 3 * t * t + 54 * t + 48,
            "matching at one sixth",
        )
    for g in range(12):
        check(3 * g * g - 17 * g - 16 < 4 * 18 * (g + 1), "quadratic bridge below 12")
    check(17 * 17 + 4 * 3 * 16 == 481 and 4 * 3 * 4 == 48, "quadratic discriminant")
    check(22 * 22 >= 481 and 1 + Fraction(17 + 22, 6) <= 8, "epsilon intercept")
    check(
        Fraction(21, 20)
        < Fraction(19, 18)
        < Fraction(11, 10)
        < Fraction(10, 9)
        < Fraction(7, 6),
        "threshold order",
    )
    check(
        Fraction(134, 220) < 1 and 2 * 43 * 3 + (177 - 43 - 1) == 391,
        "matched pairs in the reverse count",
    )
    # Section 6: two star edges and two pair edges, each at its parent cap.
    b, bp, a, x = 7, 5, 7, 7
    masses = (2, 1, 1)
    c = sum(masses)
    outgoing = [mass * (b + mass) for mass in masses]
    selected = sum(ceil_div(o, b + mass) for o, mass in zip(outgoing, masses))
    needed = (a - bp) * x + c + 2
    unhit = sum(outgoing) - selected - needed
    omitted = sum(Fraction(mass, bp) for mass in masses)
    allowance = 2 * c + (b + bp + 2) * omitted + unhit
    demand = 2 * a + b + bp + b
    check(
        sum(outgoing) == 34 and selected == 4 and needed == 20 and unhit == 10
        and omitted == Fraction(4, 5) and allowance == Fraction(146, 5) < demand == 33,
        "degree 13 fractional root bound",
    )
    # Worked example in Lemma 7.2. Two even-order components must fit six matches.
    for left, right, expected in [(1, 9, -4), (3, 7, -57), (5, 5, -72)]:
        costs = [
            a + b
            for i, a in worst_tree(1, 8, 8, 3, left + 1, False)
            for j, b in worst_tree(1, 8, 8, 3, right + 1, False)
            if i + j == 6
        ]
        check(max(costs) == expected, "equation (B) at degree 18")
    # Lemma 8.2: six guaranteed pairs among seven at degree 21.
    pair_gain = Fraction(19, 7) + 8 - max(0, 10 - 7 + 2)
    check(
        pair_gain == Fraction(40, 7) and 8 + 6 * pair_gain > 4 * 8,
        "degree 21 short-capacity comparison",
    )
    return identities


def polynomial_checks():
    """Table 3: nonnegative Newton coefficients on whole integer orthants."""

    def certify(label, degrees, fn):
        # The expressions below have the displayed coordinatewise degree bounds.
        # Newton expansion uses products of binomial(n,j), nonnegative for n>=0.
        grid = product(*(range(degree + 1) for degree in degrees))
        coefficients = []
        for orders in grid:
            coefficient = 0
            for point in product(*(range(order + 1) for order in orders)):
                factor = (-1) ** (sum(orders) - sum(point))
                for order, index in zip(orders, point):
                    factor *= comb(order, index)
                coefficient += factor * fn(*point)
            check(coefficient >= 0, label)
            coefficients.append(str(coefficient))
        return coefficients

    out = {}
    out["terminal_tail_root_count"] = certify(
        "q+j <= g", (1,), lambda t: 9 * (12 + t) - 96
    )
    out["tail_quadratic_saving"] = certify(
        "small parents under square root",
        (2,),
        lambda g: 4 * g + 6 * g * g - 3 * g * (g - 3),
    )
    out["signed_half_threshold"] = certify(
        "P1 at half mass", (1, 1), lambda g, v: 2 * (1 + v) + 6 * g + 7
    )
    out["signed_sixth_threshold"] = certify(
        "P1 at sixth mass", (1,), lambda v: 7 * (1 + v) + 1
    )
    out["sixth_tail_root_count"] = certify(
        "one-sixth tail comparison",
        (2,),
        lambda t: 9 * (16 + t) * (13 + t) - 4 * (22 * (16 + t) + 24),
    )
    out["sixth_matching_count"] = certify(
        "one-sixth matching comparison",
        (2,),
        lambda t: 2 * (16 + t) + 3 * (16 + t) ** 2 - 2 * (22 * (16 + t) + 24),
    )
    out["universal_cost_gap"] = certify(
        "universal deletion cost gap",
        (1, 1),
        lambda g, q: 6 - 2 * g + (2 + q) + 2 * g * (2 + q),
    )
    out["large_tree_Hall_margin_twice"] = certify(
        "large-tree Hall margin", (1, 1), lambda extra, light: 4 * extra + light
    )
    out["two_large_components"] = certify(
        "two large components give 2g", (1, 1), lambda g, v: 1 + v + 2 * g + 2
    )
    for rem in range(4):
        certify(
            "integer tail rounding",
            (1,),
            lambda t: (
                (4 * (3 + t) + rem) - 2 * (3 + t) + 2 - Fraction(4 * (3 + t) + rem, 2)
            ),
        )
    return out


def color_thresholds():
    """Table 1: integer thresholds, including the least surplus satisfying the quadratic."""
    table = {}
    for r in (7, 10, 18, 21, 31, 100, 400, 10000, 1000000):
        if r <= 7:
            previous = r + 1
        elif r <= 30:
            previous = r + 1 + ceil_div(r - 1, 7)
        else:
            previous = ceil_div(7 * r, 6)
        disc = 48 * r + 481
        root = isqrt(disc)
        g = ceil_div(17 + root + int(root * root < disc), 6)

        def residual(surplus):
            return 3 * surplus * surplus - 17 * surplus - 16 - 4 * r

        check(residual(g - 1) < 0 <= residual(g), "least radical threshold")
        table[r] = {
            "KK13": previous,
            "zero_intercept": ceil_div(19 * r, 18),
            "unit_intercept": 1 + ceil_div(21 * r, 20),
            "radical": r + 1 + g,
        }
    return table


def main():
    source = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    count = sum(isinstance(node, ast.Assert) for node in ast.walk(source))
    check(count == 0, "optimization-sensitive assertions")
    floats = sum(
        isinstance(node, ast.Constant) and isinstance(node.value, float)
        for node in ast.walk(source)
    )
    divisions = sum(isinstance(node, ast.Div) for node in ast.walk(source))
    check(floats == 0, "floating-point literal")
    check(divisions == 0, "true-division operator")
    arithmetic = arithmetic_checks()
    local = local_checks()
    match = matching_checks()
    bridge = {}
    for g in range(1, 16):
        rmax = max(18 * (g + 1), 20 * g)
        last = bridge_row(g, rmax)
        check(len(last) == ({1: 148, 2: 8}.get(g, 0)), "final bridge inventory")
        bridge[g] = {
            "degree_upper_bound": rmax,
            "last_tuples": len(last),
            "last_tuples_by_degree": dict(Counter(row[0] for row in last)),
        }
    finite = {degree: finite_degree(degree, 0) for degree in range(1, 22)}
    check(
        set(finite[11]) == {"5/4", "5/5", "6/4", "7/3"}
        and set(finite[12]) == {"5/5", "6/4", "6/5", "7/4", "8/3"},
        "low-reachability pair inventory",
    )
    totals = Counter(surviving_support_x_visits=0)
    for row in finite.values():
        for entry in row.values():
            totals.update(entry)
    pair_count = sum(len(row) for row in finite.values())
    check(pair_count == 147, "Theorem 3 pair inventory")
    for label, expected in [
        ("shapes", 84009),
        ("singleton_Hall", 1363),
        ("initial_x_interval_shapes", 253),
        ("short_capacity_shapes", 1428),
        ("static_shapes", 79345),
        ("surviving_shapes", 1620),
        ("remaining_supports", 5138),
        ("short_capacity_supports", 2402),
        ("surviving_supports", 2736),
        ("support_x_visits", 3790),
        ("ordinary_recurrence_exclusions", 3774),
        ("short_empty_recurrence_exclusions", 16),
        ("surviving_support_x_visits", 0),
    ]:
        check(totals[label] == expected, "Theorem 3 inventory: " + label)
    model = zero_surplus_model()
    result = {
        "status": "PASS",
        "arithmetic": "integers and fractions.Fraction",
        "ast_assert_nodes": count,
        "float_literals": floats,
        "ast_div_nodes": divisions,
        "universal_deletion_cost_cases": local,
        "mixture_and_reverse_identity_checks": arithmetic,
        "matching_checks": match,
        "analytic_Newton_coefficients": polynomial_checks(),
        "positive_surplus_bridge": bridge,
        "color_threshold_comparison": color_thresholds(),
        "finite_degrees_at_g_zero": finite,
        "finite_totals": dict(totals),
        "finite_low_pairs": pair_count,
        "finite_survivors": totals["surviving_support_x_visits"],
        "zero_surplus_model": model,
        "all_orders": {
            "zero_intercept": "k >= 19*r/18",
            "unit_intercept": "k >= 21*r/20+1",
            "sublinear": "3*g*(g-3) >= 4*(r+2*g+4), g=k-r-1 >= 0",
            "exact_degree_interval": [1, 21],
            "limiting_coefficient": "1",
            "general_bounded_additive_gap": "open here",
        },
        "scope": "Finite certificates are exhaustively computed. Exchanges and infinite ranges have analytic proofs.",
    }
    target = (
        Path(__file__)
        .resolve()
        .parent.parent.joinpath("verification", "all_delta_verification.json")
    )
    target.parent.mkdir(parents=True, exist_ok=True)
    payload = (
        json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    ).encode("utf-8")
    tmp_path = None
    try:
        with NamedTemporaryFile(
            dir=target.parent, prefix=".all_delta_", delete=False
        ) as stream:
            tmp_path = Path(stream.name)
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, target)
    finally:
        if tmp_path is not None and tmp_path.exists():
            tmp_path.unlink()
    print("PASS: 147 low pairs, 84009 forest shapes, zero finite survivors.")


if __name__ == "__main__":
    main()
