"""Second program for the paper "Associative graph products: all open cases of Nowakowski and Rall except Vizing's conjecture".

Python 3.8 or later, no other packages. Run it with

    python3 second_check.py

The last line has to be CONFIRMED. The program shares no code with verify.py and works in another way. Graphs are
dictionaries with named vertices, the parameters are found by search trees, and the constructions in the proofs are carried
out on many graphs, step by step.

  Part 1  the entries that are true and Vizing's conjecture, for all pairs of graphs with 2, 3 or 4 vertices, and psi for the
          equivalence product, for all pairs of graphs with 2 to 5 vertices
  Part 2  Section 2: thin sets, the exchanges, and the bounds for the adomatic number of products
  Part 3  Section 3: covers of a grid by row sets and column sets
  Part 4  Section 4: chi(G)^2 <= |V(G)| chi_f(G), with exact fractional chromatic numbers
  Part 5  Section 6: the counterexample for psi and the equivalence product
  Part 6  Section 8: the three kinds of indices, the pairs and the sets behind (G1) to (H3)
  Part 7  Section 9: the printed tables of dominators, the private neighbors and the lists of killed elements
  Part 8  Section 10: the small counterexamples
"""
import random
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations

random.seed(20261224)


def check(condition, *what):
    if not condition:
        print('ERROR:', *what)
        sys.exit(1)


# ------------------------------------------------------------ graphs: {vertex: set of neighbors}

def make(vertices, edges):
    g = {v: set() for v in vertices}
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    return g


def complement(g):
    return {v: set(g) - g[v] - {v} for v in g}


def closed(g):
    return {v: g[v] | {v} for v in g}


def relation(g, a, b):
    """The three relations of the paper: '=' equal, '~' adjacent, 'T' neither of them."""
    return '=' if a == b else '~' if b in g[a] else 'T'


RULES = {                                               # Table 1 of the paper, for two different vertices
    'direct': lambda r, s: r == '~' and s == '~',
    'Cartesian': lambda r, s: (r == '~' and s == '=') or (r == '=' and s == '~'),
    'strong': lambda r, s: r != 'T' and s != 'T',
    'lexicographic': lambda r, s: r == '~' or (r == '=' and s == '~'),
    'symmetric difference': lambda r, s: (r == '~') != (s == '~'),
    'equivalence': lambda r, s: (r != 'T' and s != 'T') or (r == 'T' and s == 'T'),
    'disjunction': lambda r, s: r == '~' or s == '~',
    'co-Cartesian': lambda r, s: not ((r == '=' and s == 'T') or (r == 'T' and s == '=')),
    'co-direct': lambda r, s: not (r == 'T' and s == 'T')}


def product(g, h, kind):
    rule, vertices = RULES[kind], [(a, x) for a in g for x in h]
    return {(a, x): {(b, y) for b, y in vertices if (a, x) != (b, y) and rule(relation(g, a, b), relation(h, x, y))}
            for a, x in vertices}


def graphs_up_to(n):
    """All graphs with 2 to n vertices up to isomorphism. Every graph comes from a smaller one by adding a vertex."""
    layer, result = [make([0], [])], []
    for m in range(1, n):
        seen, new = set(), []
        for g in layer:
            for size in range(m + 1):
                for nb in combinations(range(m), size):
                    edges = [(a, b) for a in g for b in g[a] if a < b] + [(a, m) for a in nb]
                    name = min(tuple(sorted(tuple(sorted((q[a], q[b]))) for a, b in edges)) for q in permutations(range(m + 1)))
                    if name not in seen:
                        seen.add(name)
                        new.append(make(range(m + 1), edges))
        layer = new
        result += new
    return result


def random_graph(n, p):
    return make(range(n), [e for e in combinations(range(n), 2) if random.random() < p])


# ------------------------------------------------------------ search trees, with bit masks for the closed neighborhoods

def masks(g):
    place = {v: i for i, v in enumerate(g)}
    return [sum(1 << place[w] for w in g[v] | {v}) for v in g]


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def gamma(g):
    nb = masks(g)

    def possible(left, open_):
        if not open_:
            return True
        return left > 0 and any(possible(left - 1, open_ & ~nb[u]) for u in bits(nb[next(bits(open_))]))
    k = 1
    while not possible(k, (1 << len(nb)) - 1):
        k += 1
    return k


def independent_domination(g):
    """Every next vertex is chosen among the undominated ones. So the set stays independent."""
    nb = masks(g)

    def possible(left, open_):
        if not open_:
            return True
        return left > 0 and any(possible(left - 1, open_ & ~nb[u]) for u in bits(nb[next(bits(open_))] & open_))
    k = 1
    while not possible(k, (1 << len(nb)) - 1):
        k += 1
    return k


def irredundant(nb, s):
    once = twice = 0
    for v in bits(s):
        twice |= once & nb[v]
        once |= nb[v]
    return all(nb[v] & ~twice for v in bits(s))


def upper_domination(g, enough=None):
    """The largest minimal dominating set, or the number "enough" if there is one with at least so many vertices."""
    nb, best = masks(g), 0

    def go(s, open_, banned):
        nonlocal best
        if enough and best >= enough:
            return
        if not open_:
            best = max(best, bin(s).count('1'))
            return
        v = min(bits(open_), key=lambda w: bin(nb[w] & ~banned).count('1'))
        for u in bits(nb[v] & ~banned):
            if irredundant(nb, s | 1 << u):
                go(s | 1 << u, open_ & ~nb[u], banned)
            banned |= 1 << u
    go(0, (1 << len(nb)) - 1, 0)
    return best


def large_irredundant(g, k):
    """True if there is an irredundant set with k vertices."""
    nb = masks(g)

    def go(s, size, candidates):
        if size == k:
            return True
        for i, v in enumerate(candidates):
            if size + len(candidates) - i < k:
                return False
            t = s | 1 << v
            if go(t, size + 1, [u for u in candidates[i + 1:] if irredundant(nb, t | 1 << u)]):
                return True
        return False
    return go(0, 0, list(range(len(nb))))


def small_maximal_irredundant(g, k):
    """True if there is a maximal irredundant set with fewer than k vertices. Uses Lemma 9.1 to test whether a set is maximal."""
    nb = masks(g)
    n = len(nb)

    def maximal(s):
        dominated = twice = 0
        for v in bits(s):
            twice |= dominated & nb[v]
            dominated |= nb[v]
        private = [nb[d] & ~twice for d in bits(s)]
        return all(s >> v & 1 or not nb[v] & ~dominated or any(not p & ~nb[v] for p in private) for v in range(n))

    def go(s, size, first):
        if size < k and maximal(s):
            return True
        return size + 1 < k and any(irredundant(nb, s | 1 << v) and go(s | 1 << v, size + 1, v + 1) for v in range(first, n))
    return go(0, 0, 0)


def lower_irredundance(g):
    k = 1
    while not small_maximal_irredundant(g, k + 1):
        k += 1
    return k


def upper_irredundance(g):
    k = 1
    while large_irredundant(g, k + 1):
        k += 1
    return k


def colorable(g, k):
    color = {}

    def go():
        if len(color) == len(g):
            return True
        used = max(color.values(), default=0)
        v = max((v for v in g if v not in color), key=lambda v: (len({color[w] for w in g[v] if w in color}), len(g[v])))
        taken = {color[w] for w in g[v] if w in color}
        for c in range(1, min(used + 1, k) + 1):
            if c not in taken:
                color[v] = c
                if go():
                    return True
                del color[v]
        return False
    return go()


def chromatic(g):
    k = 1
    while not colorable(g, k):
        k += 1
    return k


def joined(g, a, b):
    return any(w in b for v in a for w in g[v])


def is_family(g, sets):
    """Disjoint nonempty independent sets, every two of them joined by an edge. Then psi is at least their number (Lemma 5.1)."""
    return all(sets) and sum(map(len, sets)) == len(set().union(*sets)) and not any(joined(g, a, a) for a in sets) and \
        all(joined(g, a, b) for a, b in combinations(sets, 2))


def best_complete_coloring(g):
    """All partitions into independent sets, one vertex after the other. Only for small graphs."""
    vertices, best = list(g), []

    def go(i, sets):
        nonlocal best
        if i == len(vertices):
            if len(sets) > len(best) and is_family(g, sets):
                best = [set(s) for s in sets]
            return
        v = vertices[i]
        for s in sets:
            if not s & g[v]:
                s.add(v)
                go(i + 1, sets)
                s.remove(v)
        go(i + 1, sets + [{v}])
    go(0, [])
    return best


def dominating_sets(g):
    nb = closed(g)
    return [frozenset(s) for k in range(1, len(g) + 1) for s in combinations(g, k) if all(nb[v] & set(s) for v in g)]


def best_decomposition(g):
    """A partition of V(g) into indivisible dominating sets with as few classes as possible."""
    dom = dominating_sets(g)
    known = set(dom)
    good = [s for s in dom if not any(t < s and s - t in known for t in dom)]

    def cover(rest, k):
        if not rest:
            return []
        if k:
            v = min(rest)
            for s in good:
                if v in s and s <= rest:
                    more = cover(rest - s, k - 1)
                    if more is not None:
                        return [s] + more
        return None
    k = 1
    while cover(frozenset(g), k) is None:
        k += 1
    return cover(frozenset(g), k)


# ------------------------------------------------------------ part 1

def rows_and_columns(g, h, cg, ch):
    """The two families in the proof of Theorem 5.2, for complete colorings cg and ch."""
    families = [[], []]
    for a in map(list, cg):
        for x in map(list, ch):
            if len(a) <= len(x):
                families[0] += [{(a[u], x[(u + l) % len(x)]) for u in range(len(a))} for l in range(len(x))]
            if len(x) <= len(a):
                families[1] += [{(a[(u + l) % len(a)], x[u]) for u in range(len(x))} for l in range(len(a))]
    return families


def random_family(g, wanted, tries):
    """Like in Lemma 5.1: the vertices come in random order, and a vertex with a neighbor in every present set starts a new set."""
    vertices = list(g)
    for _ in range(tries):
        random.shuffle(vertices)
        sets = []
        for v in vertices:
            free = [s for s in sets if not s & g[v]]
            if free:
                random.choice(free).add(v)
            else:
                sets.append({v})
        if len(sets) >= wanted:
            return sets
    return None


def merge_rows(g, h, p, cg, ch, wanted, tries):
    """For the equivalence product: start with the independent sets {a} x X_j and A_i x {x} and merge sets that are not joined."""
    for t in range(tries):
        if t % 2:
            sets = [{(a, x) for x in c} for a in g for c in ch]
        else:
            sets = [{(a, x) for a in c} for x in h for c in cg]
        while len(sets) >= wanted:
            loose = [(i, j) for i, j in combinations(range(len(sets)), 2) if not joined(p, sets[i], sets[j])]
            if not loose:
                return sets
            i, j = random.choice(loose)
            sets[i] = sets[i] | sets.pop(j)
    return None


def part1(largest):
    small = graphs_up_to(largest)
    check(len(small) == {3: 6, 4: 17}[largest], 'number of graphs')
    data = []
    for g in small:
        data.append({'g': g, 'ir': lower_irredundance(g), 'IR': upper_irredundance(g), 'i': independent_domination(g), 'gamma': gamma(g),
                     'Gamma': upper_domination(g), 'chi': chromatic(g), 'psi': best_complete_coloring(g)})
    pairs = 0
    for i, u in enumerate(data):
        for v in data[i:]:
            g, h, pairs = u['g'], v['g'], pairs + 1

            def bound(p):
                return u[p] * v[p]
            cart, direct = product(g, h, 'Cartesian'), product(g, h, 'direct')
            dis, cod, coc = product(g, h, 'disjunction'), product(g, h, 'co-direct'), product(g, h, 'co-Cartesian')
            check(not small_maximal_irredundant(cart, bound('ir')), 'ir, Cartesian', g, h)
            check(independent_domination(direct) >= bound('i'), 'i, direct', g, h)
            check(gamma(cart) >= bound('gamma'), 'gamma, Cartesian', g, h)
            check(upper_domination(direct, bound('Gamma')) >= bound('Gamma'), 'Gamma, direct', g, h)
            check(upper_domination(cart, bound('Gamma')) >= bound('Gamma'), 'Gamma, Cartesian', g, h)
            check(not large_irredundant(dis, bound('IR') + 1), 'IR, disjunction', g, h)
            full = u['IR'] == 1 or v['IR'] == 1
            check(not large_irredundant(cod, 2 if full else u['IR'] + v['IR'] + 1), 'IR, co-direct, Theorem 7.1', g, h)
            check(not colorable(coc, bound('chi') - 1), 'chi, co-Cartesian', g, h)
            check(not colorable(cod, bound('chi') - 1), 'chi, co-direct', g, h)
            wanted = len(u['psi']) * len(v['psi'])
            families = rows_and_columns(g, h, u['psi'], v['psi'])
            check(all(is_family(cod, f) for f in families if f) and max(map(len, families)) >= wanted, 'psi, co-direct', g, h)
    print('Part 1: all %d pairs of graphs with 2 to %d vertices:' % (pairs, largest))
    print('        ir (Cartesian), i (direct), gamma (Cartesian), Gamma (direct, Cartesian), IR (disjunction, co-direct),')
    print('        chi (co-Cartesian, co-direct) and psi (co-direct): no violation')
    a, b = ['a1', 'a2', 'a3'], ['b1', 'b2', 'b3']       # the example after Theorem 7.1
    g = make(a + b, list(combinations(a, 2)) + list(combinations(b, 2)) + [('a1', 'b1'), ('a2', 'b2')])
    p = product(g, g, 'co-direct')
    nb, d = closed(p), {('a1', 'a3'), ('a2', 'a3'), ('a3', 'a1'), ('a3', 'a2')}
    check(all(nb[v[0].replace('a', 'b'), v[1].replace('a', 'b')] & d == {v} for v in d), 'private neighbors in the example for Theorem 7.1')
    check(upper_irredundance(g) == 2 and not large_irredundant(p, 5), 'IR in the example for Theorem 7.1')


def equivalence_product(largest):
    """The inequality psi(G == H) >= psi(G) psi(H) is false, see part 5, but not for small graphs: a complete coloring is found for every pair."""
    data = [(g, best_complete_coloring(g)) for g in graphs_up_to(largest)]
    pairs = 0
    for i, (g, cg) in enumerate(data):
        for h, ch in data[i:]:
            p, wanted, pairs = product(g, h, 'equivalence'), len(cg) * len(ch), pairs + 1
            found = random_family(p, wanted, 100) or merge_rows(g, h, p, cg, ch, wanted, 5000)
            check(found is not None and len(found) >= wanted and is_family(p, found), 'psi, equivalence: nothing found', g, h)
    print('        psi (equivalence): the inequality is false, but there is no violation for the %d pairs of graphs with 2 to %d vertices' % (pairs, largest))


# ------------------------------------------------------------ part 2

def common_closed(nb, centers):
    return set.intersection(*[set(nb[z]) for z in centers])


def exchanges(g, centers):
    """The proof of Theorem 2.2: thin sets from the centers, then unions and moves until all classes are dominating."""
    nb = closed(g)
    common = sorted(common_closed(nb, centers), key=str)
    check(len(common) <= len(centers), 'too many common closed neighbors')
    classes = [[z, set()] for z in centers]             # a class and a vertex z such that N[z] has at most one element of the class
    for v in g:
        if v in common:
            classes[common.index(v)][1].add(v)
        else:
            random.choice([c for c in classes if v not in nb[c[0]]])[1].add(v)
    classes = [c for c in classes if c[1]]
    while True:
        check(all(len(s & nb[z]) <= 1 for z, s in classes), 'a class that is not thin')
        hole = next(((c, v) for c in classes for v in g if not c[1] & nb[v]), None)
        if hole is None:
            break
        c, v = hole
        e = next(d for d in classes if v in d[1])
        if e[1] & g[v]:
            e[1].remove(v)
            c[1].add(v)
        else:
            c[1] |= e[1]
            classes.remove(e)
        c[0] = v
    check(sum(len(s) for _, s in classes) == len(g) and all(s & nb[v] for _, s in classes for v in g), 'not a partition into dominating sets')
    check(all(len(s & nb[z]) == 1 for z, s in classes), 'a class that is not shown to be indivisible')
    return len(classes)


def pair_of_vertices(nb, a):
    """Lemma 2.4 for an indivisible dominating set a."""
    for v in nb:
        for w in nb:
            if len(a & nb[v] & nb[w]) == 1:
                return [v, w]
    check(False, 'Lemma 2.4')


def adomatic_products(g, h, dg, dh):
    m, n = len(dg), len(dh)
    ng, nh = closed(g), closed(h)
    check((m == 1) == any(not g[v] for v in g) and (n == 1) == any(not h[v] for v in h), 'Lemma 2.1')
    result = []
    a, b, x, y = *random.sample(list(g), 2), *random.sample(list(h), 2)
    k = exchanges(product(g, h, 'Cartesian'), [(a, x), (b, y)])
    check(k == (1 if m == n == 1 else 2), 'Cartesian product, Corollary 2.3(c)')
    for kind in ('direct', 'strong'):
        p = product(g, h, kind)
        lonely = [v for v in p if not p[v]]
        if lonely:
            check(m == 1 or n == 1, 'isolated vertex')
            result.append(1)
            continue
        if m == 1 or n == 1:                            # strong product, one factor has an isolated vertex, the other one does not
            check(kind == 'strong', 'direct product with an isolated vertex in a factor')
            if m == 1:
                c = next(v for v in g if not g[v])
                centers = [(c, x), (next(v for v in g if v != c), x)]
            else:
                c = next(v for v in h if not h[v])
                centers = [(a, c), (a, next(v for v in h if v != c))]
        else:
            first = [v for s in dg for v in pair_of_vertices(ng, s)]
            second = [v for s in dh for v in pair_of_vertices(nh, s)]
            check(len(common_closed(ng, first)) <= m and len(common_closed(nh, second)) <= n, 'the two lists of vertices')
            centers = [(first[j % (2 * m)], second[j % (2 * n)]) for j in range(m * n)]
            if kind == 'direct':                        # the bound 3 ad(G)
                s = set(first) | common_closed(ng, first)
                check(2 <= len(s) <= 3 * m, 'the set S')
                check(exchanges(p, [(c, x) for c in s]) <= 3 * m, 'direct product, inequality (2.1)')
        k = exchanges(p, centers)
        check(k <= m * n, 'Theorem 2.5')
        result.append(k)
    return result


def part2(largest, rounds):
    small = graphs_up_to(largest)
    parts = [best_decomposition(g) for g in small]
    for g, d in zip(small, parts):
        check(len(d) <= gamma(complement(g)), 'Corollary 2.3(b)', g)
    count = 0
    for i in range(len(small)):
        for j in range(i, len(small)):
            adomatic_products(small[i], small[j], parts[i], parts[j])
            count += 1
    for _ in range(rounds):
        g, h = (random_graph(random.randint(3, 7), random.choice([0.4, 0.6, 0.8, 0.9])) for _ in 'gh')
        adomatic_products(g, h, best_decomposition(g), best_decomposition(h))
    print('Part 2: ad of the direct, the Cartesian and the strong product by the exchanges of Theorem 2.2:')
    print('        all %d pairs of graphs with 2 to %d vertices and %d random pairs with 3 to 7 vertices' % (count, largest, rounds))


# ------------------------------------------------------------ part 3

def cover_number(points, sets, limit):
    """The least number of sets that cover all points if it is at most limit, otherwise None."""
    def possible(left, k):
        if not left:
            return True
        return k > 0 and any(possible(left - s, k - 1) for s in sets if next(iter(left)) in s)
    return next((k for k in range(limit + 1) if possible(frozenset(points), k)), None)


def part3(rounds):
    tight = 0
    for _ in range(rounds):
        families = []
        for _ in range(2):
            points = range(random.randint(2, 4))
            family = {frozenset(random.sample(points, random.randint(1, len(points) - 1))) for _ in range(random.randint(2, 4))}
            family |= {frozenset([v]) for v in points if not any(v in s for s in family)}
            families.append((points, sorted(family, key=sorted)))
        (v, f), (w, q) = families
        sets = [frozenset((a, x) for x in s) for a in v for s in q] + [frozenset((a, x) for a in s) for x in w for s in f]
        bound = cover_number(v, f, 9) * cover_number(w, q, 9)
        grid = [(a, x) for a in v for x in w]
        check(cover_number(grid, sets, bound - 1) is None, 'Theorem 3.2', f, q)
        tight += cover_number(grid, sets, bound) is not None
    print('Part 3: covers of a grid for %d random pairs of families: never fewer than rho rho sets, exactly so many %d times' % (rounds, tight))


# ------------------------------------------------------------ part 4

def fractional_chromatic(g):
    """The largest total weight of a weighting, by the simplex method with fractions (Bland's rule)."""
    vertices, sets = list(g), []

    def grow(s, rest):
        if not any(not g[v] & s for v in g if v not in s):
            sets.append(set(s))
        for i, v in enumerate(rest):
            if not g[v] & s:
                grow(s | {v}, rest[i + 1:])
    grow(set(), vertices)
    n, m = len(vertices), len(sets)
    rows = [[Fraction(int(v in s)) for v in vertices] + [Fraction(int(i == j)) for j in range(m)] + [Fraction(1)] for i, s in enumerate(sets)]
    cost, basis = [Fraction(1)] * n + [Fraction(0)] * (m + 1), list(range(n, n + m))
    while True:
        c = next((j for j in range(n + m) if cost[j] > 0), None)
        if c is None:
            break
        r = min((i for i in range(m) if rows[i][c] > 0), key=lambda i: (rows[i][-1] / rows[i][c], basis[i]))
        rows[r] = [t / rows[r][c] for t in rows[r]]
        for i in range(m):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [s - f * t for s, t in zip(rows[i], rows[r])]
        f = cost[c]
        cost = [s - f * t for s, t in zip(cost, rows[r])]
        basis[r] = c
    weight = dict.fromkeys(vertices, Fraction(0))
    for i, j in enumerate(basis):
        if j < n:
            weight[vertices[j]] = rows[i][-1]
    check(all(w >= 0 for w in weight.values()) and all(sum(weight[v] for v in s) <= 1 for s in sets), 'not a weighting')
    check(sum(weight.values()) == -cost[-1], 'value of the linear program')
    return -cost[-1], weight, max(map(len, sets))


def coloring_of_the_proof(g, f):
    """The case beta <= 3 in the proof of Lemma 4.1: disjoint triples, then a largest matching M in the complement and the weights."""
    rest, triples = set(g), 0
    while True:
        triple = next((s for s in combinations(sorted(rest), 3) if not any(b in g[a] for a, b in combinations(s, 2))), None)
        if triple is None:
            break
        rest -= set(triple)
        triples += 1

    def matching(vertices):
        if not vertices:
            return []
        v = min(vertices)
        options = [matching(vertices - {v})] + [[(v, w)] + matching(vertices - {v, w}) for w in vertices - g[v] - {v}]
        return max(options, key=len)
    m = matching(frozenset(rest))
    u = rest - {v for pair in m for v in pair}
    check(all(b in g[a] for a, b in combinations(u, 2)), 'the vertices in U are pairwise adjacent')
    weight = {v: Fraction(1) for v in u}
    for a, b in m:
        if u <= g[a] or u <= g[b]:
            weight[a], weight[b] = (Fraction(1, 2), Fraction(0)) if u <= g[a] else (Fraction(0), Fraction(1, 2))
        else:
            check(len(u - g[a]) == 1 and u - g[a] == u - g[b], 'a pair of type (ii)')
            weight[a] = weight[b] = weight[min(u - g[a])] = Fraction(1, 2)
    check(all(weight[a] + weight[b] <= 1 for a, b in combinations(rest, 2) if b not in g[a]), 'the weights of the proof')
    check(sum(weight.values()) >= len(rest) - Fraction(3, 2) * len(m), 'the total weight in the proof')
    check(sum(weight.values()) <= f, 'the total weight against the fractional chromatic number')
    return triples + len(m) + len(u)


def part4(largest, rounds):
    values, equal, three = [], 0, 0
    graphs = graphs_up_to(largest) + [random_graph(random.randint(6, 9), random.choice([0.3, 0.5, 0.7, 0.8, 0.9])) for _ in range(rounds)]
    for g in graphs:
        n, c, (f, weight, beta) = len(g), chromatic(g), fractional_chromatic(g)
        check(Fraction(n, beta) <= f <= n, '(4.1)')
        check(c * c <= n * f, 'Lemma 4.1', g)
        equal += c * c == n * f
        if beta <= 3:
            check(c <= coloring_of_the_proof(g, f) <= Fraction(n + 2 * f, 3), 'inequality (4.2)', g)
            three += 1
        values.append((g, c, f, weight))
    for _ in range(rounds):
        (g, cg, fg, wg), (h, ch, fh, wh) = random.choice(values), random.choice(values)
        if len(g) * len(h) <= 24:                       # the weights in the proof of Theorem 4.2
            p = product(g, h, 'co-direct')
            s = set()
            for v in sorted(p, key=lambda _: random.random()):
                if not p[v] & s:
                    s.add(v)
            check(sum(wg[a] for a, _ in s) <= 1 and sum(wh[x] for _, x in s) <= 1, 'weight of an independent set')
            check(max(len(h) * fg, len(g) * fh) >= cg * ch, 'Theorem 4.2')
    print('Part 4: chi^2 <= n chi_f for %d graphs (all with 2 to %d vertices, %d random ones with 6 to 9), equality %d times;'
          % (len(graphs), largest, rounds, equal))
    print('        3 chi <= n + 2 chi_f for the %d of them without four pairwise nonadjacent vertices' % three)


# ------------------------------------------------------------ part 5

def of_kind(p, number):
    """The graph in Section 6 with number(type) vertices of every type, and its sets S and A."""
    a = [('a', i, e) for i in range(p) for e in (0, 1)]
    types = [()]
    for _ in range(p):
        types = [t + (e,) for t in types for e in (0, 1)]
    s = ['b0'] + [('b', t, r) for t in types for r in range(number(t))]
    edges = list(combinations(s, 2)) + [('b0', v) for v in a] + [(b, v) for b in s[1:] for v in a if b[1][v[1]] == v[2]]
    edges += [(u, v) for u, v in combinations(a, 2) if u[1] != v[1] and u[2] != v[2]]
    g = make(s + a, edges)
    colors = [{b} for b in s] + [{('a', i, 0), ('a', i, 1)} for i in range(p)]
    check(is_family(g, colors) and sum(map(len, colors)) == len(g), 'the complete coloring with s + p classes')
    half = {sum(b not in g[v] for b in s) for v in a}
    check(half == {(len(s) - 1) // 2}, 'every vertex in A is adjacent to half of S_0')
    return g, s, a


def light_sets(first, second, name):
    """Lemma 6.1 by a list of all independent sets of weight less than 1, and the count in the proof of Theorem 6.2."""
    (g, s, a), (h, t, x) = first, second
    p, q, k, l = len(a) // 2, len(x) // 2, len(s) // 2, len(t) // 2
    product_, core = product(g, h, 'equivalence'), {(b, y) for b in s for y in t}
    check(all(core - {v} <= product_[v] for v in core), 'the clique')
    light = [(v, z) for v in a for z in x]
    half = [(b, z) for b in s[1:] for z in x] + [(v, y) for v in a for y in t[1:]]
    full = [('b0', z) for z in x] + [(v, 'b0') for v in a]
    rest = len(light) + len(half) + len(full)
    check(rest == len(product_) - len(core) == 2 * len(s) * q + 2 * len(t) * p + 4 * p * q, 'the vertices outside the clique')
    missed = {u: frozenset(core - product_[u]) for u in light + half + full}
    least = [len(core), len(core)]                      # the least D(C) for one vertex and for more
    least[0] = min(map(len, missed.values()))
    count = 0

    def go(chosen, d, start):
        nonlocal count
        for i in range(start, len(light) + len(half)):
            u = light[i] if i < len(light) else half[i - len(light)]
            if not product_[u] & chosen:
                e = d & missed[u] if chosen else missed[u]
                count += 1
                if chosen:
                    least[1] = min(least[1], len(e))
                if i < len(light):                      # at most one vertex of weight 1/2, and it is chosen last
                    go(chosen | {u}, e, i + 1)
    go(set(), None, 0)
    many = min([k, l] + [m * n for m in numbers(s) for n in numbers(t)])
    check(least[0] >= min(len(s) * l, len(t) * k), 'Lemma 6.1(a)')
    check(least[1] >= many, 'Lemma 6.1(b)')
    weight = len(half) // 2 + len(full)
    check(weight == len(s) * q + len(t) * p + p + q, '(6.3)')
    if least[0] > rest:                                 # no class outside the clique has only one vertex
        most = len(core) + max(weight, (rest - least[1]) // 2)
        print('        %s: %d and %d vertices, %d sets, D(C) at least %d (one vertex) and %d (more), psi of the product at most %d, psi psi at least %d * %d = %d'
              % (name, len(g), len(h), count, least[0], least[1], most, len(s) + p, len(t) + q, (len(s) + p) * (len(t) + q)))
        return most < (len(s) + p) * (len(t) + q)
    return None


def numbers(s):
    """How often every type occurs."""
    return [sum(b[1] == t for b in s[1:]) for t in {b[1] for b in s[1:]}]


def part5():
    print('Part 5: Lemma 6.1 and Theorem 6.2 by lists of all independent sets of weight less than 1')
    small = 0
    for p, q, m, n in ((2, 2, 1, 1), (2, 2, 1, 2), (2, 2, 2, 2), (2, 3, 1, 1), (2, 3, 2, 1), (3, 2, 1, 2)):
        light_sets(of_kind(p, lambda _: m), of_kind(q, lambda _: n), '')
        small += 1
    first = of_kind(2, lambda t: 7 if t[0] == t[1] else 6)
    second = of_kind(3, lambda t: 4 if len(set(t)) == 1 else 3)
    check(light_sets(first, second, 'Remark 6.4') is True, 'Remark 6.4')
    print('        and Lemma 6.1 for %d smaller pairs of graphs' % small)


# ------------------------------------------------------------ part 6

def independent(g, s):
    return not joined(g, s, s)


def irredundant_set(g, s):
    nb = closed(g)
    return all(any(nb[w] & s == {d} for w in nb[d]) for d in s)


def analyse(g, h, big_g, big_h, p, d):
    """The proof of Theorem 8.1 for the irredundant set d of the disjunction p of g and h. big_g is IR(g), big_h is IR(h)."""
    nb, k = closed(p), len(d)
    a, x = [v[0] for v in d], [v[1] for v in d]
    all_a, all_x, kind, b, y = set(a), set(x), [], [None] * k, [None] * k
    for i in range(k):
        if not p[d[i]] & set(d):
            kind.append(0)
            continue
        private = [w for w in p[d[i]] if nb[w] & set(d) == {d[i]}]
        first = [w for w in private if w[0] in g[a[i]]]
        b[i], y[i] = random.choice(first or private)
        kind.append(1 if first else 2)
    index = [[i for i in range(k) if kind[i] == j] for j in range(3)]
    for i in range(k):
        if kind[i]:
            check(all(a[j] not in g[b[i]] and x[j] not in h[y[i]] and (b[i], y[i]) != d[j] for j in range(k) if j != i), '(8.1)')
    a0, x0 = {a[i] for i in index[0]}, {x[i] for i in index[0]}
    a1, x2 = {a[i] for i in index[1]}, {x[i] for i in index[2]}
    check(len(a1) == len(index[1]) and len(x2) == len(index[2]) and not a1 & a0 and not x2 & x0 and len(index[0]) <= len(a0) * len(x0), 'sizes')

    def pairing(indices, mine, private, graph, everything):
        found, used = [], set()
        for i in sorted(indices, key=lambda _: random.random()):
            j = [j for j in indices if mine[j] == private[i]]
            if j:
                check(len(j) == 1 and graph[private[i]] & everything == {mine[i]}, 'the only neighbor')
                if i in used or j[0] in used:
                    check((j[0], i) in found, 'pairs that are not disjoint')
                else:
                    found.append((i, j[0]))
                    used |= {i, j[0]}
        return found, [i for i in indices if i not in used], {mine[j] for _, j in found}
    pairs, single, big_m = pairing(index[1], a, b, g, all_a)
    pairs2, single2, big_m2 = pairing(index[2], x, y, h, all_x)
    w, q, w2, q2, al, xi = len(pairs), len(single), len(pairs2), len(single2), len(a0), len(x0)
    check(k <= al * xi + 2 * w + q + 2 * w2 + q2, '(8.6)')
    low_g, low_h = [1], [1]

    def use(graph, s, size, bounds, text, test=independent):
        check(len(s) == size and test(graph, s), text)
        bounds.append(size)
    use(g, a0 | (a1 - big_m), al + w + q, low_g, '(G1)', irredundant_set)
    use(h, x0 | (x2 - big_m2), xi + w2 + q2, low_h, '(H1)', irredundant_set)
    for l, m in pairs2:
        use(g, big_m | {a[m], b[l]}, w + 2, low_g, '(G2)')
    for i, j in pairs:
        use(h, big_m2 | {x[j], y[i]}, w2 + 2, low_h, '(H2)')
    if q <= 1:
        for l in index[2]:
            if q == 0:
                use(g, big_m | {a[l]}, w + 1, low_g, '(G3), q = 0')
            else:
                t = single[0]
                use(g, big_m | ({a[l], b[t]} if a[l] != b[t] else {a[t], b[l]}), w + 2, low_g, '(G3), q = 1')
    exception = w == 0 and q == q2 == 1
    if q2 == 0:
        for i in index[1]:
            use(h, big_m2 | {x[i]}, w2 + 1, low_h, '(H3), q\' = 0')
    if q2 == 1 and w == 0 and index[1]:
        t, good = single2[0], False
        for i in index[1]:
            if x[i] != y[t]:
                use(h, big_m2 | {x[i], y[t]}, w2 + 2, low_h, '(H3)')
                good = True
            if y[i] != x[t]:
                use(h, big_m2 | {y[i], x[t]}, w2 + 2, low_h, '(H3)')
                good = True
        check(good or exception, '(H3), exception')
    check(max(low_g) <= big_g and max(low_h) <= big_h and max(low_g) * max(low_h) >= k, 'the count')
    return bool(index[0]), bool(index[1] and index[2]), bool(pairs and pairs2), exception


def part6(rounds, sets):
    seen, total = [0] * 4, 0
    for _ in range(rounds):
        g, h = (random_graph(random.randint(2, 7), random.choice([0.2, 0.35, 0.5, 0.7])) for _ in 'gh')
        big_g, big_h, p = upper_irredundance(g), upper_irredundance(h), product(g, h, 'disjunction')
        for _ in range(sets):
            d = set()
            for v in sorted(p, key=lambda _: random.random()):
                if irredundant_set(p, d | {v}):
                    d.add(v)
            total += 1
            for i, hit in enumerate(analyse(g, h, big_g, big_h, p, sorted(d))):
                seen[i] += hit
    check(all(seen), 'a case of the proof did not occur', seen)
    print('Part 6: the proof of Theorem 8.1 on %d irredundant sets (I_0 not empty %d, I_1 and I_2 not empty %d, pairs of both kinds %d, exception in (H3) %d)'
          % (total, *seen))


# ------------------------------------------------------------ part 7

def corona(g):
    return make([(v, 0) for v in g] + [(v, 1) for v in g], [((v, 0), (w, 0)) for v in g for w in g[v]] + [((v, 0), (v, 1)) for v in g])


class Table:
    """The product of the coronas of a and b with a set D that is given by a table. The vertices are ('X', row, column) and so on."""
    def __init__(self, a, b, table):
        letter = {(0, 0): 'X', (0, 1): 'R', (1, 0): 'C', (1, 1): 'K'}
        p = product(corona(a), corona(b), 'Cartesian')
        name = {v: (letter[v[0][1], v[1][1]], v[0][0], v[1][0]) for v in p}
        self.nb = {name[v]: {name[w] for w in p[v]} | {name[v]} for v in p}
        self.a, self.b = a, b
        self.d = {(c, r, x) for r in a for x, entry in zip(b, table[r].split()) for c in entry if c != '.'}
        self.dominators = {v: self.nb[v] & self.d for v in self.nb}
        self.private = {d: {w for w in self.nb[d] if self.dominators[w] == {d}} for d in self.d}

    def compare(self, printed_r, printed_c):
        """The printed tables of dominators, one string for every row, the columns separated by |."""
        for r in self.a:
            for x, entry in zip(self.b, printed_r[r].split('|')):
                want = {(c, r, x) if c in ('X', 'K') else ('R', c, x) for c in entry.split()}
                check(self.dominators['R', r, x] == want, 'dominators of R', r, x, self.dominators['R', r, x])
            for x, entry in zip(self.b, printed_c[r].split('|')):
                want = {(c, r, x) if c in ('X', 'K') else ('C', r, int(c)) for c in entry.split()}
                check(self.dominators['C', r, x] == want, 'dominators of C', r, x, self.dominators['C', r, x])
            for x in self.b:
                check(len(self.dominators['X', r, x]) >= 2, 'dominators of X')
                check(self.dominators['K', r, x] == {(c, r, x) for c in 'RCK'} & self.d, 'dominators of K')

    def kills(self, v, d):
        check(v not in self.d and d in self.d and self.private[d] <= self.nb[v], v, 'does not kill', d)
        self.done.add(v)

    def finish(self):
        """All private neighborhoods are nonempty, and the listed vertices are all that Lemma 9.1 asks for. Then the definition itself."""
        check(all(self.private.values()), 'not irredundant')
        need = {v for v in self.nb if v not in self.d and any(not self.dominators[w] for w in self.nb[v])}
        check(self.done == need, 'the list of killing vertices', need ^ self.done)
        for v in self.nb:
            if v not in self.d:
                e = self.d | {v}
                near = {d for w in self.nb[v] for d in self.nb[w] & e} | {v}
                check(any(all(self.nb[w] & e != {d} for w in self.nb[d]) for d in near), 'not maximal', v)


def first_example():
    rows = 'pqryzst'
    a = complement(make(rows, ['pz', 'qy']))
    b = make(range(4), [(0, 1), (1, 2), (2, 3), (3, 0)])
    t = Table(a, b, dict(zip(rows, ['RC . C .', '. RC . C', '. . RC RC', 'R C R K', 'C R K R', 'X X X X', 'X X X X'])))
    check(len(t.nb) == 14 * 8 and len(t.d) == 26, 'numbers')
    t.compare(dict(zip(rows, ['p y|q|r y|r', 'p|q z|r|r z', 'p y|q z|r y|r z', 'p y|z|r y|r z K', 'y|q z|r y K|r z', 'p y X|q z X|r y X|r z X', 'p y X|q z X|r y X|r z X'])),
              dict(zip(rows, ['0|0 2|2|0 2', '1 3|1|1 3|3', '3|2|2 3|2 3', '1|1|1|K', '0|0|K|0', 'X|X|X|X', 'X|X|X|X'])))
    private = {'Rp0': 'Rq0', 'Rq1': 'Rp1', 'Rr2': 'Rq2', 'Rr3': 'Rp3', 'Cp0': 'Cp0', 'Cq1': 'Cq1', 'Cr2': 'Cr1', 'Cr3': 'Cr0'}
    private.update({'X%s%d' % (r, x): 'C%s%d' % (r, x) for r in 'st' for x in range(4)})

    def vertex(s):
        return s[0], s[1], int(s[2])
    for d, w in private.items():
        check(t.private[vertex(d)] == {vertex(w)}, 'private neighbors of', d)
    alone = {vertex(s) for s in 'Cp2 Cq3 Ry0 Cy1 Ry2 Ky3 Cz0 Rz1 Kz2 Rz3'.split()}
    check({vertex(d) for d in private} | alone == t.d and all(('K',) + d[1:] in t.private[d] for d in alone), 'the other ten elements')
    t.done = set()
    cells = ['p1', 'p3', 'q0', 'q2', 'r0', 'r1']
    for c, line in (('K', 'Rq1 Rr3 Rp0 Rr2 Cr3 Cr2'), ('R', 'Rq1 Rr3 Rp0 Rr2 Rp0 Rq1'), ('C', 'Cp0 Cp0 Cq1 Cq1 Cr3 Cr2')):
        for cell, d in zip(cells, line.split()):
            t.kills(vertex(c + cell), vertex(d))
    for r in 'st':
        for x, d in enumerate(['Rp0', 'Rq1', 'Rr2', 'Rr3']):
            t.kills(('K', r, x), ('X', r, x))
            t.kills(('C', r, x), ('X', r, x))
            t.kills(('R', r, x), vertex(d))
    t.finish()
    check(lower_irredundance(corona(a)) == upper_irredundance(corona(a)) == 7, 'ir and IR of the first corona')
    check(lower_irredundance(corona(b)) == upper_irredundance(corona(b)) == 4, 'ir and IR of the second corona')


def family(k):
    u, v = ['u%d' % i for i in range(k)], ['v%d' % i for i in range(k)]
    rows = u + v + ['y', 'z', 's', 't']
    a = make(rows, list(combinations(u + ['y'], 2)) + list(combinations(v + ['z'], 2)) + list(zip(u, v))
             + [('s', 't')] + [(c, r) for c in 'st' for r in rows[:-2]])
    b = make(range(6), [(i, (i + 1) % 6) for i in range(6)])
    table = {'y': 'R RC K K RC R', 'z': 'K RC R R RC K', 's': 'X X X X X X', 't': 'X X X X X X'}
    table.update({r: 'RC . . . . RC' for r in u})
    table.update({r: '. . RC RC . .' for r in v})
    t = Table(a, b, table)
    check(len(t.d) == 8 * k + 28, 'number of elements')
    us, vs = ' '.join(u), ' '.join(v)
    dr = {'y': us + ' y|y|K|K|y|' + us + ' y', 'z': 'K|z|' + vs + ' z|' + vs + ' z|z|K'}
    dr['s'] = dr['t'] = '%s y X|y z X|%s z X|%s z X|y z X|%s y X' % (us, vs, vs, us)
    dc = {'y': '1|1|1 K|4 K|4|4', 'z': '1 K|1|1|4|4|4 K', 's': 'X|X|X|X|X|X', 't': 'X|X|X|X|X|X'}
    for r, s in zip(u, v):
        dr[r], dr[s] = '%s y|y|%s|%s|y|%s y' % (us, s, s, us), '%s|z|%s z|%s z|z|%s' % (r, vs, vs, r)
        dc[r], dc[s] = '0 5|0|||5|0 5', '|2|2 3|2 3|3|'
    t.compare(dr, dc)
    t.done = set()
    for r, s in zip(u, v):
        for d, w in ((('R', r, 0), ('R', s, 0)), (('R', r, 5), ('R', s, 5)), (('R', s, 2), ('R', r, 2)), (('R', s, 3), ('R', r, 3)),
                     (('C', r, 0), ('C', r, 1)), (('C', r, 5), ('C', r, 4)), (('C', s, 2), ('C', s, 1)), (('C', s, 3), ('C', s, 4))):
            check(t.private[d] == {w}, 'private neighbors of', d)
        for c, x, d in (('K', 1, ('C', r, 0)), ('C', 1, ('C', r, 0)), ('C', 2, ('C', r, 0)), ('K', 4, ('C', r, 5)), ('C', 4, ('C', r, 5)), ('C', 3, ('C', r, 5)),
                        ('K', 2, ('R', s, 2)), ('R', 2, ('R', s, 2)), ('X', 2, ('R', s, 2)), ('K', 3, ('R', s, 3)), ('R', 3, ('R', s, 3)), ('X', 3, ('R', s, 3)),
                        ('R', 1, ('R', 'y', 1)), ('R', 4, ('R', 'y', 4))):
            t.kills((c, r, x), d)
    for x in (1, 4):
        check(t.private['R', 'y', x] == {('R', r, x) for r in u + ['y']} and t.private['R', 'z', x] == {('R', r, x) for r in v + ['z']}, 'rows y and z')
        check(('C', 'y', x) in t.private['C', 'y', x] and ('C', 'z', x) in t.private['C', 'z', x], 'C in the rows y and z')
    for c, r, x in (('R', 'y', 0), ('R', 'y', 5), ('K', 'y', 2), ('K', 'y', 3), ('K', 'z', 0), ('K', 'z', 5), ('R', 'z', 2), ('R', 'z', 3)):
        check(('K', r, x) in t.private[c, r, x], 'elements that are alone in their cells')
    swap = dict(zip(u + v + ['y', 'z', 's', 't'], v + u + ['z', 'y', 's', 't']))        # the symmetry of the text
    check(all(swap[w] in a[swap[r]] for r in a for w in a[r]) and all((2 - w) % 6 in b[(2 - x) % 6] for x in b for w in b[x]), 'automorphisms')
    check({(c, swap[r], (2 - x) % 6) for c, r, x in t.d} == t.d, 'symmetry of D')
    t.done |= {(c, swap[r], (2 - x) % 6) for c, r, x in t.done}
    for r in 'st':
        for x in range(6):
            t.kills(('K', r, x), ('X', r, x))
            t.kills(('C', r, x), ('X', r, x))
            t.kills(('R', r, x), {0: ('R', u[0], 0), 1: ('R', 'y', 1), 2: ('R', v[0], 2), 3: ('R', v[0], 3), 4: ('R', 'y', 4), 5: ('R', u[0], 5)}[x])
    t.finish()


def part7():
    for g in graphs_up_to(4):                           # Lemma 9.2
        check(lower_irredundance(corona(g)) == upper_irredundance(corona(g)) == len(g), 'Lemma 9.2')
    first_example()
    print('Part 7: 14 and 8 vertices, ir = 7 and 4, a maximal irredundant set with 26 vertices; Table 4, private neighbors and kills as printed')
    for k in range(1, 6):
        family(k)
    print('        the family with 4k + 8 and 12 vertices for k = 1, ..., 5: 8k + 28 vertices; Table 5, private neighbors and kills as printed')


# ------------------------------------------------------------ part 8

def disjoint_complete(count, size):
    return make([(i, j) for i in range(count) for j in range(size)], [((i, j), (i, l)) for i in range(count) for j, l in combinations(range(size), 2)])


def part8():
    # (a)
    two = disjoint_complete(2, 1)
    check(upper_domination(two) == 2 and all(upper_domination(product(two, two, kind)) == 2 for kind in ('co-Cartesian', 'co-direct')), 'part (a)')
    # (b), with the names of the text: the vertices of 2K_2 are p, r and s, u
    h = make('prsu', ['pr', 'su'])
    check(len(best_complete_coloring(two)) == 1 and len(best_complete_coloring(h)) == 2, 'psi of the factors')
    for kind in ('symmetric difference', 'disjunction'):
        p = product(make([1, 2], []), h, kind)
        check(sum(map(len, p.values())) == 16 and is_family(p, [{(1, 'p'), (1, 's')}, {(1, 'r'), (2, 's')}, {(2, 'p'), (1, 'u')}, {(2, 'r'), (2, 'u')}]), 'part (b)')
    # (c)
    three = disjoint_complete(3, 2)
    check(len(best_decomposition(three)) == 2, 'ad of 3K_2')
    p = product(three, three, 'co-direct')
    centers = [((i, 0), (i, 0)) for i in range(3)]
    check(not common_closed(closed(p), centers), 'part (c): common closed neighbors')
    check(exchanges(p, centers) <= 3, 'part (c)')
    # (d): the products are complete 3-partite, and the adomatic number of K_{3,3,6} is not 2
    g, h = make([1, 2, 3], []), complement(make(['c', 'd', 'e', 'f'], ['ef']))
    check(len(best_decomposition(g)) == 1 and len(best_decomposition(h)) == 2, 'ad of the factors')
    for p in (product(h, g, 'lexicographic'), product(g, h, 'symmetric difference'), product(g, h, 'disjunction')):
        parts = {frozenset(complement(p)[v] | {v}) for v in p}
        check(sorted(map(len, parts)) == [3, 3, 6] and sum(map(len, parts)) == 12, 'complete 3-partite graph')
        check(exchanges(p, [next(iter(s)) for s in parts]) == 3, 'ad is at most 3')
    size = (3, 3, 6)                                    # a set is described by its numbers of vertices in the three parts

    def dominating(s):
        return sum(i > 0 for i in s) >= 2 or any(i == n for i, n in zip(s, size))
    triples = [(i, j, k) for i in range(4) for j in range(4) for k in range(7)]

    def splits(s):
        return any(all(i <= n for i, n in zip(t, s)) and dominating(t) and dominating([n - i for i, n in zip(t, s)]) for t in triples)
    good = {s for s in triples if dominating(s) and not splits(s)}
    check(size not in good and not any(tuple(n - i for i, n in zip(s, size)) in good for s in good), 'one or two classes for K_{3,3,6}')
    print('Part 8: the four small counterexamples of Section 10, as in the text')
    p = product(make([0, 1, 2], [(0, 1)]), make([0, 1, 2], [(0, 1)]), 'co-direct')
    print('        and the co-direct product of K_2 + K_1 with itself has ad = %d' % len(best_decomposition(p)))


def main():
    for part in (lambda: part1(4), lambda: equivalence_product(5), lambda: part2(4, 150), lambda: part3(1000), lambda: part4(5, 300),
                 part5, lambda: part6(400, 20), part7, part8):
        start = time.time()
        part()
        print('        %.0f seconds' % (time.time() - start), flush=True)
    print('CONFIRMED')


if __name__ == '__main__':
    main()
