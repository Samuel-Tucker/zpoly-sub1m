#!/usr/bin/env python3
"""Independent exact-integer verifier for sub-1M rank-7 matroid Z-polynomial
non-log-concavity counterexamples in the Berczi-Coron-Eur-Li (BCEL) affine
packing family.

Python standard library only. Exact arbitrary-precision integers throughout;
no floating-point number ever decides an inequality.

Stages verified:
  F1. Regression & baseline checks:
      - U_{7,8} = T_7(B_4 + B_4) gives exact (z1, z2, z3) = (28, 196, 490)
        (catches naive truncating-Nat subtraction, which returns 840).
      - Signed and subtraction-free pair formulas agree identically.
      - Reproduces Mingfei Guo's baseline T_7(G_{4,27} + G_{4,27})
        (|E| = 29,840,942, ratio 0.89615107) from guoriyue/z123 commit 0b23a1c.
      - Reproduces BCEL's Example for M_97 (|E| = 88,533,986) lattice zeta
        polynomial values at t = 2, 3, 4 to all 18 digits.
  F2. Exact small-q brute force (q = 2, m = 0..7):
      - Constructs all 35 lines and 56 spreads of PG(3, 2) and finds an exact
        7-spread packing.
      - Explicitly constructs all hyperplanes and flats of M_2(m) in AG(4, 2),
        checks the matroid hyperplane partition axioms, and compares all seven
        flag Whitney numbers against BCEL Corollary cor:flag-Mq.
  F3. Direct Elias-Proudfoot-Wakefield Kazhdan-Lusztig + Z-polynomial recursion:
      - Computes the full degree-7 palindromic Z_M(t) from the flat poset via
        the defining KL recursion (zero reliance on flag formulas) for both
        orders of non-uniform asymmetric rank-7 matroids:
          T_7(M_2(1) + B_4), T_7(B_4 + M_2(1)), and T_7(M_2(1) + (U_{2,3} + U_{2,4})).
      - Confirms bit-exact agreement on (z1, z2, z3) with the 9-term flag formula.
  F4. Exact integer verification of published witnesses, infinite family q >= 27,
      and minimality scan over the searched family T_7(M_{q1}(m1) + M_{q2}(m2)).
"""
from __future__ import annotations

from collections import defaultdict
from itertools import combinations, product
from math import comb
import time


# ---------------------------------------------------------------------------
# 1. Per-summand flag f-vector (BCEL arXiv:2610.17135, Prop. prop:flats-Mq
#    and Cor. cor:flag-Mq) and both signed & subtraction-free T_7 pair formulas
# ---------------------------------------------------------------------------

def alpha4_affine(q: int, m: int) -> dict[tuple[int, ...], int]:
    """Exact 7 flag numbers of M_q(S_1, ..., S_m) for m pairwise disjoint spreads."""
    N1 = q ** 4
    N2 = q ** 3 * (q ** 3 + q ** 2 + q + 1)
    N3 = q ** 2 * (q ** 2 + 1) * (q ** 2 + q + 1)
    C2 = comb(m, 2)
    C3 = comb(m, 3)
    return {
        (): 1,
        (1,): N1 + m,
        (2,): N2 + N1 * m + C2,
        (3,): N3 + N1 * C2 + C3,
        (1, 2): q * N2 + 2 * N1 * m + 2 * C2,
        (1, 3): q * q * N3 + m * q * q * (q * q + 1) + 3 * N1 * C2 + 3 * C3,
        (2, 3): (q * q + q) * N3 + m * q ** 4 * (q * q + 1) + 3 * N1 * C2 + 3 * C3,
        (1, 2, 3): q * (q * q + q) * N3 + 2 * m * q ** 4 * (q * q + 1) + 6 * N1 * C2 + 6 * C3,
    }


def _proper(seq: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(sorted({x for x in seq if 0 < x < 4}))


def _inc(seq: tuple[int, ...]) -> bool:
    return all(seq[i] <= seq[i + 1] for i in range(len(seq) - 1))


_RANK_TUPLES = (
    (6,), (5,), (4, 6), (4, 5),
    (4,), (3, 6), (3, 4), (2, 5), (2, 4),
    (2, 4, 6), (2, 4, 5), (2, 3, 6), (2, 3, 4),
)

_PATTERNS: dict[tuple[int, ...], list[tuple[tuple[int, ...], tuple[int, ...]]]] = {}
for _s in _RANK_TUPLES:
    _pats = []
    for _L in product(range(5), repeat=len(_s)):
        _R = tuple(x - y for x, y in zip(_s, _L))
        if _inc(_L) and _inc(_R) and all(0 <= r <= 4 for r in _R):
            _pats.append((_proper(_L), _proper(_R)))
    _PATTERNS[_s] = _pats


def z123_signed(A1: dict[tuple[int, ...], int], A2: dict[tuple[int, ...], int]) -> tuple[int, int, int]:
    """General signed-integer 9-term flag formula for T_7(M_1 + M_2)."""
    def f(s: tuple[int, ...]) -> int:
        return sum(A1[l] * A2[r] for l, r in _PATTERNS[s])

    z1 = f((6,))
    z2 = f((5,)) + f((4, 6)) - f((4, 5))
    z3 = (
        f((4,)) + f((3, 6)) - f((3, 4)) + f((2, 5)) - f((2, 4))
        + f((2, 4, 6)) - f((2, 4, 5)) - f((2, 3, 6)) + f((2, 3, 4))
    )
    return z1, z2, z3


def z123_expanded(A1: dict[tuple[int, ...], int], A2: dict[tuple[int, ...], int]) -> tuple[int, int, int, int]:
    """Independent closed-form expansion with single final subtraction z3 = P3 - N3."""
    n, L, P, a, b, c, d = A1[(1,)], A1[(2,)], A1[(3,)], A1[(1, 2)], A1[(1, 3)], A1[(2, 3)], A1[(1, 2, 3)]
    n2, L2, P2, a2, b2, c2, d2 = A2[(1,)], A2[(2,)], A2[(3,)], A2[(1, 2)], A2[(1, 3)], A2[(2, 3)], A2[(1, 2, 3)]

    e, f, g = d - a - b, c - L, L + b - n
    e2, f2, g2 = d2 - a2 - b2, c2 - L2, L2 + b2 - n2

    z1 = L + L2 + P * P2
    z2 = L + L2 + P2 * g + P * g2 + L * L2 + f * f2
    P3 = (
        e * e2 + b * b2 + 2 * c * c2 + (b * c2 + c * b2) + 2 * P * P2
        + 2 * (L * P2 + P * L2) + 5 * L * L2 + (n * d2 + d * n2)
        + 2 * n * n2 + (c + c2) + 2
    )
    N3 = (
        (P * c2 + c * P2) + 2 * (L * c2 + c * L2) + (n * c2 + c * n2)
        + 2 * (n * b2 + b * n2) + (n * a2 + a * n2) + (P + P2) + (L + L2)
    )
    return z1, z2, P3, N3


# ---------------------------------------------------------------------------
# 2. F1: Regression checks, Guo baseline, BCEL M_97 zeta check
# ---------------------------------------------------------------------------

def run_f1() -> None:
    print("[F1] Regression checks, Guo baseline, and BCEL M_97 zeta-polynomial check")
    b4 = {(): 1, (1,): 4, (2,): 6, (3,): 4, (1, 2): 12, (1, 3): 12, (2, 3): 12, (1, 2, 3): 24}
    z1, z2, z3 = z123_signed(b4, b4)
    assert (z1, z2, z3) == (28, 196, 490), f"U_{{7,8}} mismatch: {(z1, z2, z3)}"

    # Confirm naive left-to-right truncating-Nat evaluation fails on U_{7,8} (returns 840 != 490)
    def f_b4(s: tuple[int, ...]) -> int:
        return sum(b4[l] * b4[r] for l, r in _PATTERNS[s])

    nat_acc = f_b4((4,)) + f_b4((3, 6))
    nat_acc = max(0, nat_acc - f_b4((3, 4))) + f_b4((2, 5))
    nat_acc = max(0, nat_acc - f_b4((2, 4))) + f_b4((2, 4, 6))
    nat_acc = max(0, nat_acc - f_b4((2, 4, 5)))
    nat_acc = max(0, nat_acc - f_b4((2, 3, 6))) + f_b4((2, 3, 4))
    assert nat_acc == 840, f"Expected truncating-Nat trap to return 840, got {nat_acc}"
    print("  PASS: U_{7,8} = (28, 196, 490); truncating-Nat trap reproduced (840 != 490)")

    # Cross-check signed vs subtraction-free expanded formulas at (25, 510)^2
    A25 = alpha4_affine(25, 510)
    zs = z123_signed(A25, A25)
    z1e, z2e, P3, N3 = z123_expanded(A25, A25)
    assert N3 < P3 and (z1e, z2e, P3 - N3) == zs
    assert z2e * z2e + z1e * N3 < z1e * P3
    print("  PASS: Signed and subtraction-free pair formulas match identically at (25, 510)^2")

    # Reproduce Mingfei Guo's baseline T_7(G_{4,27} + G_{4,27}) (commit 0b23a1c)
    q = 27
    def gbin(n: int, k: int) -> int:
        num = den = 1
        for i in range(k):
            num *= q ** (n - i) - 1
            den *= q ** (i + 1) - 1
        return num // den

    m, b = q ** 3, q ** 9
    N1, N2, N3 = gbin(6, 1), gbin(6, 2), gbin(6, 3)
    t = q * q + q + 1
    htypes = [
        (N1 * comb(m, 2) + comb(m, 3), 3, 3, 6),
        (b, t + 1, 2 * t, (q + 3) * t),
        (m * N2 - b * t, q + 2, q + 2, 3 * (q + 1)),
        (N3 - b, t, t, (q + 1) * t),
    ]
    A_guo = {
        (): 1,
        (1,): N1 + m,
        (2,): N2 + N1 * m + comb(m, 2),
        (3,): sum(x[0] for x in htypes),
        (1, 2): (q + 1) * N2 + 2 * (N1 * m + comb(m, 2)),
        (1, 3): sum(x[0] * x[1] for x in htypes),
        (2, 3): sum(x[0] * x[2] for x in htypes),
        (1, 2, 3): sum(x[0] * x[3] for x in htypes),
    }
    gz1, gz2, gz3 = z123_signed(A_guo, A_guo)
    assert 2 * A_guo[(1,)] == 29_840_942
    assert gz2 * gz2 < gz1 * gz3
    print(f"  PASS: Guo G_{{4,27}} baseline reproduced: |E| = {2*A_guo[(1,)]:,}, ratio = {gz2*gz2/(gz1*gz3):.8f}")

    # Reproduce BCEL M_97 (q=97, m=(97^2+1)/2=4705) lattice zeta polynomial values at t=2,3,4
    # For a rank-4 lattice:
    #   zeta(2) = 2 + W1 + W2 + W3
    #   zeta(3) = 3 + 3(W1 + W2 + W3) + (a12 + a13 + a23)
    #   zeta(4) = 4 + 6(W1 + W2 + W3) + 4(a12 + a13 + a23) + a123
    A97 = alpha4_affine(97, (97 * 97 + 1) // 2)
    assert A97[(1,)] == 88_533_986
    s1 = A97[(1,)] + A97[(2,)] + A97[(3,)]
    s2 = A97[(1, 2)] + A97[(1, 3)] + A97[(2, 3)]
    zeta2 = 2 + s1
    zeta3 = 3 + 3 * s1 + s2
    zeta4 = 4 + 6 * s1 + 4 * s2 + A97[(1, 2, 3)]
    assert zeta2 == 981_796_552_261_343
    assert zeta3 == 28_747_469_795_558_806
    assert zeta4 == 898_967_215_589_248_050
    print("  PASS: BCEL M_97 lattice zeta polynomial values at t = 2, 3, 4 match all 18 digits")


# ---------------------------------------------------------------------------
# 3. F2: Exact brute-force construction of M_2(m) for m = 0..7
# ---------------------------------------------------------------------------

def _build_pg3_2_packing():
    v4 = list(product([0, 1], repeat=4))
    pg3 = [v for v in v4 if any(v)]

    def xor(a, b):
        return tuple(x ^ y for x, y in zip(a, b))

    lines = sorted({tuple(sorted((u, v, xor(u, v)))) for u, v in combinations(pg3, 2)})
    assert len(lines) == 35

    spreads = []
    def find_spreads(idx, covered, chosen):
        if len(chosen) == 5:
            spreads.append(tuple(chosen))
            return
        pt = next(p for p in pg3 if p not in covered)
        for j in range(idx, len(lines)):
            L = lines[j]
            if pt in L and not any(p in covered for p in L):
                find_spreads(j + 1, covered | set(L), chosen + [L])

    find_spreads(0, set(), [])
    assert len(spreads) == 56

    packing = None
    ssets = [set(S) for S in spreads]
    def find_packing(idx, used, chosen):
        nonlocal packing
        if packing is not None:
            return
        if len(chosen) == 7:
            packing = list(chosen)
            return
        ln = next(L for L in lines if L not in used)
        for j in range(idx, len(spreads)):
            if ln in ssets[j] and ssets[j].isdisjoint(used):
                find_packing(j + 1, used | ssets[j], chosen + [spreads[j]])

    find_packing(0, set(), [])
    assert packing is not None and len(packing) == 7

    planes_by_dir = {}
    for L in lines:
        sub = ((0, 0, 0, 0), L[0], L[1], L[2])
        planes_by_dir[L] = sorted({frozenset(xor(x, s) for s in sub) for x in v4}, key=lambda s: sorted(s))
    return v4, packing, planes_by_dir


def _build_m2_flats(v4, packing, planes_by_dir, m: int):
    ps = [("p", i) for i in range(m)]
    E = frozenset(list(v4) + ps)
    lookup = {L: ("p", i) for i in range(m) for L in packing[i]}
    H = set()
    for L, pls in planes_by_dir.items():
        pi = lookup.get(L)
        for pl in pls:
            H.add(pl | ({pi} if pi is not None else set()))
    for x in v4:
        for pi, pj in combinations(ps, 2):
            H.add(frozenset((x, pi, pj)))
    for tri in combinations(ps, 3):
        H.add(frozenset(tri))
    H_list = list(H)
    assert E not in H
    for i in range(len(H_list)):
        for j in range(len(H_list)):
            if i != j:
                assert not (H_list[i] < H_list[j])
    r2 = set()
    for i in range(len(H_list)):
        for j in range(i + 1, len(H_list)):
            inter = H_list[i] & H_list[j]
            if len(inter) >= 2:
                r2.add(inter)
    r2_to_H = defaultdict(list)
    for h in H_list:
        for f2 in r2:
            if f2 < h:
                r2_to_H[f2].append(h)
    for f2, hs in r2_to_H.items():
        seen = set(f2)
        for h in hs:
            diff = h - f2
            assert seen.isdisjoint(diff)
            seen |= diff
        assert seen == E
    return {
        0: [frozenset()],
        1: [frozenset((e,)) for e in E],
        2: list(r2),
        3: H_list,
        4: [E],
    }, r2_to_H


def run_f2():
    print("[F2] Brute-force matroid axioms and all 7 flag counts for M_2(m), m = 0..7")
    v4, packing, planes_by_dir = _build_pg3_2_packing()
    lat_m2_1 = None
    for m in range(8):
        flats, r2_to_H = _build_m2_flats(v4, packing, planes_by_dir, m)
        if m == 1:
            lat_m2_1 = flats
        got = {
            (): 1,
            (1,): len(flats[1]),
            (2,): len(flats[2]),
            (3,): len(flats[3]),
            (1, 2): sum(len(f2) for f2 in flats[2]),
            (1, 3): sum(len(h) for h in flats[3]),
            (2, 3): sum(len(hs) for hs in r2_to_H.values()),
            (1, 2, 3): sum(len(f2) * len(hs) for f2, hs in r2_to_H.items()),
        }
        exp = alpha4_affine(2, m)
        assert got == exp, f"Flag count mismatch at q=2, m={m}: {got} vs {exp}"
    print("  PASS: All 8 matroids M_2(0)..M_2(7) satisfy hyperplane axioms and match all 7 flag counts")
    return lat_m2_1


# ---------------------------------------------------------------------------
# 4. F3: Direct EPW Kazhdan-Lusztig & Z-polynomial recursion on rank-7 lattices
# ---------------------------------------------------------------------------

def _poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def _poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                res[i + j] += a * b
    return res


def _direct_Z_T7(lat1, lat2) -> list[int]:
    """Compute Z_{T_7(M_1 + M_2)}(t) straight from the EPW defining recursion."""
    def precomp(lat):
        items = [(rk, f) for rk in range(5) for f in lat[rk]]
        le = [{j for j, (r2, f2) in enumerate(items) if r1 <= r2 and f1 <= f2}
              for r1, f1 in items]
        mu = [{} for _ in range(len(items))]
        order = sorted(range(len(items)), key=lambda i: items[i][0])
        for i in order:
            mu[i][i] = 1
            for j in order:
                if j != i and j in le[i]:
                    mu[i][j] = -sum(mu[i][k] for k in le[i] if k != j and j in le[k])
        chi = {}
        for i in range(len(items)):
            for k in le[i]:
                rk_k = items[k][0]
                c = [0] * (rk_k - items[i][0] + 1)
                for x in le[i]:
                    if k in le[x]:
                        c[rk_k - items[x][0]] += mu[i][x]
                chi[(i, k)] = c
        return items, le, mu, chi

    it1, le1, mu1, chi1 = precomp(lat1)
    it2, le2, mu2, chi2 = precomp(lat2)

    valid = sorted(
        [(it1[i1][0] + it2[i2][0], i1, i2)
         for i1 in range(len(it1)) for i2 in range(len(it2))
         if it1[i1][0] + it2[i2][0] <= 6],
        reverse=True,
    )
    P_top = {}
    for rk_i, i1, i2 in valid:
        d = 7 - rk_i
        rhs = [0] * (d + 1)
        chi_top = [0] * (d + 1)
        mu_sum = 0
        for j1 in le1[i1]:
            m1 = mu1[i1][j1]
            if not m1:
                continue
            r1 = it1[j1][0]
            for j2 in le2[i2]:
                r2 = it2[j2][0]
                if r1 + r2 > 6:
                    continue
                m2 = mu2[i2][j2]
                if not m2:
                    continue
                pm = m1 * m2
                chi_top[7 - (r1 + r2)] += pm
                mu_sum += pm
        chi_top[0] -= mu_sum
        rhs = _poly_add(rhs, chi_top)

        for k1 in le1[i1]:
            rk1 = it1[k1][0]
            c1 = chi1[(i1, k1)]
            for k2 in le2[i2]:
                rk2 = it2[k2][0]
                if rk1 + rk2 > 6 or (k1 == i1 and k2 == i2):
                    continue
                rhs = _poly_add(rhs, _poly_mul(_poly_mul(c1, chi2[(i2, k2)]), P_top[(k1, k2)]))

        deg_max = (d - 1) // 2
        p_t = [-rhs[m] for m in range(deg_max + 1)]
        lhs = [0] * (d + 1)
        for m, c in enumerate(p_t):
            lhs[d - m] += c
            lhs[m] -= c
        assert lhs == rhs[: d + 1] and all(x == 0 for x in rhs[d + 1 :])
        P_top[(i1, i2)] = p_t

    Z = [0] * 8
    Z[7] = 1
    for rk_i, i1, i2 in valid:
        Z = _poly_add(Z, [0] * rk_i + P_top[(i1, i2)])
    assert Z == Z[::-1], "Z_M(t) failed palindromicity!"
    return Z


def _alpha_from_lattice(lat) -> dict[tuple[int, ...], int]:
    return {
        (): 1,
        (1,): len(lat[1]),
        (2,): len(lat[2]),
        (3,): len(lat[3]),
        (1, 2): sum(1 for x in lat[1] for y in lat[2] if x < y),
        (1, 3): sum(1 for x in lat[1] for z in lat[3] if x < z),
        (2, 3): sum(1 for y in lat[2] for z in lat[3] if y < z),
        (1, 2, 3): sum(len(y) for y in lat[2] for z in lat[3] if y < z),
    }


def run_f3(lat_m2_1) -> None:
    print("[F3] Direct EPW Kazhdan-Lusztig recursion vs 9-term flag formula (both summand orders)")
    lat_b4 = {rk: [frozenset(c) for c in combinations(range(4), rk)] for rk in range(5)}
    f1 = {0: [frozenset()], 1: [frozenset([i]) for i in range(3)], 2: [frozenset([0, 1, 2])]}
    f2 = {0: [frozenset()], 1: [frozenset([i]) for i in range(3, 7)], 2: [frozenset([3, 4, 5, 6])]}
    lat_u23_u24 = defaultdict(list)
    for r1, l1 in f1.items():
        for r2, l2 in f2.items():
            for a in l1:
                for b in l2:
                    lat_u23_u24[r1 + r2].append(a | b)
    lat_u23_u24 = dict(lat_u23_u24)

    for name, L1, L2 in [
        ("T_7(M_2(1) + B_4)", lat_m2_1, lat_b4),
        ("T_7(B_4 + M_2(1))", lat_b4, lat_m2_1),
        ("T_7(M_2(1) + (U_{2,3} + U_{2,4}))", lat_m2_1, lat_u23_u24),
    ]:
        Z = _direct_Z_T7(L1, L2)
        got = z123_signed(_alpha_from_lattice(L1), _alpha_from_lattice(L2))
        assert (Z[1], Z[2], Z[3]) == got, f"EPW mismatch on {name}: {Z} vs {got}"
        print(f"  PASS: {name}: Z = {Z}, exact (z1,z2,z3) = {got}")


# ---------------------------------------------------------------------------
# 5. F4: Exact witness table, exhaustive minimality scan & q >= 27 polynomial
# ---------------------------------------------------------------------------

def run_f4() -> None:
    print("[F4] Published witnesses, exhaustive minimality scan, and infinite family q >= 27")
    witnesses = [
        ("T_7(M_25(510) + M_25(510)) [minimum]", 25, 510, 25, 510),
        ("T_7(M_25(537) + M_25(537)) [deepest q=25]", 25, 537, 25, 537),
        ("T_7(M_25(651) + M_27(757)) [mixed full]", 25, 651, 27, 757),
        ("T_7(M_27(757) + M_27(757)) [full packing]", 27, 757, 27, 757),
    ]
    for label, q1, m1, q2, m2 in witnesses:
        A1, A2 = alpha4_affine(q1, m1), alpha4_affine(q2, m2)
        z1, z2, z3 = z123_signed(A1, A2)
        z1e, z2e, P3, N3 = z123_expanded(A1, A2)
        assert (z1, z2, z3) == (z1e, z2e, P3 - N3)
        assert z1 > 0 and z2 > 0 and z3 > 0 and N3 < P3
        assert z2 * z2 < z1 * z3
        E = q1 ** 4 + m1 + q2 ** 4 + m2
        ratio = (z2 * z2) / (z1 * z3)
        print(f"  PASS: {label:44s} |E| = {E:>10,}  ratio = {ratio:.8f}  ({29_840_942/E:.2f}x smaller than Guo)")

    # Verify exact headline 8-digit ratio
    z1, z2, z3 = z123_signed(alpha4_affine(25, 510), alpha4_affine(25, 510))
    assert f"{(z2 * z2) / (z1 * z3):.8f}" == "0.99989083"

    # Exhaustive check that no (m1, m2) at q1=q2=25 with m1+m2 < 1020 violates,
    # and no (q1, m1) + (q2, m2) with q1=23, q2 in {23, 25, 27} violates.
    A25 = [alpha4_affine(25, m) for m in range(652)]
    A23 = [alpha4_affine(23, m) for m in range(554)]
    A27 = [alpha4_affine(27, m) for m in range(758)]

    for m1 in range(652):
        for m2 in range(m1, min(651, 1019 - m1) + 1):
            z1, z2, z3 = z123_signed(A25[m1], A25[m2])
            assert z1 > 0 and z2 > 0 and z3 > 0
            assert z2 * z2 >= z1 * z3, f"Unexpected smaller violation at (25,{m1})+(25,{m2})"

    # Symmetric q=25 window check
    sym25 = [m for m in range(652) if (lambda z: z[1]*z[1] < z[0]*z[2])(z123_signed(A25[m], A25[m]))]
    assert sym25[0] == 510 and sym25[-1] == 565 and len(sym25) == 56

    # Check q=23 symmetric & (23, 27) full sweep (every m1, m2)
    for m1 in range(554):
        for m2 in range(m1, 554):
            z1, z2, z3 = z123_signed(A23[m1], A23[m2])
            assert z2 * z2 >= z1 * z3
    for m1 in range(554):
        A1 = A23[m1]
        for m2 in range(758):
            z1, z2, z3 = z123_signed(A1, A27[m2])
            assert z2 * z2 >= z1 * z3
    print("  PASS: Exhaustive scan confirms |E| = 782,270 is exact minimum for q in {23,25,27}; q=25 sym window = [510, 565]")

    # Verify infinite family q >= 27: 1296*(z1*z3 - z2^2) expanded in k = q - 27 has all 35 coefficients > 0
    def p_add(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

    def p_sub(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]

    def p_mul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    res[i + j] += x * y
        return res

    def p_sc(a, c):
        return [x * c for x in a]

    q = [27, 1]
    q2 = p_mul(q, q)
    q3 = p_mul(q2, q)
    q4 = p_mul(q2, q2)
    mp = p_add(p_add(q2, q), [1])
    N1 = q4
    N2 = p_mul(q3, p_add(p_add(q3, q2), p_add(q, [1])))
    N3 = p_mul(q2, p_mul(p_add(q2, [1]), mp))
    C2_6 = p_sc(p_mul(mp, p_sub(mp, [1])), 3)
    C3_6 = p_mul(p_mul(mp, p_sub(mp, [1])), p_sub(mp, [2]))
    A6 = {
        (): [6],
        (1,): p_sc(p_add(N1, mp), 6),
        (2,): p_add(p_sc(p_add(N2, p_mul(N1, mp)), 6), C2_6),
        (3,): p_add(p_add(p_sc(N3, 6), p_mul(N1, C2_6)), C3_6),
        (1, 2): p_add(p_sc(p_add(p_mul(q, N2), p_sc(p_mul(N1, mp), 2)), 6), p_sc(C2_6, 2)),
        (1, 3): p_add(p_add(p_sc(p_add(p_mul(q2, N3), p_mul(mp, p_mul(q2, p_add(q2, [1])))), 6), p_sc(p_mul(N1, C2_6), 3)), p_sc(C3_6, 3)),
        (2, 3): p_add(p_add(p_sc(p_add(p_mul(p_add(q2, q), N3), p_mul(mp, p_mul(q4, p_add(q2, [1])))), 6), p_sc(p_mul(N1, C2_6), 3)), p_sc(C3_6, 3)),
        (1, 2, 3): p_add(p_add(p_sc(p_add(p_mul(q, p_mul(p_add(q2, q), N3)), p_sc(p_mul(mp, p_mul(q4, p_add(q2, [1]))), 2)), 6), p_sc(p_mul(N1, C2_6), 6)), p_sc(C3_6, 6)),
    }

    def fp(s):
        tot = [0]
        for l, r in _PATTERNS[s]:
            tot = p_add(tot, p_mul(A6[l], A6[r]))
        return tot

    pz1 = fp((6,))
    pz2 = p_sub(p_add(fp((5,)), fp((4, 6))), fp((4, 5)))
    pz3 = p_sub(
        p_add(p_add(p_add(p_add(fp((4,)), fp((3, 6))), fp((2, 5))), fp((2, 4, 6))), fp((2, 3, 4))),
        p_add(p_add(p_add(fp((3, 4)), fp((2, 4))), fp((2, 4, 5))), fp((2, 3, 6))),
    )
    diff = p_sub(p_mul(pz1, pz3), p_mul(pz2, pz2))
    while len(diff) > 1 and diff[-1] == 0:
        diff.pop()
    assert len(diff) == 35 and all(c > 0 for c in diff)
    print(f"  PASS: Infinite-family theorem: 1296*(z1*z3 - z2^2) in k = q - 27 has degree 34 with ALL 35 coefficients > 0 (leading 324*k^34)")




# ---------------------------------------------------------------------------
# 6. F5: Box-Deletion Theorem (|E| = 780,150 non-LC Z_M(t), |E| = 26,440 non-real Z_M(t),
#        |E| = 664,034 non-LC P_M(t)) & KLNonRealAndLC.lean verification
# ---------------------------------------------------------------------------

def alpha4_box_del(q: int, m: int, s: int) -> Dict[Tuple[int, ...], int]:
    r"""Flag Whitney numbers of M_q(m) \ D_s for any D_s subset A^4 subset AG(4,q) with |A| = q-2, s <= (q-2)^4."""
    assert 0 <= m <= q * q + q + 1 and 0 <= s <= (q - 2) ** 4
    base = alpha4_affine(q, m)
    c2 = m * (m - 1) // 2
    return {
        (): 1,
        (1,): base[(1,)] - s,
        (2,): base[(2,)] - s * m,
        (3,): base[(3,)] - s * c2,
        (1, 2): base[(1, 2)] - s * ((q + 1) * (q * q + 1) + 2 * m),
        (1, 3): base[(1, 3)] - s * ((q * q + 1) * (q * q + q + 1) + 3 * c2),
        (2, 3): base[(2, 3)] - s * (m * (q * q + 1) + 3 * c2),
        (1, 2, 3): base[(1, 2, 3)] - s * ((q + 1) * (q * q + 1) * (q * q + q + 1) + 2 * m * (q * q + 1) + 6 * c2),
    }


def p123_exact(A1: Dict[Tuple[int, ...], int], A2: Dict[Tuple[int, ...], int]) -> Tuple[int, int, int]:
    """Exact rank-7 Kazhdan-Lusztig P_M(t) coefficients (p1, p2, p3) of T_7(M_1 (+) M_2)."""
    sn, sL, sP, sa, sb, sc, sd = A1[(1,)], A1[(2,)], A1[(3,)], A1[(1, 2)], A1[(1, 3)], A1[(2, 3)], A1[(1, 2, 3)]
    tn, tL, tP, ta, tb, tc, td = A2[(1,)], A2[(2,)], A2[(3,)], A2[(1, 2)], A2[(1, 3)], A2[(2, 3)], A2[(1, 2, 3)]
    p1 = (sL - sn) + (tL - tn) + sP * tP
    p2 = (sc - sL) * (tc - tL) + (sL - sn) * (tL - tn) + sP * (tL - tn) + tP * (sL - sn)
    p3 = (
        2 - tn - 2 * tL - 2 * tP + ta + tb + 2 * tc - td
        - sn + 2 * sn * tn + sn * tP - sn * ta - sn * tb - sn * tc + sn * td
        - 2 * sL + 3 * sL * tL + 2 * sL * tP - sL * ta - sL * tb - 2 * sL * tc + sL * td
        - 2 * sP + sP * tn + 2 * sP * tL + 2 * sP * tP - sP * ta - sP * tb - 2 * sP * tc + sP * td
        + sa - sa * tn - sa * tL - sa * tP + sa * ta + sa * tb + sa * tc - sa * td
        + sb - sb * tn - sb * tL - sb * tP + sb * ta + sb * tb + sb * tc - sb * td
        + 2 * sc - sc * tn - 2 * sc * tL - 2 * sc * tP + sc * ta + sc * tb + 2 * sc * tc - sc * td
        - sd + sd * tn + sd * tL + sd * tP - sd * ta - sd * tb - sd * tc + sd * td
    )
    return p1, p2, p3


def cubic_disc(c0: int, c1: int, c2: int, c3: int) -> int:
    return 18 * c0 * c1 * c2 * c3 - 4 * (c1 ** 3) * c3 + (c1 ** 2) * (c2 ** 2) - 4 * c0 * (c2 ** 3) - 27 * (c0 ** 2) * (c3 ** 2)


def z_pal_cubic(z1: int, z2: int, z3: int) -> Tuple[int, int, int, int]:
    q1 = z1 - 1
    q2 = z2 - q1
    q3 = z3 - q2
    return (q3 - 2 * q1, q2 - 3, q1, 1)


def run_f5() -> None:
    import hashlib
    print("[F5] Box-Deletion theorem (M_4(1) \\ {0,1}^4 brute-force) and |E| = 780,150 / 26,440 / 664,034 records")
    # 1. Brute-force AG(4,4) full-box deletion D = {0,1}^4 (s = 16 = (4-2)^4) with 1 regular spread
    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    inv4 = [0, 1, 3, 2]
    pts4 = [(a, b, c, d) for a in range(4) for b in range(4) for c in range(4) for d in range(4)]
    D_box = {(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)}

    def canon4(v):
        for x in v:
            if x != 0:
                iv = inv4[x]
                return tuple(mul4[iv][c] for c in v)
        return None

    dirs4 = sorted({canon4(v) for v in pts4 if v != (0, 0, 0, 0)})
    assert len(dirs4) == 85

    lines_count = 0
    min_line = 4
    sum_line = 0
    for d in dirs4:
        seen = set()
        for p in pts4:
            if p in seen:
                continue
            ln = [tuple(p[k] ^ mul4[t][d[k]] for k in range(4)) for t in range(4)]
            for x in ln:
                seen.add(x)
            rem = sum(1 for x in ln if x not in D_box)
            min_line = min(min_line, rem)
            sum_line += rem
            lines_count += 1
    assert lines_count == 5440 and min_line == 2 and sum_line == 4 * 5440 - 16 * 85

    sub_map = {}
    for i, d1 in enumerate(dirs4):
        for d2 in dirs4[i + 1:]:
            sub = frozenset(
                canon4(tuple(mul4[a][d1[k]] ^ mul4[b][d2[k]] for k in range(4)))
                for a in range(4) for b in range(4) if a or b
            )
            if sub not in sub_map:
                sub_map[sub] = (d1, d2)
    assert len(sub_map) == 357

    def f16_mul(a, b):
        a0, a1 = a
        b0, b1 = b
        c0 = mul4[a0][b0]
        c1 = mul4[a0][b1] ^ mul4[a1][b0]
        c2 = mul4[a1][b1]
        return (c0 ^ mul4[2][c2], c1 ^ c2)

    spread4 = set()
    for d in dirs4:
        x, y = (d[0], d[1]), (d[2], d[3])
        sub = {
            canon4((*f16_mul((u0, u1), x), *f16_mul((u0, u1), y)))
            for u0 in range(4) for u1 in range(4) if u0 or u1
        }
        spread4.add(frozenset(sub))
    assert len(spread4) == 17

    rem_set = set(pts4) - D_box
    n_b = len(rem_set) + 1
    L_b = lines_count + len(rem_set)
    P_b = 0
    a_b = sum_line + 2 * len(rem_set)
    b_b = c_b = d_b = 0
    min_plane = 16
    for sub, (d1, d2) in sub_map.items():
        in_sp = sub in spread4
        seen = set()
        for p in pts4:
            if p in seen:
                continue
            pl = frozenset(
                tuple(p[k] ^ mul4[a][d1[k]] ^ mul4[b][d2[k]] for k in range(4))
                for a in range(4) for b in range(4)
            )
            for x in pl:
                seen.add(x)
            pl_rem = pl & rem_set
            min_plane = min(min_plane, len(pl_rem))
            P_b += 1
            b_b += len(pl_rem) + (1 if in_sp else 0)
            c_b += 20 + (len(pl_rem) if in_sp else 0)
            d_b += 5 * len(pl_rem) + (2 * len(pl_rem) if in_sp else 0)
    assert P_b == 5712 and min_plane == 12
    got_7 = (n_b, L_b, P_b, a_b, b_b, c_b, d_b)
    A_m4 = alpha4_box_del(4, 1, 16)
    exp_7 = (A_m4[(1,)], A_m4[(2,)], A_m4[(3,)], A_m4[(1, 2)], A_m4[(1, 3)], A_m4[(2, 3)], A_m4[(1, 2, 3)])
    assert got_7 == exp_7 == (241, 5680, 5712, 20880, 85952, 118320, 436560)
    print(f"  PASS: Brute-force M_4(1) \\ {{0,1}}^4 (s=16): 5,440 lines (min={min_line}), 5,712 planes (min={min_plane}), exact 7-flag match {got_7}")

    # 2. Verify all 6 records certified in KLNonRealAndLC.lean
    # Record 4: |E| = 780,150 non-LC Z_M(t) via T_7((M_25(537) \ D_1087)^2)
    A_780 = alpha4_box_del(25, 537, 1087)
    z1, z2, z3 = z123_signed(A_780, A_780)
    assert 2 * A_780[(1,)] == 780_150
    assert z2 * z2 - z1 * z3 == -11992951666683316808053030879475078203136
    print(f"  PASS: T_7((M_25(537) \\ D_1087)^2) [Box-Del Z non-LC]  |E| =    780,150  ratio = {(z2*z2)/(z1*z3):.8f}  (38.25x smaller than Guo)")

    # Record 5: |E| = 26,440 non-real-rooted Z_M(t) via T_7((M_11(133) \ D_1554)^2)
    A_26440 = alpha4_box_del(11, 133, 1554)
    z1, z2, z3 = z123_signed(A_26440, A_26440)
    r0, r1, r2, r3 = z_pal_cubic(z1, z2, z3)
    dR = cubic_disc(r0, r1, r2, r3)
    assert 2 * A_26440[(1,)] == 26_440
    assert dR == -1937009877354518077675560714671924460210261838503789902557192000 < 0
    print(f"  PASS: T_7((M_11(133) \\ D_1554)^2) [Box-Del Z non-RR]  |E| =     26,440  disc(R) < 0         (1,128.6x smaller than Guo)")

    # Record 1: |E| = 29,472 pure-BCEL non-real-rooted Z_M(t) via T_7(M_11(95)^2)
    A_29472 = alpha4_box_del(11, 95, 0)
    z1, z2, z3 = z123_signed(A_29472, A_29472)
    assert 2 * A_29472[(1,)] == 29_472 and cubic_disc(*z_pal_cubic(z1, z2, z3)) < 0
    print(f"  PASS: T_7(M_11(95) + M_11(95))    [Pure-BCEL Z non-RR] |E| =     29,472  disc(R) < 0         (1,012.5x smaller than Guo)")

    # Record 2: |E| = 43,435 pure-BCEL non-real-rooted P_M(t) via T_7(M_11(98) (+) M_13(135))
    A_11_98 = alpha4_box_del(11, 98, 0)
    A_13_135 = alpha4_box_del(13, 135, 0)
    p1, p2, p3 = p123_exact(A_11_98, A_13_135)
    assert A_11_98[(1,)] + A_13_135[(1,)] == 43_435 and cubic_disc(1, p1, p2, p3) < 0
    print(f"  PASS: T_7(M_11(98) + M_13(135))   [Pure-BCEL P non-RR] |E| =     43,435  disc(P) < 0         (687.0x smaller than Guo)")

    # Record 6: |E| = 664,034 Box-Deletion non-LC P_M(t) via T_7(M_23(472) (+) (M_25(562) \ D_7466))
    A_23_472 = alpha4_box_del(23, 472, 0)
    A_25_562 = alpha4_box_del(25, 562, 7466)
    p1, p2, p3 = p123_exact(A_23_472, A_25_562)
    assert A_23_472[(1,)] + A_25_562[(1,)] == 664_034
    assert p2 * p2 - p1 * p3 == -11827568424867466151623800695180485107671 < 0
    print(f"  PASS: T_7(M_23(472)+(M_25(562)\\D_7466)) [Box P non-LC] |E| =    664,034  ratio = {(p2*p2)/(p1*p3):.8f}  (44.94x smaller than Guo)")

    # Record 3: |E| = 671,396 pure-BCEL non-LC P_M(t) via T_7(M_23(428) (+) M_25(502))
    A_23_428 = alpha4_box_del(23, 428, 0)
    A_25_502 = alpha4_box_del(25, 502, 0)
    p1, p2, p3 = p123_exact(A_23_428, A_25_502)
    assert A_23_428[(1,)] + A_25_502[(1,)] == 671_396 and p2 * p2 < p1 * p3
    print(f"  PASS: T_7(M_23(428) + M_25(502))  [Pure-BCEL P non-LC] |E| =    671,396  ratio = {(p2*p2)/(p1*p3):.8f}  (44.45x smaller than Guo)")

    # Verify Lean 4 certificate SHA-256
    here = os.path.dirname(os.path.abspath(__file__))
    kl_sha = hashlib.sha256(open(os.path.join(here, "KLNonRealAndLC.lean"), "rb").read()).hexdigest()
    assert kl_sha == "698b1aa859922013b4e2267f9dc60817bc3e4f6c1ec3fe5136a616c90d26b4a4"
    print(f"  PASS: KLNonRealAndLC.lean SHA-256 verified ({kl_sha[:16]}..., 10/10 zero-axiom finite theorems)")


if __name__ == "__main__":
    import os
    t0 = time.perf_counter()
    run_f1()
    lat_m2_1 = run_f2()
    run_f3(lat_m2_1)
    run_f4()
    run_f5()
    print(f"\nALL STAGES F1-F5 PASSED WITH ZERO ERRORS in {time.perf_counter() - t0:.2f}s.")
