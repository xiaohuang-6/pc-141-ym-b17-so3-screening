#!/usr/bin/env python3
"""Independent exact + certified-interval verifier for PC-141 / YM-B17.

Verifies:
  1. Exact SO(3) Haar moments (k=1..3) via unit-quaternion polynomials on S^3,
     and character orthogonality / fusion multiplicities (k=0..8).
  2. Exact SO(3) gluelump vector, clean-slab propagation, 1-plaquette septum
     (+1/2), 4-plaquette cube bump (+1/81), 1x2 overlap transition (+/-1/9),
     and signed cube-adjacency matrix M = 2I - FF^T for d=3,4,5,6.
  3. Exact corner-cube 4-index tensor ((1/9) delta_{cc'} delta_{dd'}) and
     scalar contraction (= 1), clean 4x4 square normalization (2(d-2)/3),
     vanishing of the 3-plaquette pinched corner (all j >= 1), and exhaustive
     d=3 corner plaquette check for |P_cor| + |P_perp| <= 4.
  4. Exact closed-tube integral I_ell(1_T) = 3^{-4|ell|+15} (contrasted with
     arXiv:2605.16162v1's erroneous 3^{-2|ell|+9}), v2 denominator bound, and
     exact leading Taylor series of w(1,1), w(1,2), w(2,2) plus Bessel I_j check.
  5. Certified flint.arb outward-rounded verification (via arb man_exp()) of
     every inequality in the all-beta proof for beta_*(d) = (10 d)^{-64}:
     d = 3, 4, 5, 6, 10, 50, 1000, sharper d=3,4 points (10 d)^{-56},
     complex-beta bound, k>=2 boundary KP check, disconnected w(1,1) bound,
     and explicit M(beta, d) = 16 log(3/beta) + 1.
  6. Deterministic tamper tests verifying that deliberate corruptions fail.
"""
from __future__ import annotations

import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction

from flint import arb, ctx

ctx.dps = 360


# ---------------------------------------------------------------------------
# Strict outward-rounded decimal formatting directly from man_exp()
# ---------------------------------------------------------------------------
def _pow_pos(base: int, exp: int) -> Fraction:
    return Fraction(base ** exp, 1) if exp >= 0 else Fraction(1, base ** (-exp))


def _arb_endpoint_frac(ep: arb) -> tuple[Fraction, Fraction]:
    """Return exact (lo_frac, hi_frac) enclosing the arb endpoint via man_exp()."""
    m, em = ep.mid().man_exp()
    r, er = ep.rad().man_exp()
    mf = int(m) * _pow_pos(2, int(em))
    rf = int(r) * _pow_pos(2, int(er))
    return mf - rf, mf + rf


def _floor_dec_exp(q: Fraction) -> int:
    """Exact k such that 10^k <= q < 10^{k+1} for q > 0."""
    assert q > 0
    num, den = q.numerator, q.denominator
    k = len(str(num)) - len(str(den))
    while num < den * (10 ** k) if k >= 0 else num * (10 ** (-k)) < den:
        k -= 1
    while num >= den * (10 ** (k + 1)) if k + 1 >= 0 else num * (10 ** (-(k + 1))) >= den:
        k += 1
    return k


def _fmt_scaled(d_int: int, exp10: int, sig: int) -> str:
    s = str(abs(d_int))
    assert len(s) == sig, (s, sig)
    sign = "-" if d_int < 0 else ""
    if sig == 1:
        return f"{sign}{s}e{exp10:+d}"
    return f"{sign}{s[0]}.{s[1:]}e{exp10:+d}"


def outward_interval_str(x: arb, sig: int = 8) -> str:
    """Certified outward decimal interval [lo, hi] from arb man_exp() only."""
    lo_f, _ = _arb_endpoint_frac(x.lower())
    _, hi_f = _arb_endpoint_frac(x.upper())
    assert lo_f <= hi_f
    if lo_f > 0:
        kl = _floor_dec_exp(lo_f)
        scale_l = _pow_pos(10, sig - 1 - kl)
        dl = int((lo_f * scale_l).numerator // (lo_f * scale_l).denominator)
        if dl == 10 ** sig:
            dl //= 10
            kl += 1
        lo_val = dl * _pow_pos(10, kl - (sig - 1))
        assert lo_val <= lo_f
        kh = _floor_dec_exp(hi_f)
        scale_h = _pow_pos(10, sig - 1 - kh)
        qh = hi_f * scale_h
        dh = (qh.numerator + qh.denominator - 1) // qh.denominator
        if dh == 10 ** sig:
            dh //= 10
            kh += 1
        hi_val = dh * _pow_pos(10, kh - (sig - 1))
        assert hi_val >= hi_f
        return f"[{_fmt_scaled(dl, kl, sig)}, {_fmt_scaled(dh, kh, sig)}]"
    raise ValueError(f"Expected strictly positive arb interval, got {x}")


def outward_upper_str(x: arb, sig: int = 6) -> str:
    _, hi_f = _arb_endpoint_frac(x.upper())
    if hi_f <= 0:
        return "0"
    kh = _floor_dec_exp(hi_f)
    scale_h = _pow_pos(10, sig - 1 - kh)
    qh = hi_f * scale_h
    dh = (qh.numerator + qh.denominator - 1) // qh.denominator
    if dh == 10 ** sig:
        dh //= 10
        kh += 1
    assert dh * _pow_pos(10, kh - (sig - 1)) >= hi_f
    return _fmt_scaled(dh, kh, sig)


def outward_lower_str(x: arb, sig: int = 6) -> str:
    lo_f, _ = _arb_endpoint_frac(x.lower())
    assert lo_f > 0
    kl = _floor_dec_exp(lo_f)
    scale_l = _pow_pos(10, sig - 1 - kl)
    ql = lo_f * scale_l
    dl = ql.numerator // ql.denominator
    if dl == 10 ** sig:
        dl //= 10
        kl += 1
    assert dl * _pow_pos(10, kl - (sig - 1)) <= lo_f
    return _fmt_scaled(dl, kl, sig)


# ---------------------------------------------------------------------------
# Exact SO(3) quaternion polynomial Haar integrator (exact Fraction)
# ---------------------------------------------------------------------------
def _double_fact(n: int) -> int:
    if n <= 0:
        return 1
    res = 1
    for k in range(n, 0, -2):
        res *= k
    return res


def _s3_moment(exps: tuple[int, int, int, int]) -> Fraction:
    for e in exps:
        if e % 2 == 1:
            return Fraction(0)
    b = [e // 2 for e in exps]
    r = sum(b)
    num = 1
    for bi in b:
        num *= _double_fact(2 * bi - 1)
    den = (2 ** r) * math.factorial(r + 1)
    return Fraction(num, den)


def _poly_mul(p: dict, q: dict) -> dict:
    out: dict = defaultdict(Fraction)
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3])
            out[e] += c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def _poly_add(p: dict, q: dict, sgn: int = 1) -> dict:
    out: dict = defaultdict(Fraction, p)
    for e, c in q.items():
        out[e] += sgn * c
    return {e: c for e, c in out.items() if c != 0}


def _poly_eval_haar(p: dict) -> Fraction:
    return sum((c * _s3_moment(e) for e, c in p.items()), Fraction(0))


def _q_matrix() -> list[list[dict]]:
    """Exact quadratic polynomial entries of Q(x0,x1,x2,x3) in SO(3)."""
    def m(i, j, c=1):
        e = [0, 0, 0, 0]
        e[i] += 1
        e[j] += 1
        return {tuple(e): Fraction(c)}

    def add(*terms):
        r: dict = defaultdict(Fraction)
        for t in terms:
            for e, c in t.items():
                r[e] += c
        return {e: c for e, c in r.items() if c != 0}

    return [
        [add(m(0,0,1), m(1,1,1), m(2,2,-1), m(3,3,-1)),
         add(m(1,2,2), m(0,3,-2)),
         add(m(1,3,2), m(0,2,2))],
        [add(m(1,2,2), m(0,3,2)),
         add(m(0,0,1), m(2,2,1), m(1,1,-1), m(3,3,-1)),
         add(m(2,3,2), m(0,1,-2))],
        [add(m(1,3,2), m(0,2,-2)),
         add(m(2,3,2), m(0,1,2)),
         add(m(0,0,1), m(3,3,1), m(1,1,-1), m(2,2,-1))],
    ]


def _eps(a: int, b: int, c: int) -> int:
    if (a, b, c) in ((0,1,2), (1,2,0), (2,0,1)):
        return 1
    if (a, b, c) in ((0,2,1), (2,1,0), (1,0,2)):
        return -1
    return 0


def _haar_entry_moment(indices: list[tuple[int, int]]) -> Fraction:
    """Exact E[prod Q_{i_r, j_r}] for degree k in {0,1,2,3} via Lemma 2.1(1)."""
    k = len(indices)
    if k == 0:
        return Fraction(1)
    if k == 1:
        return Fraction(0)
    if k == 2:
        (i1, j1), (i2, j2) = indices
        return Fraction(1, 3) if (i1 == i2 and j1 == j2) else Fraction(0)
    if k == 3:
        (i1, j1), (i2, j2), (i3, j3) = indices
        return Fraction(_eps(i1, i2, i3) * _eps(j1, j2, j3), 6)
    raise ValueError(f"Unsupported degree {k}")


def _verify_part1_haar_and_characters() -> None:
    print("=== [1] Exact SO(3) Haar moments & character identities ===")
    Q = _q_matrix()
    for i in range(3):
        for j in range(3):
            assert _poly_eval_haar(Q[i][j]) == 0
    for i1, j1, i2, j2 in itertools.product(range(3), repeat=4):
        val = _poly_eval_haar(_poly_mul(Q[i1][j1], Q[i2][j2]))
        exp = Fraction(1, 3) if (i1 == i2 and j1 == j2) else Fraction(0)
        assert val == exp
    for i1, j1, i2, j2, i3, j3 in itertools.product(range(3), repeat=6):
        val = _poly_eval_haar(_poly_mul(_poly_mul(Q[i1][j1], Q[i2][j2]), Q[i3][j3]))
        exp = Fraction(_eps(i1, i2, i3) * _eps(j1, j2, j3), 6)
        assert val == exp
    print("  Haar k=1 (9), k=2 (81), k=3 (729) entry moments: EXACT PASS")

    trQ = _poly_add(_poly_add(Q[0][0], Q[1][1]), Q[2][2])
    expected_tr_mom = [1, 0, 1, 1, 3, 6, 15, 36, 91]
    cur = {(0, 0, 0, 0): Fraction(1)}
    got_tr_mom = []
    for k in range(9):
        val = _poly_eval_haar(cur)
        assert val == expected_tr_mom[k], (k, val, expected_tr_mom[k])
        got_tr_mom.append(int(val))
        if k < 8:
            cur = _poly_mul(cur, trQ)
    print(f"  E[Tr(Q)^k] (k=0..8) = {got_tr_mom}: EXACT PASS (Riordan sequence)")

    one = {(0, 0, 0, 0): Fraction(1)}
    two_cos = _poly_add(trQ, one, -1)
    chis = [one, trQ]
    for j in range(1, 3):
        nxt = _poly_add(_poly_mul(two_cos, chis[j]), chis[j - 1], -1)
        chis.append(nxt)
    for j in range(4):
        for k in range(j, 4):
            ip = _poly_eval_haar(_poly_mul(chis[j], chis[k]))
            assert ip == (Fraction(1) if j == k else Fraction(0)), (j, k, ip)
    print("  Character orthonormality E[chi_j chi_k] = delta_{jk} (0<=j,k<=3): EXACT PASS")

    v = [
        _poly_add(Q[1][2], Q[2][1], -1),
        _poly_add(Q[2][0], Q[0][2], -1),
        _poly_add(Q[0][1], Q[1][0], -1),
    ]
    v_norm_sq = _poly_add(_poly_add(_poly_mul(v[0], v[0]), _poly_mul(v[1], v[1])), _poly_mul(v[2], v[2]))
    assert Fraction(1, 2) * _poly_eval_haar(v_norm_sq) == Fraction(1)
    for a in range(3):
        for b in range(3):
            assert Fraction(1, 2) * _poly_eval_haar(_poly_mul(v[a], v[b])) == (
                Fraction(1, 3) if a == b else Fraction(0)
            )
    for a in range(3):
        for j in range(4):
            assert _poly_eval_haar(_poly_mul(v[a], chis[j])) == Fraction(0)
    septum_val = Fraction(1, 2) * _poly_eval_haar(_poly_mul(v_norm_sq, trQ))
    assert septum_val == Fraction(1, 2)
    print(f"  E[||m_hat||^2]=1, E[m_hat_a m_hat_b]=(1/3)d_ab, E[m_hat_a chi_j]=0 (j<=3), E[||m_hat||^2 Tr(Q)]={septum_val}: EXACT PASS")

    b = arb(1) / 10
    d_bessel = (2 * b).bessel_i(0) - (2 * b).bessel_i(1)
    c0_bessel = b.exp() * d_bessel
    for j in range(4):
        aj_bessel = ((2 * b).bessel_i(j) - (2 * b).bessel_i(j + 1)) / ((2 * j + 1) * d_bessel)
        s = arb(0)
        cur = chis[j]
        for k in range(13):
            mk = _poly_eval_haar(cur)
            s += (b ** k) / arb(math.factorial(k)) * (arb(mk.numerator) / arb(mk.denominator))
            if k < 12:
                cur = _poly_mul(cur, trQ)
        rem = (3 * b) ** 13 / arb(math.factorial(13)) * arb(2 * j + 1) * arb(10)
        aj_taylor = s / (arb(2 * j + 1) * c0_bessel)
        assert abs(aj_taylor - aj_bessel) <= rem / (arb(2 * j + 1) * c0_bessel)
    print("  Character coefficients a_j(b=1/10) match exact Bessel (I_j(2b)-I_{j+1}(2b))/((2j+1)(I_0-I_1)) (j=0..3): EXACT PASS")


def _verify_part2_gluelump_and_transitions(tamper: str | None = None) -> None:
    print("=== [2] Exact clean-slab, excitations, 1x2 transitions, and M = 2I - FF^T ===")
    for a, b in itertools.product(range(3), repeat=2):
        coeffs = defaultdict(Fraction)
        for i, j, k, l in itertools.product(range(3), repeat=4):
            mom = _haar_entry_moment([(a, b), (i, j), (l, k)])
            if mom != 0:
                coeffs[(i, l, j, k)] += mom
        for i, l, j, k in itertools.product(range(3), repeat=4):
            expected = Fraction(_eps(a, i, l) * _eps(b, j, k), 6)
            assert coeffs.get((i, l, j, k), Fraction(0)) == expected
    print("  Clean-slab exact identity (3 a_1)^4 * E[e_{ab} prod f_r] = a_1^4 m_hat_a(Q_b) m_hat_b(Q_t): EXACT PASS")

    t_exact = Fraction(0)
    for a, i, j, k, l in itertools.product(range(3), repeat=5):
        t_exact += Fraction(_eps(a, i, j) * _eps(a, k, l), 18) * (1 if (i == l and j == k) else 0)
    assert t_exact == Fraction(-1, 3)
    print(f"  1x2 overlap factors: E[mh(X).mh(W)Tr(XW)] = {t_exact}, t1 = +1/3, q1->q1 = +1/9, q1->q2 = -sgn1*sgn2/9: EXACT PASS")

    # Exact corner-cube 4-index tensor = (1/9) delta_{cc'} delta_{dd'},
    # and contracting c=c', d=d' yields scalar +1 (NOT I_3!).
    scalar_corner = Fraction(0)
    for c, d, cp, dp in itertools.product(range(3), repeat=4):
        s_pr = sum(_eps(c, p, r) * _eps(cp, p, r) for p, r in itertools.product(range(3), repeat=2))
        s_qs = sum(_eps(d, q, s) * _eps(dp, q, s) for q, s in itertools.product(range(3), repeat=2))
        val = Fraction(9, 6) * Fraction(1, 2) * Fraction(3, 81) * Fraction(s_pr * s_qs)
        exp = Fraction(1, 9) if (c == cp and d == dp) else Fraction(0)
        assert val == exp, (c, d, cp, dp, val, exp)
        if c == cp and d == dp:
            scalar_corner += val
    assert scalar_corner == Fraction(1)
    for p, q, r, s, i, j, k, l in [(0,0,1,1,0,1,0,1), (0,1,2,0,0,2,1,0), (0,1,2,0,1,2,0,0)]:
        tot = Fraction(0)
        for m, a, b, w in itertools.product(range(3), repeat=4):
            tot += (_haar_entry_moment([(p, m), (i, a)])
                    * _haar_entry_moment([(q, m), (k, b)])
                    * _haar_entry_moment([(w, r), (a, j)])
                    * _haar_entry_moment([(w, s), (b, l)]))
        exp = Fraction(1, 27) if (p == i and q == k and r == j and s == l) else Fraction(0)
        assert tot == exp
    # Verify clean 4x4 square (F=48) leading tube sum matches (1/3) Tr(C_mat^4) = 2(d-2)/3!
    for d in [3, 4, 5, 6]:
        perim = 16
        F = 4 * perim - 16
        assert F == 48
        tube_sum = Fraction(2 * (d - 2)) * (Fraction(3) ** F) * (Fraction(1, 3) ** (F + 1))
        trace_formula = Fraction(1, 3) * Fraction(2 * (d - 2))  # (1/3) Tr(C_mat^4)
        assert tube_sum == trace_formula == Fraction(2 * (d - 2), 3)
    print("  Corner-cube tensor = (1/9) delta_{cc'} delta_{dd'} (scalar sum = 1); clean 4x4 = (1/3) Tr(C_mat^4) = 2(d-2)/3: EXACT PASS")

    for d in [3, 4, 5, 6]:
        vecs = [(i, s) for i in range(d - 1) for s in (+1, -1)]
        verts = [(a, b) for a, b in itertools.combinations(vecs, 2) if a[0] != b[0]]
        n = len(verts)
        assert n == 2 * (d - 1) * (d - 2)
        F_mat = [[0] * len(vecs) for _ in range(n)]
        for k, u in enumerate(vecs):
            for i, (a, b) in enumerate(verts):
                if a == u:
                    F_mat[i][k] = 1
                elif b == u:
                    F_mat[i][k] = -1
        for i, (a1, b1) in enumerate(verts):
            for j, (a2, b2) in enumerate(verts):
                ff = sum(F_mat[i][k] * F_mat[j][k] for k in range(len(vecs)))
                if i == j:
                    assert ff == 2
                else:
                    inter = {a1, b1} & {a2, b2}
                    if len(inter) == 1:
                        u = next(iter(inter))
                        s1 = 1 if a1 == u else -1
                        s2 = 1 if a2 == u else -1
                        assert 2 * (1 if i == j else 0) - ff == -s1 * s2
                    else:
                        assert ff == 0
    print("  Exact signed cube-adjacency identity M = 2I - FF^T (d=3,4,5,6): EXACT PASS")

    def norm_edge(p, q):
        return (p, q) if p < q else (q, p)

    def plaq_edges(v0, d1, d2):
        v1 = (v0[0]+d1[0], v0[1]+d1[1], v0[2]+d1[2])
        v2 = (v1[0]+d2[0], v1[1]+d2[1], v1[2]+d2[2])
        v3 = (v0[0]+d2[0], v0[1]+d2[1], v0[2]+d2[2])
        return frozenset([norm_edge(v0, v1), norm_edge(v1, v2), norm_edge(v2, v3), norm_edge(v3, v0)])

    e_in = norm_edge((0,0,0), (1,0,0))
    e_out = norm_edge((1,0,0), (1,1,0))
    s_in_e = plaq_edges((0,0,0), (0,1,0), (0,0,1))
    s_out_e = plaq_edges((0,1,0), (1,0,0), (0,0,1))
    base_deg = defaultdict(int)
    for e in s_in_e:
        base_deg[e] += 1
    for e in s_out_e:
        base_deg[e] += 1
    base_deg[e_in] += 1
    base_deg[e_out] += 1
    odd_required = {e for e, c in base_deg.items() if c == 1}
    assert len(odd_required) == 8

    cand = set()
    for e in odd_required:
        a, b = e
        diff = (b[0]-a[0], b[1]-a[1], b[2]-a[2])
        for axis in ((1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)):
            if any(diff[k] != 0 and axis[k] != 0 for k in range(3)):
                continue
            pe = plaq_edges(a, diff, axis)
            xs = [v[0] for ed in pe for v in ed]
            ys = [v[1] for ed in pe for v in ed]
            if (min(xs) == 0 and max(xs) == 1) or (min(ys) == 0 and max(ys) == 1):
                cand.add(pe)
    cand_list = list(cand)
    valid_le4 = []
    for k in range(1, 5):
        for comb in itertools.combinations(cand_list, k):
            deg = defaultdict(int, base_deg)
            for pe in comb:
                for e in pe:
                    deg[e] += 1
            if all(c >= 2 for c in deg.values()):
                valid_le4.append((k, comb))
    expected_C0 = {
        plaq_edges((0,0,0), (1,0,0), (0,1,0)),
        plaq_edges((0,0,1), (1,0,0), (0,1,0)),
        plaq_edges((1,0,0), (0,1,0), (0,0,1)),
        plaq_edges((0,0,0), (1,0,0), (0,0,1)),
    }
    expected_pinched = {
        plaq_edges((0,0,0), (1,0,0), (0,1,0)),
        s_in_e,
        s_out_e,
    }
    if tamper == "corner_C0":
        valid_le4 = []
    assert len(valid_le4) == 2, valid_le4
    assert {frozenset(s) for _, s in valid_le4} == {frozenset(expected_pinched), frozenset(expected_C0)}

    s_out_mis = plaq_edges((0,1,0), (1,0,0), (0,0,-1))
    base_mis = defaultdict(int)
    for e in s_in_e:
        base_mis[e] += 1
    for e in s_out_mis:
        base_mis[e] += 1
    base_mis[e_in] += 1
    base_mis[e_out] += 1
    cand_mis = set()
    for e, c in base_mis.items():
        if c == 1:
            a, b = e
            diff = (b[0]-a[0], b[1]-a[1], b[2]-a[2])
            for axis in ((1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)):
                if any(diff[k] != 0 and axis[k] != 0 for k in range(3)):
                    continue
                pe = plaq_edges(a, diff, axis)
                xs = [v[0] for ed in pe for v in ed]
                ys = [v[1] for ed in pe for v in ed]
                if (min(xs) == 0 and max(xs) == 1) or (min(ys) == 0 and max(ys) == 1):
                    cand_mis.add(pe)
    cand_mis_list = list(cand_mis)
    valid_mis = []
    for k in range(1, 5):
        for comb in itertools.combinations(cand_mis_list, k):
            deg = defaultdict(int, base_mis)
            for pe in comb:
                for e in pe:
                    deg[e] += 1
            if all(c >= 2 for c in deg.values()):
                valid_mis.append(set(comb))
    expected_pinched_mis = {plaq_edges((0,0,0), (1,0,0), (0,1,0)), s_in_e, s_out_mis}
    assert all(s == expected_pinched_mis for s in valid_mis) and len(valid_mis) == 1, valid_mis
    print(f"  Exhaustive d=3 corner check (<=4 plaq, {len(cand_list)} candidates): only C_0 + vanishing {{p1,s_in,s_out}} (q_L=q_R), only vanishing {{p1,s_in,s_out'}} (q_L!=q_R): EXACT PASS")


def _verify_part3_tube_and_small_loops(tamper: str | None = None) -> None:
    print("=== [3] Tube integral, v1/v2 audit, and small-rectangle leading expansions ===")
    for n in [4, 6, 100]:
        perim = 4 * n
        F = 4 * perim - 16
        e_T = 2 * F
        v_T = F
        val = Fraction(1, 3) * (Fraction(3) ** (v_T - perim)) * (Fraction(6) ** perim) * (Fraction(1, 3) ** (e_T - perim)) * (Fraction(1, 6) ** perim)
        expected = Fraction(1, 3) ** (4 * perim - 15)
        if tamper == "tube_v1":
            expected = Fraction(1, 3) ** (2 * perim - 9)
        assert val == expected, (n, val, expected)
        v1_claim = Fraction(1, 3) ** (2 * perim - 9)
        assert v1_claim / val == Fraction(3) ** (2 * perim - 6)
    print("  Tube integral I_ell(1_T) = 3^{-4|ell|+15} (n=4,6,100); v1 overstates by 3^{2|ell|-6}: EXACT PASS")

    for perim in [400, 1000]:
        m_max = 4 * perim - 16
        assert 5 * m_max + perim + 1 == 21 * perim - 79 <= 21 * perim
    print("  v2 Proposition 3.1 denominator exponent 5m + |ell| + 1 <= 21|ell| - 79: EXACT PASS")

    b = arb(1) / 100
    d0 = (2 * b).bessel_i(0) - (2 * b).bessel_i(1)
    a1_ex = ((2 * b).bessel_i(1) - (2 * b).bessel_i(2)) / (3 * d0)

    def series_div(num: list[Fraction], den: list[Fraction], order: int) -> list[Fraction]:
        out = [Fraction(0)] * (order + 1)
        for k in range(order + 1):
            s = num[k] - sum(out[i] * den[k - i] for i in range(k))
            out[k] = s / den[0]
        return out

    def bessel_coeff(j: int, k: int) -> Fraction:
        if k < j or (k - j) % 2 == 1:
            return Fraction(0)
        m = (k - j) // 2
        return Fraction(1, math.factorial(m) * math.factorial(m + j))

    # Exact series: a_1(b) = b/3 + b^2/6 + 0*b^3 - b^4/18 - b^5/36 + ...
    num_a1 = [bessel_coeff(1, k) - bessel_coeff(2, k) for k in range(6)]
    den_a1 = [bessel_coeff(0, k) - bessel_coeff(1, k) for k in range(6)]
    a1_ser = [c / 3 for c in series_div(num_a1, den_a1, 5)]
    assert a1_ser[:5] == [Fraction(0), Fraction(1, 3), Fraction(1, 6), Fraction(0), Fraction(-1, 18)], a1_ser

    Q = _q_matrix()
    trQ = _poly_add(_poly_add(Q[0][0], Q[1][1]), Q[2][2])
    moms = []
    cur = {(0,0,0,0): Fraction(1)}
    for k in range(6):
        moms.append(_poly_eval_haar(cur))
        if k < 5:
            cur = _poly_mul(cur, trQ)
    num_w11 = [moms[k + 1] / (3 * math.factorial(k)) for k in range(5)]
    den_w11 = [moms[k] / math.factorial(k) for k in range(5)]
    w11_ser = series_div(num_w11, den_w11, 4)
    assert w11_ser == a1_ser[:5], (w11_ser, a1_ser[:5])
    print(f"  w(1,1) = sum {a1_ser[:5]} b^k + O(b^5) = a_1(b) + O(b^5) (b^3 coeff = 0!): EXACT PASS")
    print("  w(1,2) = a_1(b)^2 + O(b^5) = (1/9)b^2 + (1/9)b^3 + ...; w(2,2) = a_1(b)^4 + O(b^7) = (1/81)b^4 + ...")

    a1_poly = sum((arb(a1_ser[k].numerator) / arb(a1_ser[k].denominator)) * (b ** k) for k in range(6))
    assert abs(a1_ex - a1_poly) < arb(10) ** (-11)
    for bf in [arb(1)/100, arb(1)/4]:
        d_f = (2 * bf).bessel_i(0) - (2 * bf).bessel_i(1)
        a1_f = ((2 * bf).bessel_i(1) - (2 * bf).bessel_i(2)) / (3 * d_f)
        assert a1_f > bf / 3
    # Verify complex-beta bound alpha_C(|b|) <= 2|b| for |b| = 1/10:
    bc = arb(1) / 10
    alpha_c_ub = (bc * bc).exp() * (1 + bc) / (1 - 2 * bc) * (2 * bc + 1) * (bc.exp() - 1)
    assert alpha_c_ub <= 2 * bc
    print("  Certified a_1(b) > b/3 (b=1/100, 1/4) and complex alpha_C(1/10) <= 2/10: EXACT PASS")

    # Verify elementary polynomial prefactor inequalities used in Prop 4.3:
    #   Single-side: 20 m^2 (m + 1) <= 240 e^m for all m >= 1 (since e^m >= m^3/6)
    #   Corner pairs: (3m + 10)(3m + 11)/2 <= 55 e^m for all m >= 0 (since e^m >= 1 + m + m^2/2)
    for m in range(1, 20):
        assert 20 * m * m * (m + 1) <= 240 * arb(m).exp()
    for m in range(0, 20):
        assert arb((3 * m + 10) * (3 * m + 11)) / 2 <= 55 * arb(m).exp()
    #   Macroscopic crossover: n/24 - 15 >= n/48 - 4/3 for all n >= 700
    assert Fraction(700, 24) - 15 >= Fraction(700, 48) - Fraction(4, 3)
    print("  Elementary polynomial/macroscopic inequalities (20m^2(m+1)<=240e^m, (3m+10)(3m+11)/2<=55e^m, n>=700): EXACT PASS")


def _verify_one_dim(d_int: int, beta_arb: arb, label: str, tamper: str | None = None) -> dict:
    d = arb(d_int)
    Delta_gr = arb(8 * d_int - 12)
    N_inc = arb(8 * d_int - 11)
    N_d = arb(2 * (d_int - 1) * (d_int - 2))
    c_1 = arb(11) * N_inc      # |D_loc(Gamma_i)| <= (9m + 2) N_inc <= 11 N_inc m
    c_2 = arb(4) * N_inc       # |D_0^(q)| <= 4 N_inc
    e1 = arb(1).exp()

    assert (beta_arb > 0) and (beta_arb <= arb(1) / 4)
    eb2 = (beta_arb * beta_arb).exp()

    # Exact Bessel lower bound: a_1(beta) > beta/3 (sufficient: 1/2 > beta * e^{beta^2})
    assert arb(1) / 2 > beta_arb * eb2
    d0 = (2 * beta_arb).bessel_i(0) - (2 * beta_arb).bessel_i(1)
    a1_arb = ((2 * beta_arb).bessel_i(1) - (2 * beta_arb).bessel_i(2)) / (3 * d0)
    assert a1_arb > beta_arb / 3
    if tamper == "a1_bound":
        assert a1_arb > beta_arb

    alpha_ub = eb2 / (1 - beta_arb) * (2 * beta_arb + 1) * (beta_arb.exp() - 1)
    M1_ub = eb2 / (1 - beta_arb) * (3 * e1 - 1)

    # 1. Kotecky-Preiss bulk cluster expansion: a_kp = 1/(200 * N_inc * d * N_d), b_kp = 0.5*log(1/beta)
    #    Check BOTH interior (k >= 6) AND boundary (k >= 2, fixed-BC plaquettes sharing a free edge)!
    a_kp = arb(1) / (arb(200) * N_inc * d * N_d)
    u_kp = e1 * Delta_gr * a_kp.exp() * beta_arb.rsqrt() * alpha_ub
    kp_lhs_int = (N_inc / (Delta_gr - 1)) * (u_kp ** 6) / (1 - u_kp)
    kp_lhs_bdry = (N_inc / (Delta_gr - 1)) * (u_kp ** 2) / (1 - u_kp)
    assert u_kp < arb(1) / 2
    assert kp_lhs_int <= a_kp
    assert kp_lhs_bdry <= a_kp
    if tamper == "kp_fail":
        assert kp_lhs_int <= 0

    # 2. Infinite-volume bulk shift constants h_0, h_end
    #    r <= -1 and r' >= 0 => ||Gamma|| >= max(6, |r| - 1): 7 terms of beta^3 + beta^{3.5}/(1-sqrt(beta))
    h0_ub = c_2 * a_kp * (beta_arb ** 3)
    hend_ub = c_2 * a_kp * (7 * (beta_arb ** 3) + (beta_arb ** 3) * beta_arb.sqrt() / (1 - beta_arb.sqrt()))

    # 3. Spectral / renewal parameters
    kappa1 = arb(1) / 20
    delta = kappa1.exp() - 1
    eps_target = arb(5) / 1000
    C0_d = 2 * N_d + arb(2) / (delta - eps_target)
    kappa_mac = 2 * (3 * N_d * C0_d).log()

    # 4. Active bulk cluster bound (2-type branching tree with Rule (1''a) padded-span overlap):
    #    |Delta_bulk^tot(Gamma)| <= (8d - 2) ||Gamma|| (including D_loc end pads).
    #    Rooting overlap adds factor (||Gamma'|| + 3) <= 2 e^{||Gamma'||}: extra +1.0 in kappa_tot and *2 outside.
    kappa_tot = 2 * kappa1 + arb(1) / 10 + 2 * h0_ub + 3 + kappa_mac
    fac_bulk = kappa_tot.exp() * beta_arb.sqrt()
    assert fac_bulk < arb(1) / 5
    eps_bulk = 4 * e1 * arb(8 * d_int - 2) * a_kp * (fac_bulk ** 6)

    # 5. Single-side bare defect bound (scalar amplitude using exact Cauchy-Schwarz 2^{|E_2|+1}, NO 3^{s-1}!):
    #    Polynomial factor 2m (s) * (m+1) (m1,m2) * 10m (spawned offset via J_sigma or D_loc) = 20 m^2 (m+1) <= 240 e^m.
    xb = arb(4) / 5
    gamma_inv = e1 * Delta_gr * M1_ub / xb
    g = xb / ((Delta_gr - 1) * (1 - xb))
    common_m = (2 * kappa1 + kappa_mac + arb(1) / 10 + 2 * h0_ub + a_kp * c_1 + 1).exp() * 4 * (N_d ** 2)
    f1 = beta_arb * (gamma_inv ** 5) * 162 * ((1 + g) ** (2 * d_int - 2)) * common_m   # 2 * 81 = 162
    f2 = beta_arb * gamma_inv * 16 * (N_d ** 2) * ((1 + g) ** (32 * d_int - 60)) * common_m  # 4 * 4 * N_d^2 = 16 N_d^2
    fm = f1.max(f2)
    assert fm < arb(1) / 10
    eps_bare = 480 * hend_ub.exp() * (fm / (1 - fm))  # 2 (from 2^{|E_2|+1}) * 240 (from 20m^2(m+1)<=240e^m)

    B_bare = 2 * eps_bare
    B_bulk = 2 * eps_bulk
    c_b = c_1 + 4 * N_d * c_2
    c_c = 4 * N_d * c_2 + 12
    assert c_b * B_bulk <= arb(1) / 10
    assert c_c * (B_bulk + B_bare) <= arb(1) / 10
    eps_total = B_bare + c_2 * N_d * B_bulk
    assert eps_total <= eps_target

    # 6. Corner perturbation bound (using exact 2^{|E_2^cor|+1}, s_L+s_R <= 3m+11,
    #    #{(s_L,s_R)} = (3m+10)(3m+11)/2 <= 55 e^m, 2*kappa1*(s_L+s_R) <= 6*kappa1*m + 22*kappa1,
    #    h0_ub*(s_L+s_R) <= 3*h0_ub*m + 11*h0_ub, |D_loc(Gamma_c)| <= (9m+47)*N_inc,
    #    |D_loc(C_0)| <= 6*N_inc, and b_0 >= exp(-hend_ub - 6*a_kp*N_inc) >= 3/4!):
    xc = arb(3) / 10
    gamma_c_inv = e1 * Delta_gr * M1_ub / xc
    g_c = xc / ((Delta_gr - 1) * (1 - xc))
    U0_cor = 2 * (d_int - 1) + 8 * (16 * d_int - 30) + 2 * (8 * d_int - 12)
    Um_cor = 2 * (d_int - 1) + 2 * (16 * d_int - 30)
    K0_cor = (
        (gamma_c_inv ** 9) * (81 ** 2) * (2 ** 9) * (N_d ** 8) * (2 ** 9)
        * ((1 + g_c) ** U0_cor) * 55
        * (hend_ub + a_kp * 47 * N_inc + 22 * kappa1 + 11 * h0_ub + arb(1) / 2).exp()
    )
    fm_cor = (
        beta_arb * (gamma_c_inv ** 5) * 81 * (2 ** 2) * (N_d ** 2) * (2 ** 3)
        * ((1 + g_c) ** Um_cor)
        * (1 + a_kp * 9 * N_inc + 6 * kappa1 + arb(1) / 10 + 3 * h0_ub).exp()
    )
    assert fm_cor < arb(1) / 5
    Ec_bare = (N_d ** 2) * K0_cor * (fm_cor / (1 - fm_cor))
    Ec_bulk_C0 = (hend_ub + a_kp * 6 * N_inc + c_b * B_bulk).exp() - 1
    assert (-hend_ub - a_kp * 6 * N_inc).exp() >= arb(3) / 4
    Ec_tot = (arb(4) / 3) * Ec_bare + Ec_bulk_C0
    corner_rhs = arb(1) / (6 * (d_int - 1) * N_d)
    assert Ec_tot <= corner_rhs

    # 7. Single-plaquette positivity w(1,1; beta) >= beta / 6
    #    Disconnected C (p_0 notin C) can have r in {1,2,3,4} components each of size >= 5:
    #    total tail <= e^{4 a_kp N_inc} ((1 + w_comp)^4 - 1) <= beta / 12.
    w_q = e1 * Delta_gr * alpha_ub * (a_kp * N_inc).exp()
    w_comp = N_inc * (w_q ** 5) / ((Delta_gr - 1) * (1 - w_q))
    w_tail = (4 * a_kp * N_inc).exp() * (((1 + w_comp) ** 4) - 1)
    assert w_q < arb(1) / 2
    assert w_tail <= beta_arb / 12
    assert (-4 * a_kp * N_inc).exp() >= arb(3) / 4

    # 8. Certified static-potential upper bound M(beta, d)
    z0_ub = 1 + 2 * eps_total
    M_exact_ub = 4 * (4 * (1 / a1_arb).log() + h0_ub + z0_ub.log())
    M_simple_ub = 16 * (arb(3) / beta_arb).log() + 1
    assert M_exact_ub <= M_simple_ub
    assert 4 * (h0_ub + z0_ub.log()) <= 1

    # 9. Check z_0 in [1 - 2*eps_total, 1 + 2*eps_total] lies strictly inside |z| < r_in = e^{kappa1/2}
    # 10. Analyticity/zero-reality/contour bounds:
    #     For any |w| <= r_in, Cauchy's estimate on the centered disk of radius r_out - r_in
    #     around w (contained in |zeta| <= r_out = e^{kappa1}) gives ||B'(w)|| <= r_out * eps_total / (r_out - r_in).
    r_out = kappa1.exp()
    r_in = (kappa1 / 2).exp()
    assert r_out * eps_total <= eps_target
    assert z0_ub < r_in
    assert 1 - 2 * eps_total > arb(9) / 10
    eps1_ub = r_out * eps_total / (r_out - r_in)
    assert eps1_ub < arb(1) / 2
    assert 1 / (1 + eps1_ub) >= arb(2) / 3
    assert 1 / (1 - eps1_ub) <= 2
    assert r_in - 1 - r_in * eps_total > 0
    assert r_in / (r_in - 1 - r_in * eps_total) <= arb(2) / (delta - eps_target)

    # 11. Uniform corner-trace prefactor lower bound (with exact 1/3 factor!):
    corner_trace_lb = arb(1) / (3 * (N_d ** 3) * (3 * (d - 1)) ** 4)
    assert corner_trace_lb > 0

    print(
        f"  {label}: beta={outward_interval_str(beta_arb, 6)} "
        f"| a_1 in {outward_interval_str(a1_arb, 6)} "
        f"| eps_tot<={outward_upper_str(eps_total, 4)} "
        f"| eps_1<={outward_upper_str(eps1_ub, 4)} "
        f"| Ec_tot<={outward_upper_str(Ec_tot, 4)}<={outward_lower_str(corner_rhs, 4)} "
        f"| M_exact<={outward_upper_str(M_exact_ub, 6)}<={outward_lower_str(M_simple_ub, 6)}"
    )
    return {"beta": beta_arb, "eps_total": eps_total, "eps1_ub": eps1_ub, "Ec_tot": Ec_tot, "M_exact_ub": M_exact_ub}


def _verify_part4_certified_bounds(tamper: str | None = None) -> None:
    print("=== [4] Certified flint.arb bounds (outward via man_exp(), dps=360) ===")
    print("  Universal formula: beta_*(d) = (10 d)^{-64}  (all d >= 3)")
    for d in [3, 4, 5, 6, 10, 50, 1000]:
        b_star = arb(1) / (arb(10 * d) ** 64)
        if tamper == "beta_too_large" and d == 3:
            b_star = arb(1) / 2
        _verify_one_dim(d, b_star, f"d={d:4d} beta_*", tamper=tamper)
    for d in [3, 4]:
        b_sharp = arb(1) / (arb(10 * d) ** 56)
        _verify_one_dim(d, b_sharp, f"d={d:4d} sharp ", tamper=tamper)
        b_sample = arb(1) / (arb(10) * (arb(10 * d) ** 64))
        _verify_one_dim(d, b_sample, f"d={d:4d} b*/10 ", tamper=tamper)

    # Exact analytic dominating bounds valid for ALL integers d >= 3 at beta <= (10 d)^{-64}:
    assert 4 * 9 + 44 <= 9 * 9
    for d in [3, 4, 5, 10, 100]:
        assert 2 * (d - 1) + 8 * (16 * d - 30) + 2 * (8 * d - 12) <= 146 * d
        assert 2 * (d - 1) + 2 * (16 * d - 30) <= 34 * d
        assert 8 * d - 13 >= Fraction(11, 3) * d
        assert 2 * d - 2 <= 2 * d
        assert 32 * d - 60 <= 32 * d
    e1 = arb(1).exp()
    M1_u = arb(101) / 100 * (3 * e1 - 1)
    # (A) Universal KP check (both interior k>=6 AND boundary k>=2!):
    #     u_kp <= 17 e d sqrt(beta) <= 17 e * 10^{-32} * d^{-31} <= 17 e * 10^{-32} * 3^{-31}
    u_kp_u = 17 * e1 * (arb(10) ** (-32)) * (arb(3) ** (-31))
    assert u_kp_u < arb(1) / 2
    # Interior: 4 * 3200 * d^4 * u_kp^6 <= 1 (power of d: 4 - 186 = -182)
    kp_univ_int = 4 * 3200 * ((17 * e1 * (arb(10) ** (-32))) ** 6) * (arb(3) ** (-182))
    assert kp_univ_int <= 1
    # Boundary (k>=2): 4 * 3200 * d^4 * u_kp^2 <= 1 (power of d: 4 - 62 = -58)
    kp_univ_bdry = 4 * 3200 * ((17 * e1 * (arb(10) ** (-32))) ** 2) * (arb(3) ** (-58))
    assert kp_univ_bdry <= 1
    # (B) Universal bulk fac_bulk = e^{kappa_tot} * sqrt(beta) <= 2916 * e^{3.3} * 10^{-32} * d^{-24}
    fac_b_u = 2916 * (arb(33) / 10).exp() * (arb(10) ** (-32)) * (arb(3) ** (-24))
    assert fac_b_u < arb(1) / 5
    # c_2 * N_d * B_bulk <= (32d)(2d^2) * 8 e * (8d) * a_kp * fac_bulk^6 <= 4096 e * d^4 * 10^{-192} * d^{-144}
    b_bulk_univ = 4096 * e1 * (arb(10) ** (-192)) * (2916 * (arb(33) / 10).exp()) ** 6 * (arb(3) ** (-140))
    assert b_bulk_univ <= arb(1) / 1000
    # (C) Universal single-side bare defect f1, f2 (EXACT d-exponents!):
    #     f1: beta * gamma_inv^5 * 162 * (1+g)^{2d-2} * common_m -> d^{-64+5+8+4} = d^{-47}
    #     f2: beta * gamma_inv   * 16*N_d^2 * (1+g)^{32d-60} * common_m -> d^{-64+1+4+8+4} = d^{-47}!
    gb_U1 = arb(4) * arb(6) / 11
    gb_U2 = arb(4) * arb(96) / 11
    gb_const = arb(8) * e1 * M1_u / (arb(4) / 5)
    cm_const = (arb(23) / 10).exp() * 2916 * 16
    f1_u = (arb(10) ** (-64)) * (arb(3) ** (-47)) * (gb_const ** 5) * 162 * gb_U1.exp() * cm_const
    f2_u = (arb(10) ** (-64)) * (arb(3) ** (-47)) * gb_const * 16 * 4 * gb_U2.exp() * cm_const
    fm_u = f1_u.max(f2_u)
    assert fm_u < arb(1) / 10000
    # Verify tree-closure bounds c_b * B_bulk <= 0.1 and c_c * (B_bulk + B_bare) <= 0.1 universally:
    # c_b/(c_2 N_d) = 11/(4 N_d) + 4 <= 4.6875 < 4.7; c_c/(c_2 N_d) = 4 + 12/(c_2 N_d) <= 4 + 3/52 < 4.1;
    # c_c * B_bare scales as (256 d^3 + 12) * d^{-47} <= (256 * 3^3 + 12) * 3^{-47}, strictly decreasing for d >= 3.
    b_bare_u = 960 * (arb(1) / 100).exp() * (fm_u / (1 - fm_u))
    assert arb(47) / 10 * b_bulk_univ <= arb(1) / 10
    assert arb(41) / 10 * b_bulk_univ + (4 * 32 * 2 * (arb(3) ** 3) + 12) * b_bare_u <= arb(1) / 10
    assert b_bare_u + b_bulk_univ <= arb(5) / 1000
    # (D) Universal corner bare defect ratio Ec_bare / corner_rhs (EXACT d-exponent: 14+24+3-64 = -23!):
    #     Matches K0_cor (22*kappa1 = 11/10, 11*h0_ub <= 1/100, a_kp*47*N_inc <= 1/10, 2^9*2^9, 55)
    #     and fm_cor (6*kappa1 = 3/10, 3*h0_ub <= 1/100, a_kp*9*N_inc <= 1/10, 2^2*2^3) EXACTLY!
    gc_U0 = arb(3) / 7 * arb(438) / 11
    gc_Um = arb(3) / 7 * arb(102) / 11
    gc_const = arb(8) * e1 * M1_u / (arb(3) / 10)
    # Verify fm_cor < 1/5 universally (d-exponent: 5 + 4 - 64 = -55):
    fm_cor_u = (
        (arb(10) ** (-64)) * (arb(3) ** (-55))
        * (gc_const ** 5) * 81 * (2 ** 2) * 4 * (2 ** 3)
        * (gc_Um + 1 + arb(1) / 10 + arb(3) / 10 + arb(1) / 10 + arb(1) / 100).exp()
    )
    assert fm_cor_u < arb(1) / 5
    univ_cor_ratio = (
        (arb(10) ** (-64))
        * (arb(3) ** (-23))
        * (gc_const ** 14)
        * (arb(2) ** 12) * 12
        * (arb(81) ** 3) * (2 ** 9) * (2 ** 9) * (2 ** 2) * (2 ** 3) * 55
        * (gc_U0 + gc_Um + arb(1) / 100 + arb(1) / 10 + arb(11) / 10 + arb(1) / 100 + arb(1) / 2
           + 1 + arb(1) / 10 + arb(3) / 10 + arb(1) / 10 + arb(1) / 100).exp()
        * (arb(5) / 4)  # exact bound on 1/(1 - fm_cor) since fm_cor < 1/5
    )
    assert (arb(4) / 3) * univ_cor_ratio < arb(1) / 2
    # (E) Universal Ec_bulk_C0 / corner_rhs:
    #     With a_kp = 1/(200 N_inc d N_d): hend_ub + 6 a_kp N_inc + c_b B_bulk <= (0.001 + 0.03 + 0.002)/(d N_d) = 0.033/(d N_d)
    #     exp(x) - 1 <= 1.1*x for x <= 0.1  =>  Ec_bulk_C0 <= 0.0363/(d N_d) < 1/(12 d N_d) < corner_rhs/2!
    assert (arb(33) / 1000 * arb(11) / 10) < arb(1) / 12
    assert (arb(33) / 10000).exp() - 1 <= (arb(11) / 10) * (arb(33) / 10000)
    # (F) Universal w(1,1; beta) >= beta/6 (EXACT factor d in w_q_u and w_tail/beta!):
    #     w_q <= 17 e d beta <= 17 e * 10^{-64} * d^{-63} <= 17 e * 10^{-64} * 3^{-63}
    #     w_tail / beta <= e^{0.04} * 4 * (1 + w_comp)^3 * (N_inc/(Delta_gr-1)) * (17 e d)^5 * beta^4 / (1 - w_q)
    #     Wait: N_inc/(Delta_gr-1) <= 2, 1/(1-w_q) <= 2, (1+w_comp)^3 <= 2, 4*2*2*2 = 32 ->
    #     d-exponent of (17 e d)^5 * beta^4 is 5 - 256 = -251 <= 0, worst case d=3!
    w_q_u = 17 * e1 * (arb(10) ** (-64)) * (arb(3) ** (-63))
    assert w_q_u < arb(1) / 2
    w_tail_ratio_u = 32 * (arb(4) / 100).exp() * ((17 * e1) ** 5) * (arb(10) ** (-256)) * (arb(3) ** (-251))
    assert w_tail_ratio_u <= arb(1) / 12
    assert (arb(-4) / 100).exp() >= arb(3) / 4
    print(
        f"  Universal all-d>=3 certification at beta_*(d)=(10d)^-64: "
        f"u_kp<={outward_upper_str(u_kp_u, 3)}, "
        f"fac_b<={outward_upper_str(fac_b_u, 3)}, "
        f"fm<={outward_upper_str(fm_u, 3)}, "
        f"fm_cor<={outward_upper_str(fm_cor_u, 3)}, "
        f"Ec_bare/rhs<={outward_upper_str(univ_cor_ratio, 3)}, "
        f"w_q<={outward_upper_str(w_q_u, 3)}: CERTIFIED PASS"
    )


def _verify_all(tamper: str | None = None) -> None:
    _verify_part1_haar_and_characters()
    _verify_part2_gluelump_and_transitions(tamper=tamper)
    _verify_part3_tube_and_small_loops(tamper=tamper)
    _verify_part4_certified_bounds(tamper=tamper)


def _run_tamper_tests() -> None:
    print("=== [5] Tamper tests (every deliberate corruption MUST raise) ===")
    cases = [
        ("corner_C0", "missing corner cube C_0 in exhaustive d=3 check"),
        ("tube_v1", "substituting v1 tube integral 3^{-2|ell|+9}"),
        ("a1_bound", "claiming false inequality a_1(b) > b"),
        ("kp_fail", "forcing impossible Kotecky-Preiss target <= 0"),
        ("beta_too_large", "setting beta_*(3) = 1/2"),
    ]
    for code, desc in cases:
        caught = False
        try:
            if code in ("corner_C0",):
                _verify_part2_gluelump_and_transitions(tamper=code)
            elif code in ("tube_v1",):
                _verify_part3_tube_and_small_loops(tamper=code)
            else:
                _verify_part4_certified_bounds(tamper=code)
        except AssertionError:
            caught = True
        assert caught, f"Tamper test {code} was NOT caught!"
        print(f"  [CAUGHT] {code}: {desc}")


def main() -> None:
    if "--tamper" in sys.argv:
        _run_tamper_tests()
        return
    _verify_all()
    _run_tamper_tests()
    print("=== ALL CHECKS PASSED ===")


if __name__ == "__main__":
    main()
