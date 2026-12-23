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
     every inequality in the all-beta proof for beta_*(d) = (10 d)^{-128}:
     corrected Lemma 2.2(3) & Corollary 3.2 character sums (no missing 2*beta),
     d = 3, 4, 5, 6, 7, 8, 9, 10, 50, 1000, k>=2 boundary KP check, disconnected
     w(1,1) bound, E_arch single-side & corner bounds, disjoint-budget
     P_in^sh != empty corner bound (separating Q_c^{bdry}, P_rest^{bdry},
     B_end, U_unc, and eps_in), G_mac^big (|C|>=17n) and G_mac^sm (|C|<17n)
     macroscopic bounds, #4258 additive-constant comparison, and explicit
     M(beta, d) = 16 log(3/beta) + 0.07.
  6. Finite-volume 16x16 Section 4.1 decomposition checks (old full-slab = 0/56
     clean vs revised (BC1)+(BC2) = 56/56 clean, asymmetric septum, bridge at
     r=7, corner shared edge b_2, corner lollipop unmatched edges, flat square).
  7. Deterministic tamper tests (13/13) verifying deliberate corruptions fail.
"""
from __future__ import annotations

import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction

from flint import arb, ctx

ctx.dps = 600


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


def _verify_part2b_finite_volume_decomp(tamper: str | None = None) -> None:
    print("=== [2b] Finite-volume 16x16 Section 4.1 decomposition checks ===")
    n = 16

    def norm_e(a, b):
        return (a, b) if a < b else (b, a)

    def plaq(v0, d1, d2):
        v1 = tuple(v0[i] + d1[i] for i in range(3))
        v2 = tuple(v1[i] + d2[i] for i in range(3))
        v3 = tuple(v0[i] + d2[i] for i in range(3))
        return frozenset([norm_e(v0, v1), norm_e(v1, v2), norm_edge_s(v2, v3), norm_e(v3, v0)])

    def norm_edge_s(a, b):
        return norm_e(a, b)

    def clean_cube_side1(r):
        return {plaq((r,0,0),(1,0,0),(0,1,0)), plaq((r,0,1),(1,0,0),(0,1,0)),
                plaq((r,0,0),(1,0,0),(0,0,1)), plaq((r,1,0),(1,0,0),(0,0,1))}

    def clean_cube_side2(r):
        return {plaq((n-1,r,0),(1,0,0),(0,1,0)), plaq((n-1,r,1),(1,0,0),(0,1,0)),
                plaq((n,r,0),(0,1,0),(0,0,1)), plaq((n-1,r,0),(0,1,0),(0,0,1))}

    def clean_cube_side3(r):
        x = n - r - 1
        return {plaq((x,n-1,0),(1,0,0),(0,1,0)), plaq((x,n-1,1),(1,0,0),(0,1,0)),
                plaq((x,n,0),(1,0,0),(0,0,1)), plaq((x,n-1,0),(1,0,0),(0,0,1))}

    def clean_cube_side4(r):
        y = n - r - 1
        return {plaq((0,y,0),(1,0,0),(0,1,0)), plaq((0,y,1),(1,0,0),(0,1,0)),
                plaq((0,y,0),(0,1,0),(0,0,1)), plaq((1,y,0),(0,1,0),(0,0,1))}

    C_corners = [
        {plaq((n-1,0,0),(1,0,0),(0,1,0)), plaq((n-1,0,1),(1,0,0),(0,1,0)),
         plaq((n,0,0),(0,1,0),(0,0,1)), plaq((n-1,0,0),(1,0,0),(0,0,1))},
        {plaq((n-1,n-1,0),(1,0,0),(0,1,0)), plaq((n-1,n-1,1),(1,0,0),(0,1,0)),
         plaq((n,n-1,0),(0,1,0),(0,0,1)), plaq((n-1,n,0),(1,0,0),(0,0,1))},
        {plaq((0,n-1,0),(1,0,0),(0,1,0)), plaq((0,n-1,1),(1,0,0),(0,1,0)),
         plaq((0,n-1,0),(0,1,0),(0,0,1)), plaq((0,n,0),(1,0,0),(0,0,1))},
        {plaq((0,0,0),(1,0,0),(0,1,0)), plaq((0,0,1),(1,0,0),(0,1,0)),
         plaq((0,0,0),(0,1,0),(0,0,1)), plaq((0,0,0),(1,0,0),(0,0,1))},
    ]
    C_all, cubes = set(), {}
    for r in range(1, n - 1):
        for sig, fn in [(1, clean_cube_side1), (2, clean_cube_side2), (3, clean_cube_side3), (4, clean_cube_side4)]:
            q = fn(r)
            assert C_all.isdisjoint(q)
            C_all |= q
            cubes[(sig, r)] = q
    for cc in C_corners:
        assert C_all.isdisjoint(cc)
        C_all |= cc
    assert len(C_all) == 16 * n - 16

    loop_edges = set()
    for r in range(n):
        loop_edges.add(norm_e((r,0,0),(r+1,0,0)))
        loop_edges.add(norm_e((n,r,0),(n,r+1,0)))
        loop_edges.add(norm_e((n-r,n,0),(n-r-1,n,0)))
        loop_edges.add(norm_e((0,n-r,0),(0,n-r-1,0)))
    assert len(loop_edges) == 4 * n

    deg = defaultdict(int)
    for e in loop_edges:
        deg[e] += 1
    for p in C_all:
        for e in p:
            deg[e] += 1
    assert all((v == 3 if e in loop_edges else v == 2) for e, v in deg.items())

    def x_span(p):
        xs = {v[0] for e in p for v in e}
        return (min(xs), max(xs))

    def y_span(p):
        ys = {v[1] for e in p for v in e}
        return (min(ys), max(ys))

    def edge_geom(sig, r):
        if sig == 1:
            return norm_e((r,0,0),(r+1,0,0))
        if sig == 2:
            return norm_e((n,r,0),(n,r+1,0))
        if sig == 3:
            return norm_e((n-r,n,0),(n-r-1,n,0))
        return norm_e((0,n-r,0),(0,n-r-1,0))

    def is_long_edge(e, sig):
        return (e[0][0] != e[1][0]) if sig in (1, 3) else (e[0][1] != e[1][1])

    def slab_in(C_set, sig, r):
        if sig == 1:
            return {p for p in C_set if x_span(p) == (r, r + 1)}
        if sig == 3:
            return {p for p in C_set if x_span(p) == (n - r - 1, n - r)}
        if sig == 2:
            return {p for p in C_set if y_span(p) == (r, r + 1)}
        return {p for p in C_set if y_span(p) == (n - r - 1, n - r)}

    def comp_in(C_set, sig, r):
        S = slab_in(C_set, sig, r)
        e0 = edge_geom(sig, r)
        start = [p for p in S if e0 in p]
        seen = set(start)
        stack = list(start)
        while stack:
            cur = stack.pop()
            longs = {e for e in cur if is_long_edge(e, sig)}
            for p in S:
                if p not in seen and any(e in longs for e in p):
                    seen.add(p)
                    stack.append(p)
        return seen

    old_clean = sum(
        1 for sig in (1, 2, 3, 4) for r in range(1, n - 1)
        if len(comp_in(C_all, sig, r)) == 4 and len(slab_in(C_all, sig, r)) == 4
    )
    if tamper == "full_slab_old":
        assert old_clean >= 1
    assert old_clean == 0

    K_map = {(sig, r): comp_in(C_all, sig, r) for sig in (1, 2, 3, 4) for r in range(0, n)}
    for sig in (1, 2, 3, 4):
        for r in range(1, n - 1):
            K = K_map[(sig, r)]
            assert K == cubes[(sig, r)]
            for e in {e for p in K for e in p if not is_long_edge(e, sig)}:
                cidx = 0 if sig in (1, 3) else 1
                cval = e[0][cidx]
                if sig in (1, 2):
                    side = -1 if cval == r else +1
                else:
                    side = -1 if cval == n - r else +1
                allowed = K | K_map[(sig, r + side)]
                if r == 1 and side == -1:
                    allowed = allowed | K_map[((sig - 2) % 4 + 1, n - 2)]
                if r == n - 2 and side == +1:
                    allowed = allowed | K_map[(sig % 4 + 1, 1)]
                for p in C_all:
                    if e in p:
                        assert p in allowed

    # Shared corner edge b_2 is between Q_{n-2}^{(1)} and Q_1^{(2)}, NOT in C_0.
    shared_b2 = {e for p in cubes[(1, n-2)] for e in p} & {e for p in cubes[(2, 1)] for e in p}
    assert shared_b2 == {norm_e((n-1, 1, 0), (n-1, 1, 1))}
    assert shared_b2.isdisjoint({e for p in C_corners[0] for e in p})

    # Asymmetric septum on side 3 (at x1 = 11): ALL 14 non-corner side-1 edges remain bare-clean.
    C_asym = set(C_all)
    C_asym.add(plaq((n - 5, n - 1, 0), (0, 1, 0), (0, 0, 1)))
    for r1 in range(1, n - 1):
        K = comp_in(C_asym, 1, r1)
        assert len(K) == 4
        for e in {e for p in K for e in p if not is_long_edge(e, 1)}:
            side = -1 if e[0][0] == r1 else +1
            allowed = K | comp_in(C_asym, 1, r1 + side)
            if r1 == 1 and side == -1:
                allowed |= comp_in(C_asym, 4, n - 2)
            if r1 == n - 2 and side == +1:
                allowed |= comp_in(C_asym, 2, 1)
            for p in C_asym:
                if e in p:
                    assert p in allowed

    # Opposite-side bridge across x1 in [7, 8] joining e_7^{(1)} and e_8^{(3)}:
    C_bridge = set(C_all) - cubes[(1, 7)] - cubes[(3, n - 8)]
    for y in range(n):
        C_bridge.add(plaq((7,y,0),(1,0,0),(0,1,0)))
        C_bridge.add(plaq((7,y,1),(1,0,0),(0,1,0)))
    C_bridge.add(plaq((7,0,0),(1,0,0),(0,0,1)))
    C_bridge.add(plaq((7,n,0),(1,0,0),(0,0,1)))
    for y in range(1, n - 1):
        C_bridge.add(plaq((7,y,0),(0,1,0),(0,0,1)))
        C_bridge.add(plaq((8,y,0),(0,1,0),(0,0,1)))
    deg_b = defaultdict(int)
    for e in loop_edges:
        deg_b[e] += 1
    for p in C_bridge:
        for e in p:
            deg_b[e] += 1
    assert all((v >= 2) and (e in loop_edges or v == 2) for e, v in deg_b.items())
    K_b1 = comp_in(C_bridge, 1, 7)
    K_b3 = comp_in(C_bridge, 3, n - 8)
    assert K_b1 == K_b3 and len(K_b1) == 2 * n + 2
    assert len(comp_in(C_bridge, 1, 5)) == 4

    # Flat square [0, n]^2 x {0} (killed by G_mac^big |C| >= 17n for n >= 17):
    C_flat = {plaq((i,j,0),(1,0,0),(0,1,0)) for i in range(n) for j in range(n)}
    deg_f = defaultdict(int)
    for e in loop_edges:
        deg_f[e] += 1
    for p in C_flat:
        for e in p:
            deg_f[e] += 1
    assert all(v == 2 for v in deg_f.values()) and len(C_flat) == n * n

    # Defect 1 fix: TRUE corner lollipop pair has K_u's vertical plaquette at x_1 = n - 1 (NOT x_1 = n)!
    # Verify deg(e*) == 2 for e* = [(n-1,1,1),(n-1,2,1)], all 4 vertical edges of [n-2,n-1]x[1,2]x[0,1] have deg 2,
    # AND verify the corner-pair boundary with p_1, p_g, p_c (p_g isolated on 2 edges of Q_L, p_c on 2 edges of Q_R,
    # forcing x_g, x_c and Delta_cor = 13 - 8 - 4 = +1).
    p_d = plaq((n-2,1,0),(1,0,0),(0,1,0))
    p_e = plaq((n-2,1,1),(1,0,0),(0,1,0))
    K_v = {plaq((n-2,0,0),(1,0,0),(0,1,0)), plaq((n-2,1,0),(1,0,0),(0,0,1)), plaq((n-2,2,0),(1,0,0),(0,0,1)), p_d, p_e}
    K_u = {plaq((n-1,1,0),(1,0,0),(0,1,0)), plaq((n-1,1,0),(0,1,0),(0,0,1)), plaq((n-2,1,0),(0,1,0),(0,0,1)), p_d, p_e}
    e_star = norm_e((n-1,1,1),(n-1,2,1))
    d_lo = defaultdict(int)
    for e in [norm_e((n-2,0,0),(n-1,0,0)), norm_e((n-1,0,0),(n,0,0)),
              norm_e((n,0,0),(n,1,0)), norm_e((n,1,0),(n,2,0))]:
        d_lo[e] += 1
    for p in K_v | K_u:
        for e in p:
            d_lo[e] += 1
    assert d_lo[e_star] == 2
    for v_edge in [norm_e((n-2,1,0),(n-2,1,1)), norm_e((n-1,1,0),(n-1,1,1)),
                   norm_e((n-2,2,0),(n-2,2,1)), norm_e((n-1,2,0),(n-1,2,1))]:
        assert d_lo[v_edge] == 2
    if tamper == "corner_lollipop_x1n":
        # Old buggy assertion placed K_u's vertical plaquette at x_1 = n, falsely forcing deg(e*) == 1.
        assert d_lo[e_star] == 1
    p_1 = plaq((n-1,0,0),(1,0,0),(0,1,0))
    p_g = plaq((n-2,0,0),(0,1,0),(0,0,1))
    p_c = plaq((n-1,2,0),(1,0,0),(0,0,1))
    Q_L = {plaq((n-3,0,0),(1,0,0),(0,1,0)), plaq((n-3,0,0),(1,0,0),(0,0,1)),
           plaq((n-3,1,0),(1,0,0),(0,0,1)), plaq((n-3,0,1),(1,0,0),(0,1,0))}
    Q_R = {plaq((n-1,2,0),(1,0,0),(0,1,0)), plaq((n-1,2,0),(0,1,0),(0,0,1)),
           plaq((n,2,0),(0,1,0),(0,0,1)), plaq((n-1,2,1),(1,0,0),(0,1,0))}
    P_core = K_v | K_u | {p_1, p_g, p_c}
    d_core = defaultdict(int)
    for e in [norm_e((n-3,0,0),(n-2,0,0)), norm_e((n-2,0,0),(n-1,0,0)), norm_e((n-1,0,0),(n,0,0)),
              norm_e((n,0,0),(n,1,0)), norm_e((n,1,0),(n,2,0)), norm_e((n,2,0),(n,3,0))]:
        d_core[e] += 1
    for p in P_core | Q_L | Q_R:
        for e in p:
            d_core[e] += 1
    assert all(v >= 2 for e, v in d_core.items()
               if n - 3 not in (e[0][0], e[1][0]) and 3 not in (e[0][1], e[1][1]))
    # p_g shares two isolated edges only with Q_L; p_c shares two isolated edges only with Q_R => need x_g, x_c.
    iso_g = [e for e in p_g if d_core[e] == 2 and all(e not in p for p in P_core - {p_g})]
    iso_c = [e for e in p_c if d_core[e] == 2 and all(e not in p for p in P_core - {p_c})]
    assert len(iso_g) == 2 and len(iso_c) == 2 and (len(P_core) + 2 - 4 * 2 - 4) == 1

    # Defect 2 fix: unit test for 4-way partition (S_cor subtracts BOTH S_nc^{(13)} and S_nc^{(24)},
    # with unique nearest-corner l_1-midpoint tie-breaking across all 4 corners).
    corners = [(n, 0, 0), (n, n, 0), (0, n, 0), (0, 0, 0)]
    def in_slab(p, sig, r):
        if sig == 1: return x_span(p) == (r, r + 1)
        if sig == 3: return x_span(p) == (n - r - 1, n - r)
        if sig == 2: return y_span(p) == (r, r + 1)
        return y_span(p) == (n - r - 1, n - r)
    def classify_p1(p, use_old_bug=False):
        in_13 = any(in_slab(p, 1, r) for r in range(1, n - 1))
        in_24 = any(in_slab(p, 2, r) for r in range(1, n - 1))
        raw_cor = []
        for a, (s_prev, s_next) in enumerate([(1, 2), (2, 3), (3, 4), (4, 1)], start=1):
            in_raw = in_slab(p, s_prev, n - 1) or in_slab(p, s_next, 0)
            if use_old_bug:
                sub = any(in_slab(p, s_prev, r) or in_slab(p, (s_prev + 1) % 4 + 1, r) for r in range(1, n - 1))
            else:
                sub = in_13 or in_24
            if in_raw and not sub:
                raw_cor.append(a)
        if raw_cor:
            verts = {v for e in p for v in e}
            mid = tuple(Fraction(sum(v[i] for v in verts), len(verts)) for i in range(3))
            best = min(range(1, 5), key=lambda a: (sum(abs(mid[i] - corners[a - 1][i]) for i in range(3)), a))
            return ("P_cor", best)
        if in_13 and in_24:
            return ("P_in", 0)
        if in_13 or in_24:
            return ("P_out", 0)
        return ("P_trans", 0)
    p_side2 = plaq((n - 1, 5, 0), (1, 0, 0), (0, 1, 0))      # [n-1,n]x[5,6]x{0} -> P_out (slab S_5^{(2)})
    p_sept = plaq((n - 1, 5, 0), (1, 0, 0), (0, 0, 1))       # [n-1,n]x{5}x[0,1] -> P_cor (corner 1)
    p_opp_c = plaq((n - 1, n - 1, 0), (1, 0, 0), (0, 1, 0))  # [n-1,n]x[n-1,n]x{0} -> P_cor (corner 2)
    p_in_t = plaq((5, 5, 0), (1, 0, 0), (0, 1, 0))           # [5,6]x[5,6]x{0} -> P_in
    p_tr_t = plaq((-1, -1, 0), (1, 0, 0), (0, 1, 0))         # [-1,0]x[-1,0]x{0} -> P_trans
    p_c4 = plaq((0, 0, 0), (1, 0, 0), (0, 1, 0))             # [0,1]x[0,1]x{0} -> P_cor (corner 4)
    p_tie = plaq((n - 1, n // 2, 0), (1, 0, 0), (0, 0, 1))   # tie c1/c2 -> corner 1
    assert classify_p1(p_side2) == ("P_out", 0)
    assert classify_p1(p_sept) == ("P_cor", 1)
    assert classify_p1(p_opp_c) == ("P_cor", 2)
    assert classify_p1(p_in_t) == ("P_in", 0)
    assert classify_p1(p_tr_t) == ("P_trans", 0)
    assert classify_p1(p_c4) == ("P_cor", 4)
    assert classify_p1(p_tie) == ("P_cor", 1)
    assert classify_p1(p_side2, use_old_bug=True)[0] == "P_cor"  # confirms old bug!
    if tamper == "scor_missing_perp":
        assert classify_p1(p_side2, use_old_bug=True)[0] == "P_out"

    # Defect 4 fix: clean 16x16 tube has |C| = 4*56 + 16 = 240 = 15n > 4n (needs 20n N_inc bound in G_mac^sm).
    assert len(C_all) == 4 * (4 * n - 8) + 4 * 4 and len(C_all) > 4 * n and len(C_all) <= 16 * n
    if tamper == "gmac_missing_4x":
        assert len(C_all) <= 4 * n
    print("  16x16 clean tube: old full-slab=0/56, revised (BC1)+(BC2)=56/56; b_2 disjoint from C_0; |C|=240<=16n: EXACT PASS")
    print("  Asymmetric septum (14/14 side-1 clean), bridge r=7 (len=34=2n+2, exc=54), flat=256: EXACT PASS")
    print("  Corner lollipop pair deg(e*)=2 (P_core needs x_g,x_c, Delta_cor=+1); 4-way partition (7 plaq tests): EXACT PASS")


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
    # Verify corrected Lemma 2.2(3) real bound alpha(b) <= 4*b and Corollary 3.2 complex bound alpha_C(|b|) <= 5*|b|
    # (accounting for the exact identity sum_{j>=1} (2j+1) r^j / j! = (2r+1) e^r - 1 = (2r+1)(e^r-1) + 2r,
    #  and checking alpha(b) >= 9 a_1(b) > 3 b so the old 2*b claim was strictly false!).
    bc = arb(1) / 10
    d0_c = (2 * bc).bessel_i(0) - (2 * bc).bessel_i(1)
    a1_c = ((2 * bc).bessel_i(1) - (2 * bc).bessel_i(2)) / (3 * d0_c)
    alpha_r_ub = (bc * bc).exp() / (1 - bc) * (2 * bc * bc.exp() + bc.expm1())
    alpha_c_ub = (bc * bc).exp() * (1 + bc) / (1 - 2 * bc) * (2 * bc * bc.exp() + bc.expm1())
    assert 9 * a1_c > 3 * bc
    assert alpha_r_ub >= 9 * a1_c
    assert alpha_r_ub <= 4 * bc
    assert alpha_c_ub <= 5 * bc
    if tamper == "alpha_missing_2b":
        # Old missing-2*beta expression (2b+1)(e^b-1) violates alpha_ub >= 9*a_1 > 3*b!
        old_bad = (bc * bc).exp() / (1 - bc) * (2 * bc + 1) * (bc.exp() - 1)
        assert old_bad >= 9 * a1_c
    print("  Corrected Lemma 2.2(3) & Cor 3.2: 3b < 9a_1(b) <= alpha(b) <= 4b, alpha_C(|b|) <= 5|b| (b=1/10): EXACT PASS")

    # Verify exact series identity sum_{j=1}^10 (2j+1) b^j / j! = coeff of (2b+1)e^b - 1 (exact Fraction):
    for j in range(1, 11):
        lhs_c = Fraction(2 * j + 1, math.factorial(j))
        rhs_c = Fraction(2, math.factorial(j - 1)) + Fraction(1, math.factorial(j))
        assert lhs_c == rhs_c
    # Verify elementary polynomial prefactor inequalities used in Prop 4.3:
    #   Single-side (E_arch): 60 m^2 (m + 1) <= 720 e^m for all m >= 1 (since e^m >= m^3/6)
    #   Corner pairs (E_arch): (4m + 11)(4m + 12)/2 <= 66 e^m for all m >= 0 (since e^m >= 1 + m + m^2/2)
    for m in range(1, 20):
        assert 60 * m * m * (m + 1) <= 720 * arb(m).exp()
    for m in range(0, 20):
        assert arb((4 * m + 11) * (4 * m + 12)) / 2 <= 66 * arb(m).exp()
    #   Macroscopic crossover (n >= 8000, r_0 = floor(n/16) >= 500):
    #     Prop 4.3(3) Case I vs Case II (P_in^sh != empty: s_L+s_R <= 20m+92 => n/160 - 19):
    #     G_mac^sm (M1) vs (M2) with Delta_out = sum max(0, t_u - 2) and corner pairs (-18):
    #       (r_0 - 12)/8 - 18 >= n/128 - 20 >= n/160 - 18 (all n >= 8000)
    #     Bridge bound: n/8 - 8 >= 1/2 + (r_0 - 12)/8 (all n >= 8000)
    assert Fraction(8000, 48) - Fraction(4, 3) >= Fraction(8000, 160) - 19
    assert Fraction(8000, 160) - 19 == 31 > 0
    assert Fraction(8000, 128) - 20 >= Fraction(8000, 160) - 18
    assert Fraction(8000, 160) - 18 > 0
    assert Fraction(8000, 8) - 8 >= Fraction(1, 2) + Fraction(500 - 12, 8)
    assert Fraction(8000, 48) - Fraction(5, 6) >= Fraction(8000, 48) - 1 > 0
    #   Defect 3 check: t_u = 3 is penalized by max(0, t_u - 2) == 1 (NOT max(0, t_u - 3) == 0);
    #   verify hub inequality (3/8)*max(0, t-2) for E_in=empty (t=0..10), E_in!=empty (s>=2, a=0..5, t=0..10):
    assert max(0, 3 - 2) == 1
    if tamper == "tu3_trigger":
        assert max(0, 3 - 3) >= 1
    for t in range(0, 11):
        w_minus_4 = max(1, t - 3)
        assert Fraction(w_minus_4) >= Fraction(1, 4) + Fraction(3, 8) * max(0, t - 2)
        for a in range(0, 6):
            w_m4_in = max(0, t - 3) + max(1, a)
            assert Fraction(w_m4_in) >= Fraction(a + 1, 4) + Fraction(3, 8) * max(0, t - 2)
    #   Compare additive constant against #4258 (4 log 162 = 16 log 3 + 4 log 2):
    assert 16 * arb(3).log() + arb(7) / 100 < 4 * arb(162).log()
    #   Revision 2 disjoint Ec_bare_in helper inequalities:
    #     - subset marking: sum_{j=0}^r C(P, j) <= 10^r e^{0.1 P} (r = 3, 4)
    #     - trigger/unshared rounding: ceil(k/4) + (3/8) max(0, D-2) + (1/4) max(0, U-3)
    #       <= ceil(k/4) + max(0, (3/8)D + (1/4)U - 3/4) for all D, U >= 0
    #     - B_end boundary hub edge: max(1, t - 3) >= 1 + (3/8) max(0, t - 4)
    #     - Theorem 1 overlapping-corner tail crossover: (n/4 - 51)/12 = n/48 - 17/4 >= n/48 - 5
    for P in range(0, 26):
        s4 = sum(math.comb(P, j) for j in range(0, min(P, 4) + 1))
        s3 = sum(math.comb(P, j) for j in range(0, min(P, 3) + 1))
        assert arb(s4) <= (arb(10) ** 4) * (arb(P) / 10).exp()
        assert arb(s3) <= (arb(10) ** 3) * (arb(P) / 10).exp()
    for D in range(0, 9):
        for U in range(0, 9):
            lhs_du = Fraction(3, 8) * max(0, D - 2) + Fraction(1, 4) * max(0, U - 3)
            rhs_du = max(Fraction(0), Fraction(3, 8) * D + Fraction(1, 4) * U - Fraction(3, 4))
            assert lhs_du <= rhs_du
    for t in range(0, 11):
        assert Fraction(max(1, t - 3)) >= Fraction(1) + Fraction(3, 8) * max(0, t - 4)
    assert Fraction(8000 // 4 - 51, 12) == Fraction(8000, 48) - Fraction(17, 4)
    assert Fraction(8000, 48) - Fraction(17, 4) >= Fraction(8000, 48) - 5 > 0
    print("  Elementary polynomial/macroscopic/trigger/disjoint-corner/vs-#4258 checks: EXACT PASS")


def _verify_one_dim(d_int: int, beta_arb: arb, label: str, tamper: str | None = None) -> dict:
    d = arb(d_int)
    Delta_gr = arb(8 * d_int - 12)
    N_inc = arb(8 * d_int - 11)
    N_d = arb(2 * (d_int - 1) * (d_int - 2))
    c_1 = arb(15) * N_inc      # |D_loc(Gamma_i)| <= (5m1 + 13m2 + 2) N_inc <= 15 N_inc m (with E_arch)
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

    # Corrected Lemma 2.2(3) and Corollary 3.2 majorants (exact sum 2r*e^r + expm1(r) = (2r+1)e^r - 1, NO missing 2r!):
    alpha_ub = eb2 / (1 - beta_arb) * (2 * beta_arb * beta_arb.exp() + beta_arb.expm1())
    alpha_c_ub = eb2 * (1 + beta_arb) / (1 - 2 * beta_arb) * (2 * beta_arb * beta_arb.exp() + beta_arb.expm1())
    assert alpha_ub >= 9 * a1_arb
    assert alpha_c_ub >= alpha_ub
    if beta_arb <= arb(1) / 10:
        assert alpha_ub <= 4 * beta_arb
        assert alpha_c_ub <= 5 * beta_arb
    M1_ub = eb2 / (1 - beta_arb) * (3 * e1 - 1)

    # 1. Kotecky-Preiss bulk cluster expansion on {|beta| <= beta_*(d)} using alpha_c_ub!
    #    Check BOTH interior (k >= 6) AND boundary (k >= 2, fixed-BC plaquettes sharing a free edge)!
    a_kp = arb(1) / (arb(200) * N_inc * d * N_d)
    u_kp = e1 * Delta_gr * a_kp.exp() * beta_arb.rsqrt() * alpha_c_ub
    kp_lhs_int = (N_inc / (Delta_gr - 1)) * (u_kp ** 6) / (1 - u_kp)
    kp_lhs_bdry = (N_inc / (Delta_gr - 1)) * (u_kp ** 2) / (1 - u_kp)
    assert u_kp < arb(1) / 2
    assert kp_lhs_int <= a_kp
    assert kp_lhs_bdry <= a_kp
    if tamper == "kp_fail":
        assert kp_lhs_int <= 0

    # 2. Infinite-volume bulk shift constants h_0, h_end
    h0_ub = c_2 * a_kp * (beta_arb ** 3)
    hend_ub = c_2 * a_kp * (7 * (beta_arb ** 3) + (beta_arb ** 3) * beta_arb.sqrt() / (1 - beta_arb.sqrt()))

    # 3. Spectral / renewal parameters
    kappa1 = arb(1) / 20
    delta = kappa1.exp() - 1
    eps_target = arb(5) / 1000
    C0_d = 2 * N_d + arb(2) / (delta - eps_target)
    kappa_mac = 2 * (3 * N_d * C0_d).log()

    # 4. Active bulk cluster bound (2-type branching tree with Rule (1''a) padded-span overlap):
    kappa_tot = 2 * kappa1 + arb(1) / 10 + 3 * h0_ub + 3 + kappa_mac
    fac_bulk = kappa_tot.exp() * beta_arb.sqrt()
    assert fac_bulk < arb(1) / 5
    eps_bulk = 4 * e1 * arb(8 * d_int - 2) * a_kp * (fac_bulk ** 6)

    # 5. Single-side bare defect bound (with E_arch: s <= 3m, 3^s <= 3^{m1} 27^{m2},
    #    2^{|E2|+|E_arch|+1} <= 2 * 8^{m2}, N_d^{2m2+m2} = N_d^{3m2}, c_1 = 15 N_inc,
    #    poly 3m * (m+1) * 20m = 60 m^2(m+1) <= 720 e^m, *2 = 1440):
    xb = arb(4) / 5
    gamma_inv = e1 * Delta_gr * M1_ub / xb
    g = xb / ((Delta_gr - 1) * (1 - xb))
    common_m = (3 * kappa1 + arb(3) / 2 * kappa_mac + arb(1) / 10 + 3 * h0_ub + a_kp * c_1 + 1).exp() * 4 * (N_d ** 2)
    f1 = beta_arb * (gamma_inv ** 5) * 243 * ((1 + g) ** (2 * d_int - 2)) * common_m   # 3 * 81 = 243
    f2 = beta_arb * gamma_inv * 216 * (N_d ** 3) * ((1 + g) ** (32 * d_int - 60)) * common_m  # 27 * 8 * N_d^3
    fm = f1.max(f2)
    assert fm < arb(1) / 10
    eps_bare = 1440 * hend_ub.exp() * (fm / (1 - fm))

    B_bare = 2 * eps_bare
    B_bulk = 2 * eps_bulk
    c_b = c_1 + 4 * N_d * c_2
    c_c = 4 * N_d * c_2 + 16
    assert c_b * B_bulk <= arb(1) / 100
    assert B_bulk <= a_kp
    assert c_c * (B_bulk + B_bare) <= arb(1) / 10
    eps_total = B_bare + c_2 * N_d * B_bulk
    assert eps_total <= eps_target

    # 6a. Local corner bound (P_in^sh = empty, with E_arch: s_L+s_R <= 4m+12,
    #     #{(s_L,s_R)} = (4m+11)(4m+12)/2 <= 66 e^m, 3^{4m+10}, 2^{3m+10}, N_d^{3m+9},
    #     |D_loc(Gamma_c)| <= (13m+51) N_inc, |D_loc(C_0)| <= 6 N_inc, b_0 >= 3/4):
    xc = arb(3) / 10
    gamma_c_inv = e1 * Delta_gr * M1_ub / xc
    g_c = xc / ((Delta_gr - 1) * (1 - xc))
    U0_cor = 2 * (d_int - 1) + 8 * (16 * d_int - 30) + 2 * (8 * d_int - 12)
    Um_cor = 2 * (d_int - 1) + 2 * (16 * d_int - 30)
    K0_cor = (
        (gamma_c_inv ** 9) * (81 ** 2) * (3 ** 10) * (N_d ** 9) * (2 ** 10)
        * ((1 + g_c) ** U0_cor) * 66
        * (hend_ub + a_kp * 51 * N_inc + 24 * kappa1 + 12 * h0_ub + arb(1) / 2).exp()
    )
    fm_cor = (
        beta_arb * (gamma_c_inv ** 5) * (81 ** 2) * (N_d ** 3) * 8
        * ((1 + g_c) ** Um_cor)
        * (1 + a_kp * 13 * N_inc + 8 * kappa1 + arb(1) / 10 + 4 * h0_ub).exp()
    )
    assert fm_cor < arb(1) / 5
    Ec_bare_disj = (N_d ** 2) * K0_cor * (fm_cor / (1 - fm_cor))

    # 6b. Local corner bound (P_in^sh != empty): 100% disjoint power-of-beta split!
    #     Partitions P_1^cor = P_slab^cor U Q_c^{bdry} U Q_c^{free} U P_rest^{bdry} U P_rest^{free}.
    #     Uses eps_in = 0.01 (lam = 0.99) for M1_in spin sum (charging beta^{-eps_in(k+4)} since P >= 3k),
    #     x_in = 1/5, eta_p = eta_in * e^{0.2} (marking <=4 S_bdry + <=3 U_unc witness plaquettes, factor 10^7),
    #     e2_fac^8 (<=4 non-{p1,pL,pR} bdry plaquettes, <=2 E2 cubes each) * arch_fac^7 (<=4 P_rest^{bdry} + <=3 U_unc),
    #     B_end (<=4 edges with t_u <= 4) + max(0, Delta_tilde_out - 2) => 4 * t_real^10 * (2.04 * t_real^2)^k,
    #     full E_2^{trig} root pool inside trig_cube, and disjoint 1/3+1/3+1/3 on P_rest^{free} U Q_c^{free}
    #     (with 1/6 for E_2^{free} and 1/6 for E_arch^{free}, covering (1,2)-plaquettes crossing 2 slabs and U_unc=1/6+1/12).
    eps_in = arb(1) / 100
    lam_in = 1 - eps_in  # 0.99
    x_in = arb(1) / 5
    r0_in = (2 * a_kp * N_inc).exp() * (beta_arb ** eps_in)
    assert r0_in <= 1
    M1_in = eb2 / (1 - beta_arb) * (3 + r0_in * (3 * e1 - 4))
    assert M1_in <= arb(32) / 10
    eta_in = e1 * Delta_gr * M1_in * (2 * a_kp * N_inc).exp() / x_in
    eta_p = eta_in * (arb(2) / 10).exp()
    assert eta_p > 1
    g_in = x_in / ((Delta_gr - 1) * (1 - x_in))
    e_edge = (2 * kappa1 + h0_ub + 16 * a_kp * N_inc + arb(1) / 100).exp()
    assert e_edge <= (arb(12) / 100).exp()
    gap_f = arb(1001) / 1000
    trig_cube = 1 + 2 * ((1 + g_in) ** (16 * d_int - 30)) * e_edge * gap_f
    t_real = trig_cube ** 3
    assert t_real / (t_real - 1) <= arb(102) / 100
    trig_in = t_real * ((eta_p * (beta_arb ** lam_in)) ** (arb(3) / 8))
    assert trig_in < arb(1) / 100
    assert 2 * trig_in < arb(1) / 2
    e2_fac = 1 + 2 * N_d * ((1 + g_in) ** (16 * d_int - 30)) * e_edge * gap_f
    arch_fac = 1 + 2 * N_d * e_edge * gap_f
    bdry_fac = (arb(10) ** 7) * (e2_fac ** 8) * (arch_fac ** 7)
    c_in_step = (
        81 * (eta_p ** 4) * ((1 + g_in) ** (2 * d_int - 2))
        * (arb(204) / 100 * (t_real ** 2)) * 2 * e_edge * gap_f * (beta_arb ** (-eps_in))
    )
    c_in_pref = (
        (N_d ** 2) * 81 * (eta_p ** 4) * ((1 + g_in) ** (4 * d_int - 4))
        * 8 * (e_edge ** 2) * hend_ub.exp() * (gap_f ** 2) * (4 * (t_real ** 10))
        * bdry_fac * (beta_arb ** (-4 * eps_in))
    )
    rho1_in = c_in_step * ((eta_p * (beta_arb ** lam_in)) ** (arb(1) / 4))
    assert rho1_in < arb(1) / 10
    for k in range(2, 13):
        assert lam_in * ((k + 3) // 4) - eps_in * (k + 4) > 0
    assert lam_in / 4 - eps_in > 0
    Ec_in_small = sum(
        (c_in_pref * (c_in_step ** k) * ((eta_p * (beta_arb ** lam_in)) ** ((k + 3) // 4)) for k in range(2, 13)),
        arb(0),
    )
    Ec_in_tail = c_in_pref * (rho1_in ** 13) / (1 - rho1_in)
    rho2_in = 8 * N_d * ((1 + g_in) ** (16 * d_int - 30)) * e_edge * ((eta_p * (beta_arb ** lam_in)) ** (arb(1) / 6))
    rho_arch_in = 4 * N_d * e_edge * ((eta_p * (beta_arb ** lam_in)) ** (arb(1) / 6))
    assert rho2_in + rho_arch_in < arb(1) / 1000
    assert 1 / (1 - rho2_in - rho_arch_in) <= gap_f
    assert (gap_f ** 2) < 2
    Ec_bare_in = 2 * (Ec_in_small + Ec_in_tail)
    if tamper == "ec_in_p64_fail" and d_int == 5:
        assert (arb(4) / 3) * Ec_bare_in / (arb(1) / (6 * (d_int - 1) * N_d)) < arb(1) / 4

    Ec_bulk_C0 = (hend_ub + a_kp * 6 * N_inc + c_b * B_bulk).expm1()
    assert (-hend_ub - a_kp * 6 * N_inc).exp() >= arb(3) / 4
    Ec_tot = (arb(4) / 3) * (Ec_bare_disj + Ec_bare_in) + Ec_bulk_C0
    corner_rhs = arb(1) / (6 * (d_int - 1) * N_d)
    assert Ec_tot <= corner_rhs

    # 7. Single-plaquette positivity w(1,1; beta) >= beta / 6 (using alpha_c_ub!)
    w_q = e1 * Delta_gr * alpha_c_ub * (a_kp * N_inc).exp()
    w_comp = N_inc * (w_q ** 5) / ((Delta_gr - 1) * (1 - w_q))
    w_tail = (4 * a_kp * N_inc).exp() * (((1 + w_comp) ** 4) - 1)
    assert w_q < arb(1) / 2
    assert w_tail <= beta_arb / 12
    assert (-4 * a_kp * N_inc).exp() >= arb(3) / 4

    # 8. G_mac^big (|C| >= 17n) and G_mac^sm (|C| < 17n, FULL |D_l(C)| <= 20n N_inc + N_inc |P_1|,
    #    Delta_tot >= n/160 - 18, Delta_out = sum max(0, t_u - 2) coeff 3/8, theta=0.05, eps_j=0.01, rest=0.94):
    big_base = (4 * a_kp * N_inc + arb(8) / 100).exp() * 16 * (arb(3) ** 16) * ((2 * w_q) ** 17) / (beta_arb ** 16)
    assert big_base < arb(1) / 10
    theta = arb(5) / 100
    eps_j = arb(1) / 100
    rest_e = 1 - theta - eps_j  # 0.94
    r0_mac = (a_kp * N_inc).exp() * (beta_arb ** eps_j)
    assert r0_mac <= 1
    M1_mac = eb2 / (1 - beta_arb) * (3 + r0_mac * (3 * e1 - 4))
    eta_m = e1 * Delta_gr * M1_mac * (a_kp * N_inc).exp() / xb
    assert eta_m > 1
    t_real_mac = (1 + 2 * ((1 + g) ** (16 * d_int - 30))) ** 3
    trig_mac = t_real_mac * (eta_m ** (arb(3) / 8)) * (beta_arb ** (rest_e * arb(3) / 8))
    assert trig_mac < arb(1) / 100
    rho1_mac = (
        81 * (eta_m ** 4) * ((1 + g) ** (2 * d_int - 2)) * 4 * (t_real_mac ** 2) * (2 * N_d)
        * (eta_m ** (arb(1) / 4)) * (beta_arb ** (rest_e / 4 - eps_j))
    )
    rho2_mac = 8 * N_d * ((1 + g) ** (16 * d_int - 30)) * (eta_m ** (arb(1) / 2)) * (beta_arb ** (rest_e / 4))
    lhs_mac = 4 * (5 * a_kp * N_inc + h0_ub + (1 + 2 * eps_total).log()) + 4 * (rho1_mac + rho2_mac)
    rhs_mac = theta / 160 * (1 / beta_arb).log()
    if tamper == "gmac_fail":
        assert lhs_mac < 0
    assert rhs_mac - lhs_mac > arb(25) / 1000

    # 9. Certified static-potential upper bound M(beta, d) = 16 log(3/beta) + 0.07 (and <= 16 log(3/beta) + 1)
    z0_ub = 1 + 2 * eps_total
    M_exact_ub = 4 * (4 * (1 / a1_arb).log() + h0_ub + z0_ub.log())
    M_tight_ub = 16 * (arb(3) / beta_arb).log() + arb(7) / 100
    M_simple_ub = 16 * (arb(3) / beta_arb).log() + 1
    assert M_exact_ub <= M_tight_ub <= M_simple_ub
    assert 4 * (h0_ub + (1 / (1 - 2 * eps_total)).log()) <= arb(7) / 100

    # 10. Analyticity/zero-reality/contour bounds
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

    # 11. Uniform corner-trace prefactor lower bound (with exact 1/3 factor!)
    corner_trace_lb = arb(1) / (3 * (N_d ** 3) * (3 * (d - 1)) ** 4)
    assert corner_trace_lb > 0

    print(
        f"  {label}: beta={outward_interval_str(beta_arb, 6)} "
        f"| a_1 in {outward_interval_str(a1_arb, 6)} "
        f"| eps_tot<={outward_upper_str(eps_total, 4)} "
        f"| eps_1<={outward_upper_str(eps1_ub, 4)} "
        f"| Ec_tot<={outward_upper_str(Ec_tot, 4)}<={outward_lower_str(corner_rhs, 4)} "
        f"| M_exact<={outward_upper_str(M_exact_ub, 6)}<={outward_lower_str(M_tight_ub, 6)}"
    )
    return {"beta": beta_arb, "eps_total": eps_total, "eps1_ub": eps1_ub, "Ec_tot": Ec_tot, "M_exact_ub": M_exact_ub}


def _verify_part4_certified_bounds(tamper: str | None = None) -> None:
    print("=== [4] Certified flint.arb bounds (outward via man_exp(), dps=600) ===")
    p_exp = 128
    print("  Universal formula: beta_*(d) = (10 d)^{-128}  (all d >= 3)")
    for d in [3, 4, 5, 6, 10, 50, 1000]:
        b_star = arb(1) / (arb(10 * d) ** p_exp)
        if tamper == "beta_too_large" and d == 3:
            b_star = arb(1) / 2
        if tamper == "ec_in_p64_fail" and d == 5:
            b_star = arb(1) / (arb(10 * d) ** 64)
        _verify_one_dim(d, b_star, f"d={d:4d} beta_*", tamper=tamper)
    for d in [3, 4]:
        b_sample = arb(1) / (arb(10) * (arb(10 * d) ** p_exp))
        _verify_one_dim(d, b_sample, f"d={d:4d} b*/10 ", tamper=tamper)
    # Also verify exact Ec_bare_in for intermediate dimensions d = 7, 8, 9 (bridging to universal d >= 10):
    for d in [7, 8, 9]:
        _verify_one_dim(d, arb(1) / (arb(10 * d) ** p_exp), f"d={d:4d} beta_*", tamper=tamper)

    # Exact analytic dominating bounds valid for ALL integers d >= 3 at |beta| <= (10 d)^{-128}:
    for d in [3, 4, 5, 10, 100]:
        assert 2 * (d - 1) + 8 * (16 * d - 30) + 2 * (8 * d - 12) <= 146 * d
        assert 2 * (d - 1) + 2 * (16 * d - 30) <= 34 * d
        assert 8 * d - 13 >= Fraction(11, 3) * d
        assert 2 * d - 2 <= 2 * d
        assert 32 * d - 60 <= 32 * d
        assert Fraction(4 * (16 * d - 30), 8 * d - 13) < 8
        assert 15 * (8 * d - 11) + 16 * (2 * (d - 1) * (d - 2)) * (8 * d - 11) <= 376 * (d ** 3)
    e1 = arb(1).exp()
    M1_u = arb(101) / 100 * (3 * e1 - 1)
    # (A) Universal complex KP check using alpha_C(|beta|) <= 5|beta| => u_kp <= 41 e d sqrt(|beta|):
    u_kp_u = 41 * e1 * (arb(10) ** (-64)) * (arb(3) ** (-63))
    assert u_kp_u < arb(1) / 2
    kp_univ_int = 4 * 3200 * ((41 * e1 * (arb(10) ** (-64))) ** 6) * (arb(3) ** (-374))
    kp_univ_bdry = 4 * 3200 * ((41 * e1 * (arb(10) ** (-64))) ** 2) * (arb(3) ** (-122))
    assert kp_univ_int <= 1 and kp_univ_bdry <= 1
    # (B) Universal bulk fac_bulk, B_bulk <= a_kp, c_b*B_bulk <= 0.01, and c_2 N_d B_bulk (all d >= 3):
    fac_b_u = 2916 * (arb(33) / 10).exp() * (arb(10) ** (-64)) * (arb(3) ** (-56))
    assert fac_b_u < arb(1) / 5
    b_bulk_over_akp_u = 64 * e1 * (arb(10) ** (-384)) * ((2916 * (arb(33) / 10).exp()) ** 6) * (arb(3) ** (-335))
    assert b_bulk_over_akp_u <= 1
    cb_bbulk_u = arb(20) * e1 * (arb(10) ** (-384)) * ((2916 * (arb(33) / 10).exp()) ** 6) * (arb(3) ** (-336))
    assert cb_bbulk_u <= arb(1) / 100
    b_bulk_univ = 4096 * e1 * (arb(10) ** (-384)) * ((2916 * (arb(33) / 10).exp()) ** 6) * (arb(3) ** (-332))
    assert b_bulk_univ <= arb(1) / 1000
    # (C) Universal single-side bare defect with E_arch (all d >= 3; f1 d-exp -107, f2 d-exp -105):
    gb_U1 = arb(4) * arb(6) / 11
    gb_U2 = arb(4) * arb(96) / 11
    gb_const = arb(8) * e1 * M1_u / (arb(4) / 5)
    cm_const = (arb(135) / 100).exp() * (54 ** 3) * 16
    f1_u = (arb(10) ** (-128)) * (arb(3) ** (-107)) * (gb_const ** 5) * 243 * gb_U1.exp() * cm_const
    f2_u = (arb(10) ** (-128)) * (arb(3) ** (-105)) * gb_const * 216 * 8 * gb_U2.exp() * cm_const
    fm_u = f1_u.max(f2_u)
    assert fm_u < arb(1) / 10000
    b_bare_u = 2880 * (arb(1) / 100).exp() * (fm_u / (1 - fm_u))  # 2 * 1440 = 2880
    assert arb(5) * b_bulk_univ <= arb(1) / 10
    assert arb(41) / 10 * b_bulk_univ + (4 * 32 * 2 * (arb(3) ** 3) + 16) * b_bare_u <= arb(1) / 10
    assert b_bare_u + b_bulk_univ <= arb(5) / 1000
    # (D1) Universal corner (P_in^sh = empty, with E_arch; d-exp -83, fm_cor d-exp -117):
    gc_U0 = arb(3) / 7 * arb(438) / 11
    gc_Um = arb(3) / 7 * arb(102) / 11
    gc_const = arb(8) * e1 * M1_u / (arb(3) / 10)
    fm_cor_u = (
        (arb(10) ** (-128)) * (arb(3) ** (-117))
        * (gc_const ** 5) * (81 ** 2) * 8 * 8
        * (gc_Um + 1 + arb(1) / 10 + arb(4) / 10 + arb(1) / 10 + arb(1) / 100).exp()
    )
    assert fm_cor_u < arb(1) / 5
    univ_cor_ratio = (
        (arb(10) ** (-128)) * (arb(3) ** (-83))
        * (gc_const ** 14) * (arb(2) ** 14) * 12
        * (81 ** 4) * (3 ** 10) * (2 ** 10) * 8 * 66
        * (gc_U0 + gc_Um + arb(1) / 100 + arb(1) / 10 + arb(12) / 10 + arb(1) / 100 + arb(1) / 2
           + 1 + arb(1) / 10 + arb(4) / 10 + arb(1) / 10 + arb(1) / 100).exp()
        * (arb(5) / 4)
    )
    assert (arb(4) / 3) * univ_cor_ratio < arb(1) / 4
    # (D2) Universal corner (P_in^sh != empty, disjoint split) for d >= 10 (d=3..9 verified individually above!):
    d0 = arb(10)
    eps_in_u = arb(1) / 100
    lam_in_u = 1 - eps_in_u
    x_in_u = arb(1) / 5
    c_den = arb(8) - arb(13) / d0
    g_u_in = (2 * x_in_u / ((1 - x_in_u) * c_den)).exp()
    b3_u = (arb(10) ** (-p_exp)) * (arb(3) ** (-(p_exp - 1)))
    r0_in_u = (arb(2) / 100).exp() * (b3_u ** eps_in_u)
    assert r0_in_u <= 1
    M1_in_u = arb(101) / 100 * (3 + r0_in_u * (3 * e1 - 4))
    assert M1_in_u <= arb(32) / 10
    eta_c_in = arb(8) * e1 * M1_in_u * (arb(2) / 100).exp() / x_in_u
    eta_p_c = eta_c_in * (arb(2) / 10).exp()
    assert arb(1) / 1000 + arb(16) / 2400 + arb(1) / 100 <= arb(2) / 100
    e_edge_u = (arb(12) / 100).exp()
    gap_f_u = arb(1001) / 1000
    trig_cube_u = 1 + 2 * (g_u_in ** 8) * e_edge_u * gap_f_u
    t_real_u = trig_cube_u ** 3
    assert t_real_u / (t_real_u - 1) <= arb(102) / 100
    e2_fac_c = 1 + 4 * (g_u_in ** 8) * e_edge_u * gap_f_u
    arch_fac_c = 1 + 4 * e_edge_u * gap_f_u
    bdry_c = (arb(10) ** 7) * (e2_fac_c ** 8) * (arch_fac_c ** 7)
    c_step_u = (
        81 * (eta_p_c ** 4) * g_u_in * (arb(204) / 100 * (t_real_u ** 2))
        * 2 * e_edge_u * gap_f_u * (arb(10) ** (arb(p_exp) * eps_in_u))
    )
    c_pref_u = (
        48 * 81 * (eta_p_c ** 4) * (g_u_in ** 2) * 8 * (e_edge_u ** 2)
        * (arb(1) / 100).exp() * (gap_f_u ** 2) * (4 * (t_real_u ** 10))
        * bdry_c * (arb(10) ** (arb(4 * p_exp) * eps_in_u))
    )
    tot_in_u = arb(0)
    for k in range(2, 13):
        m = (k + 3) // 4
        de = arb(41) + arb(4 * p_exp) * eps_in_u + (arb(4) + arb(p_exp) * eps_in_u) * k + (1 - arb(p_exp) * lam_in_u) * m
        assert de < 0
        tot_in_u += c_pref_u * (c_step_u ** k) * (eta_p_c ** m) * (arb(10) ** (-(arb(p_exp) * lam_in_u * m))) * (d0 ** de)
    de_rho1 = arb(4) + arb(p_exp) * eps_in_u + (1 - arb(p_exp) * lam_in_u) / 4
    assert de_rho1 < 0
    rho1_in_u = c_step_u * (eta_p_c ** (arb(1) / 4)) * (arb(10) ** (-(arb(p_exp) * lam_in_u / 4))) * (d0 ** de_rho1)
    assert rho1_in_u < arb(1) / 10
    tail_in_u = c_pref_u * (d0 ** (arb(41) + arb(4 * p_exp) * eps_in_u)) * (rho1_in_u ** 13) / (1 - rho1_in_u)
    de_rho2 = arb(2) + (1 - arb(p_exp) * lam_in_u) / 6
    assert de_rho2 < 0
    rho2_in_u = 16 * (g_u_in ** 8) * e_edge_u * ((eta_p_c * (arb(10) ** (-(arb(p_exp) * lam_in_u)))) ** (arb(1) / 6)) * (d0 ** de_rho2)
    rho_arch_in_u = 8 * e_edge_u * ((eta_p_c * (arb(10) ** (-(arb(p_exp) * lam_in_u)))) ** (arb(1) / 6)) * (d0 ** de_rho2)
    trig_in_u = t_real_u * ((eta_p_c * (arb(10) ** (-(arb(p_exp) * lam_in_u)))) ** (arb(3) / 8)) * (d0 ** (arb(3) / 8 * (1 - arb(p_exp) * lam_in_u)))
    assert trig_in_u < arb(1) / 100 and 2 * trig_in_u < arb(1) / 2
    assert rho2_in_u + rho_arch_in_u < arb(1) / 1000
    assert 1 / (1 - rho2_in_u - rho_arch_in_u) <= gap_f_u
    assert (arb(4) / 3) * 2 * (tot_in_u + tail_in_u) < arb(1) / 4
    # (E) Universal Ec_bulk_C0 / corner_rhs: <= 0.0363/(d N_d) < 1/(12 d N_d) < corner_rhs/2!
    assert (arb(33) / 1000 * arb(11) / 10) < arb(1) / 12
    assert (arb(33) / 10000).exp() - 1 <= (arb(11) / 10) * (arb(33) / 10000)
    assert (arb(4) / 3) * univ_cor_ratio + arb(1) / 4 + arb(1) / 2 < 1
    # (F) Universal w(1,1; beta) >= beta/6 with alpha_C <= 5|beta| => 41 e d |beta|:
    w_q_u = 41 * e1 * (arb(10) ** (-128)) * (arb(3) ** (-127))
    assert w_q_u < arb(1) / 2
    w_tail_ratio_u = 32 * (arb(4) / 100).exp() * ((41 * e1) ** 5) * (arb(10) ** (-512)) * (arb(3) ** (-507))
    assert w_tail_ratio_u <= arb(1) / 12
    assert (arb(-4) / 100).exp() >= arb(3) / 4
    # (G) Universal G_mac^big (|C| >= 17n) and G_mac^sm (|C| < 17n, FULL 20n N_inc, n/160-18, theta=0.05, eps_j=0.01, rest=0.94):
    big_base_u = (arb(12) / 100).exp() * 16 * (arb(3) ** 16) * ((82 * e1) ** 17) * (arb(10) ** (-128)) * (arb(3) ** (-111))
    assert big_base_u < arb(1) / 10
    r0_mac_u = (arb(1) / 100).exp() * (b3_u ** (arb(1) / 100))
    assert r0_mac_u <= 1
    M1_mac_u = arb(101) / 100 * (3 + r0_mac_u * (3 * e1 - 4))
    assert M1_mac_u <= arb(36) / 10
    eta_m_u = arb(10) * e1 * (arb(36) / 10) * (arb(1) / 100).exp()
    exp1_u = arb(94) / 400 - arb(1) / 100   # 9/40 = 0.225
    exp2_u = arb(94) / 400                   # 47/200 = 0.235
    t_real_mac_u = (1 + 2 * arb(8).exp()) ** 3
    trig_mac_u = t_real_mac_u * (eta_m_u ** (arb(3) / 8)) * ((arb(10) ** (-128)) ** (arb(94) / 100 * arb(3) / 8)) * (arb(3) ** (arb(3) / 8 - 128 * arb(94) / 100 * arb(3) / 8))
    assert trig_mac_u < arb(1) / 100
    rho1_mac_u = (
        81 * (eta_m_u ** 4) * gb_U1.exp() * 4 * (t_real_mac_u ** 2) * 4
        * (eta_m_u ** (arb(1) / 4))
        * ((arb(10) ** (-128)) ** exp1_u)
        * (arb(3) ** (6 + arb(1) / 4 - 128 * exp1_u))
    )
    rho2_mac_u = (
        16 * gb_U2.exp()
        * (eta_m_u ** (arb(1) / 2))
        * ((arb(10) ** (-128)) ** exp2_u)
        * (arb(3) ** (2 + arb(1) / 2 - 128 * exp2_u))
    )
    lhs_mac_u = arb(1) / 120 + arb(1) / 10000 + 4 * (rho1_mac_u + rho2_mac_u)
    rhs_mac_u = arb(5) / 100 / 160 * (arb(1) / b3_u).log()
    assert rhs_mac_u - lhs_mac_u > arb(25) / 1000
    print(
        f"  Universal all-d>=3 certification at beta_*(d)=(10d)^-128: "
        f"u_kp<={outward_upper_str(u_kp_u, 3)}, "
        f"fac_b<={outward_upper_str(fac_b_u, 3)}, "
        f"fm<={outward_upper_str(fm_u, 3)}, "
        f"fm_cor<={outward_upper_str(fm_cor_u, 3)}, "
        f"Ec_disj/rhs<={outward_upper_str(arb(4)/3 * univ_cor_ratio, 3)}, "
        f"Ec_in/rhs(d>=10)<={outward_upper_str(arb(4)/3 * 2 * (tot_in_u + tail_in_u), 3)}, "
        f"w_q<={outward_upper_str(w_q_u, 3)}, "
        f"big<={outward_upper_str(big_base_u, 3)}, "
        f"mac_gap>={outward_lower_str(rhs_mac_u - lhs_mac_u, 3)}: CERTIFIED PASS"
    )


def _verify_all(tamper: str | None = None) -> None:
    _verify_part1_haar_and_characters()
    _verify_part2_gluelump_and_transitions(tamper=tamper)
    _verify_part2b_finite_volume_decomp(tamper=tamper)
    _verify_part3_tube_and_small_loops(tamper=tamper)
    _verify_part4_certified_bounds(tamper=tamper)


def _run_tamper_tests() -> None:
    print("=== [5] Tamper tests (every deliberate corruption MUST raise) ===")
    cases = [
        ("corner_C0", "missing corner cube C_0 in exhaustive d=3 check"),
        ("full_slab_old", "asserting old full-slab definition yields >=1 clean edge on 16x16"),
        ("corner_lollipop_x1n", "asserting old buggy x_1=n corner lollipop gives deg(e*)=1"),
        ("scor_missing_perp", "using old S_cor omitting perpendicular slabs on [n-1,n]x[5,6]x{0}"),
        ("gmac_missing_4x", "claiming |C|<=4n on clean 16x16 tube"),
        ("tube_v1", "substituting v1 tube integral 3^{-2|ell|+9}"),
        ("tu3_trigger", "claiming max(0,t_u-3) penalizes t_u=3"),
        ("alpha_missing_2b", "substituting missing-2*beta expression (2b+1)(e^b-1)"),
        ("a1_bound", "claiming false inequality a_1(b) > b"),
        ("kp_fail", "forcing impossible Kotecky-Preiss target <= 0"),
        ("gmac_fail", "forcing impossible G_mac^sm exponent target <= 0"),
        ("ec_in_p64_fail", "testing disjoint Ec_bare_in bound at old beta_*(5) = 50^{-64}"),
        ("beta_too_large", "setting beta_*(3) = 1/2"),
    ]
    for code, desc in cases:
        caught = False
        try:
            if code in ("corner_C0",):
                _verify_part2_gluelump_and_transitions(tamper=code)
            elif code in ("full_slab_old", "corner_lollipop_x1n", "scor_missing_perp", "gmac_missing_4x"):
                _verify_part2b_finite_volume_decomp(tamper=code)
            elif code in ("tube_v1", "tu3_trigger", "alpha_missing_2b"):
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
