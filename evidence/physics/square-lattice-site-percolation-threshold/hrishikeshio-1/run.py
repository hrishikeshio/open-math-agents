#!/usr/bin/env python3
"""Self-contained exact rational/integer certificate for the square-lattice site
percolation threshold:

    0.560508 <= p_c^site(Z^2) <= 0.6121

Lower bound (140127/250000 = 0.560508):
    State-selective and shape-selective two-layer van den Berg-Ermakov
    matching-lattice discovery-tree coupling combined with Russo's identity
    p_c(Z^2) + p_c(Z_*^2) = 1 and a tightened fixed-point incoming majority
    posterior ceiling V_hi = 1 (in place of lambda_max > 1), verified across
    all inductive bottom-up / top-down posterior closures and all 112 direct
    raw 4^(m+k) hidden-state monotone upsets in exact fractions.Fraction
    arithmetic.

Upper bound (6121/10000 = 0.6121):
    Four-step D2_xy-symmetric (8, 8) half-tile shifted substitution chain from
    G_0 ~= L(Z^2) at q_0 = 50001/100000 > 1/2 (Kesten 1980) to Z^2 at
    p = 6121/10000 = 0.6121, deleting all 8 black-face classes mod 4 via a
    [1, 1, 5, 1] schedule. Every transition is certified by exact
    arbitrary-precision integer Dinic max-flow on the D2_xy orbit Hasse DAG
    and explicitly lifted (with exact 4x integer edge scaling) onto all 31,022
    unquotiented noncrossing boundary states of C_12.

Pure Python 3.12 standard library only; zero floats, zero asserts.
"""

from collections import deque
from fractions import Fraction as F
from itertools import product
import json
import math
import sys


def require(cond, msg):
    if not cond:
        raise ValueError("Certificate verification failed: " + msg)


# =============================================================================
# PART 1: EXACT RATIONAL LOWER BOUND (p_c^site(Z^2) >= 0.560508)
# =============================================================================

LOWER_STR = "0.560508"
UPPER_STR = "0.6121"

# Active lower-bound certificate parameters (all remaining (j=0) minority
# retention factors w00, h00, w10, h10, w20, h20 equal 1).
D21_10 = "6656481/100000000"
D21_11 = "1300857/20000000"
DR21_10 = "1"
DR21_11 = "1"
D20_10 = "388663/6250000"
D20_11 = "3390969/50000000"
DR20_10 = "4999639/5000000"
DR20_11 = "99997937/100000000"
W21 = "61045137/100000000"
H21 = "99997937/100000000"
W22 = "44998877/50000000"
H22 = "49993399/50000000"
W11 = "341869/400000"
H11 = "1457829/1562500"

Z_LB = "24858169/50000000"
M_LB = "11786929/25000000"
V_HI = "1"
T_LO = "3187681/10000000"
H_LO = "12156559/100000000"


def verify_lower_bound():
    q = F(LOWER_STR)
    p = F(1) - q
    S = F(1) - q * q
    B = F(1) / q
    F_fn = lambda x, y: (p + q * x) / (p + q * x + q * y)

    d21_10, d21_11 = F(D21_10), F(D21_11)
    dr21_10, dr21_11 = F(DR21_10), F(DR21_11)
    d20_10, d20_11 = F(D20_10), F(D20_11)
    dr20_10, dr20_11 = F(DR20_10), F(DR20_11)
    w21, h21 = F(W21), F(H21)
    w22, h22 = F(W22), F(H22)
    w11, h11 = F(W11), F(H11)
    Z, M, V_hi = F(Z_LB), F(M_LB), F(V_HI)
    T_lo, H_lo = F(T_LO), F(H_LO)

    del21_10 = d21_10 * dr21_10
    del21_11 = d21_11 * dr21_11
    del20_10 = d20_10 * dr20_10
    del20_11 = d20_11 * dr20_11

    require(F(0) < q < F(1) and S > q, "root supercriticality S > q")
    for nm, dv, dlv in (
        ("21_10", d21_10, del21_10),
        ("21_11", d21_11, del21_11),
        ("20_10", d20_10, del20_10),
        ("20_11", d20_11, del20_11),
    ):
        require(F(0) <= dlv <= dv < F(1, 2), "admissibility d/delta " + nm)
    require(F(0) <= w21 <= h21 <= F(1), "w21 <= h21")
    require(F(0) <= w22 <= h22 <= F(1), "w22 <= h22")
    require(F(0) <= w11 <= h11 <= F(1), "w11 <= h11")

    def sing_factors(d10, dl10, d11, dl11):
        D10 = q * q + S * d10
        D11 = q * q + S * d11
        a10 = D10 - dl10 * p * q
        b10 = D10 + dl10 * p
        a11 = D11 - dl11 * p * q
        b11 = D11 + dl11 * p
        require(a10 > F(0) and a11 > F(0), "positive singleton denominator")
        return a10, b10, a11, b11, F(1) / (F(1) - 2 * d10), F(1) / (F(1) - 2 * d11)

    a10_21, b10_21, a11_21, b11_21, _, K11_21 = sing_factors(d21_10, del21_10, d21_11, del21_11)
    a10_20, b10_20, a11_20, b11_20, _, K11_20 = sing_factors(d20_10, del20_10, d20_11, del20_11)

    lam21_11 = b11_21 / a11_21
    lam20_11 = b11_20 / a11_20
    J21, J20 = q / a11_21, q / a11_20
    W_sing_21_lo = min(a10_21 / a11_21, b10_21 / b11_21)
    W_sing_21_hi = max(a10_21 / a11_21, b10_21 / b11_21)
    W_sing_20_lo = min(a10_20 / a11_20, b10_20 / b11_20)
    W_sing_20_hi = max(a10_20 / a11_20, b10_20 / b11_20)
    W_doub_21 = (F(1) - 2 * d21_10) / (F(1) - 2 * d21_11)
    W_doub_20 = (F(1) - 2 * d20_10) / (F(1) - 2 * d20_11)

    # Bottom-up inductive closure
    W_m1_hi = F(1) / (F(1) - h11 * p)
    require(F(1) <= W_m1_hi <= B, "W_m1_hi in [1, B]")
    A_m1_hi = max(B, (F(1) - w11 * p) / (F(1) - h11 * p))
    W_hi = max(
        W_m1_hi, W_sing_20_hi, W_doub_20,
        W_sing_21_hi / (F(1) - h21 * p),
        W_doub_21 / (F(1) - h22 * p),
        W_sing_21_hi * W_m1_hi,
        W_doub_21 * W_m1_hi,
        F(1) / (F(1) - p),
    )

    require(F(0) < H_lo <= T_lo <= F(1) <= B, "H_lo/T_lo ordering")
    r_max_m1 = (q * W_m1_hi) / (p + q * T_lo)
    f_hw = F_fn(H_lo, W_hi)
    f_hl21 = F_fn(H_lo, lam21_11 * W_hi)
    f_hl20 = F_fn(H_lo, lam20_11 * W_hi)

    require(F(1) <= (F(1) - w11 * p) / (F(1) - h11 * p) <= B, "fail multiplier 11")
    require(F(1) <= (F(1) - w21 * p) / (F(1) - h21 * p) <= B, "fail multiplier 21")
    require(F(1) <= (F(1) - w22 * p) / (F(1) - h22 * p) <= B, "fail multiplier 22")

    require(T_lo <= f_hw, "T_lo closure (1,0)")
    require(T_lo <= f_hw * (F(1) + w11 * r_max_m1) / (F(1) + h11 * r_max_m1), "T_lo closure (1,1)")
    require(H_lo <= J20 * f_hl20, "H_lo closure (2,0) j=1")
    require(H_lo <= K11_20 * f_hw * f_hw, "H_lo closure (2,0) j=2")
    require(H_lo <= J21 * f_hl21 * (F(1) + w21 * r_max_m1) / (F(1) + h21 * r_max_m1), "H_lo closure (2,1) j=1")
    require(H_lo <= K11_21 * f_hw * f_hw * (F(1) + w22 * r_max_m1) / (F(1) + h22 * r_max_m1), "H_lo closure (2,1) j=2")

    L_m1 = min(F(1) / (F(1) + r_max_m1), F(1) / (F(1) + h11 * r_max_m1))
    r_min_m1 = (q * L_m1) / (p + q * A_m1_hi)

    def f_mod_succ(A_hi, W_m_lo, wc, hc):
        return max(
            F_fn(A_hi * (F(1) + wc * r_min_m1) / (F(1) + hc * r_min_m1), W_m_lo / (F(1) + hc * r_min_m1)),
            F_fn(A_hi * (F(1) + wc * r_max_m1) / (F(1) + hc * r_max_m1), W_m_lo / (F(1) + hc * r_max_m1)),
        )

    def f_mod_fail(A_hi, W_m_lo, wc, hc):
        return F_fn(A_hi * (F(1) - wc * p) / (F(1) - hc * p), W_m_lo / (F(1) - hc * p))

    U = max(
        F_fn(F(1), F(1)), F_fn(A_m1_hi, W_m1_hi), F_fn(A_m1_hi, L_m1),
        f_mod_succ(F(1), F(1), F(1), F(1)), f_mod_fail(F(1), F(1), F(1), F(1)),
        f_mod_succ(B, F(1), F(1), F(1)), f_mod_fail(B, F(1), F(1), F(1)),
        f_mod_succ(F(1), F(1), w11, h11), f_mod_fail(F(1), F(1), w11, h11),
        F_fn(B * B, F(1)), F_fn(J20, W_sing_20_lo), F_fn(K11_20, W_doub_20),
        F_fn(B * B, W_m1_hi), F_fn(B * B, L_m1),
        f_mod_succ(B * B, F(1), F(1), F(1)), f_mod_fail(B * B, F(1), F(1), F(1)),
        f_mod_succ(J21, W_sing_21_lo, w21, h21), f_mod_fail(J21, W_sing_21_lo, w21, h21),
        f_mod_succ(K11_21, W_doub_21, w22, h22), f_mod_fail(K11_21, W_doub_21, w22, h22),
    )

    # Top-down posterior closure with tightened V_hi
    require(F(0) < M <= Z <= F(1) <= V_hi, "M, Z, V_hi ordering")

    def vmaj_20_1_at(v):
        return (b10_20 * q * v + b11_20 * p) / (q * q + a10_20 * q * v + a11_20 * p)

    def vmaj_21_1_at(v, m01, m11):
        return (b10_21 * q * v + b11_21 * p * m11) / (q * q * m01 + a10_21 * q * v + a11_21 * p * m11)

    def vmaj_21_2_at(m01, m11):
        w01 = q * U * m01
        w10_t = (F(1) - 2 * d21_10) * q * Z
        w11_t = (F(1) - 2 * d21_11) * p * m11
        return (w10_t + w11_t) / (w01 + w10_t + w11_t)

    def min_v_out(A_lo, A_hi, W_m_hi, wc, hc):
        return min(
            (q * A_lo * wc + p * hc) / (q * A_lo + p + q * V_hi * W_m_hi),
            (q * A_hi * wc + p * hc) / (q * A_hi + p + q * V_hi * W_m_hi),
        )

    m21_pairs = (
        (F(1) + w21 * r_min_m1, F(1) + h21 * r_min_m1),
        (F(1) + w21 * r_max_m1, F(1) + h21 * r_max_m1),
        (F(1) - w21 * p, F(1) - h21 * p),
    )
    m22_pairs = (
        (F(1) + w22 * r_min_m1, F(1) + h22 * r_min_m1),
        (F(1) + w22 * r_max_m1, F(1) + h22 * r_max_m1),
        (F(1) - w22 * p, F(1) - h22 * p),
    )

    post_checks = [
        V_hi - vmaj_20_1_at(Z),
        V_hi - vmaj_20_1_at(V_hi),
        *[V_hi - vmaj_21_1_at(v, m01, m11) for v in (Z, V_hi) for (m01, m11) in m21_pairs],
        min_v_out(F(1), F(1), F(1), F(1), F(1)) - M,
        min_v_out(F(1), B * B, F(1), F(1), F(1)) - M,
        min_v_out(B, B, F(1), F(1), F(1)) - M,
        min_v_out(f_hw, F(1), F(1), w11, h11) - M,
        min_v_out(B * B, B * B, F(1), F(1), F(1)) - M,
        min_v_out(J21 * f_hl21, J21, W_sing_21_hi, w21, h21) - M,
        min_v_out(K11_21 * f_hw * f_hw, K11_21, W_doub_21, w22, h22) - M,
        F_fn(M, F(1)) - Z,
        (p * (F(1) + h11 * r_min_m1) + q * M) / (p * (F(1) + h11 * r_min_m1) + q * M + q * (F(1) + w11 * r_min_m1)) - Z,
        (p * (F(1) + h11 * r_max_m1) + q * M) / (p * (F(1) + h11 * r_max_m1) + q * M + q * (F(1) + w11 * r_max_m1)) - Z,
        (p * (F(1) - h11 * p) + q * M) / (p * (F(1) - h11 * p) + q * M + q * (F(1) - w11 * p)) - Z,
        vmaj_20_1_at(Z) - Z,
        vmaj_20_1_at(V_hi) - Z,
        ((F(1) - 2 * d20_10) * q * Z + (F(1) - 2 * d20_11) * p) / (q * U + (F(1) - 2 * d20_10) * q * Z + (F(1) - 2 * d20_11) * p) - Z,
        *[vmaj_21_1_at(v, m01, m11) - Z for v in (Z, V_hi) for (m01, m11) in m21_pairs],
        *[vmaj_21_2_at(m01, m11) - Z for (m01, m11) in m22_pairs],
    ]
    for ci, sl in enumerate(post_checks):
        require(sl >= F(0), f"posterior closure index {ci}")

    # Exhaustive 112 raw 4^(m+k) hidden-state upset verification
    states4 = ((0, 0), (0, 1), (1, 0), (1, 1))
    pi4 = (q * q, p * q, p * q, p * p)

    def edge_fn(a, b):
        return (a[0] and b[0]) or (a[1] and b[1]) or (a[0] and b[1])

    raw_count = 0
    for m, k in ((0, 1), (1, 0), (1, 1), (2, 0), (2, 1)):
        n = m + k
        bern = [(q ** mask.bit_count()) * (p ** (n - mask.bit_count())) for mask in range(1 << n)]
        for v in (Z if m == 2 else M, V_hi):
            denom_v = F(1) + q * v
            for sign in (1, -1):
                law = [F(0)] * (1 << n)
                for t_st, wt in zip((1, 2, 3), (q, q * v, p)):
                    src = states4[t_st][::sign]
                    for inds in product(range(4), repeat=n):
                        prob = wt / denom_v
                        for b0 in inds:
                            prob *= pi4[b0]
                        ch = [states4[b0][::sign] for b0 in inds]
                        jm = 0
                        for i in range(m):
                            a_nd, b_nd = src, ch[i]
                            if edge_fn(a_nd, b_nd) if sign == 1 else edge_fn(b_nd, a_nd):
                                jm |= 1 << i
                        if jm == 3 and t_st != 1:
                            if k == 1:
                                dc = d21_10 if t_st == 2 else d21_11
                                delc = del21_10 if t_st == 2 else del21_11
                            else:
                                dc = d20_10 if t_st == 2 else d20_11
                                delc = del20_10 if t_st == 2 else del20_11
                            tilt = delc * (int(inds[0] == 2) - int(inds[1] == 2))
                            opts = ((3, F(1) - 2 * dc), (1, dc + tilt), (2, dc - tilt))
                        else:
                            opts = ((jm, F(1)),)
                        min_conn = False
                        if k:
                            a_nd, b_nd = src, ch[m]
                            min_conn = edge_fn(a_nd, b_nd) if (-sign) == 1 else edge_fn(b_nd, a_nd)
                        for pub, z_opt in opts:
                            require(z_opt >= F(0), "negative thinning probability")
                            rate = F(0)
                            if min_conn:
                                if inds[m] == 1 and t_st != 2:
                                    j_cnt = pub.bit_count()
                                    if (m, j_cnt) == (2, 1):
                                        rate = w21 if t_st == 1 else h21
                                    elif (m, j_cnt) == (2, 2):
                                        rate = w22 if t_st == 1 else h22
                                    elif (m, j_cnt) == (1, 1):
                                        rate = w11 if t_st == 1 else h11
                                    else:
                                        rate = F(1)
                                else:
                                    rate = F(1)
                            law[pub] += prob * z_opt * (F(1) - rate)
                            if k:
                                law[pub | (1 << m)] += prob * z_opt * rate
                require(sum(law) == F(1), "batch law sum != 1")
                for ev in range(1, (1 << (1 << n)) - 1):
                    ids = [i for i in range(1 << n) if (ev >> i) & 1]
                    if all((ev >> (i | (1 << j))) & 1 for i in ids for j in range(n)):
                        gap = sum(law[i] - bern[i] for i in ids)
                        require(gap > F(0), f"upset failed m={m} k={k} sign={sign}")
                        raw_count += 1
    require(raw_count == 112, "expected 112 raw upsets")
    print(f"[lower] Certified p_c^site(Z^2) >= {LOWER_STR} ({q}): {len(post_checks)} posterior closures, {raw_count} upsets.", file=sys.stderr)


# =============================================================================
# PART 2: EXACT INTEGER UPPER BOUND (p_c^site(Z^2) <= 0.6121)
# =============================================================================

Q0_NUM = 50001
Q0_DEN = 100000
P_NUM = 6121
P_DEN = 10000
HALF_DEN = 100000000

SHIFTS = ((0, 0), (2, 0), (2, 2), (0, 2))
REMOVED_FACES = (((1, 1),), ((3, 1),), ((0, 0), (0, 2), (2, 0), (2, 2), (3, 3)), ((1, 3),))

W_FIELDS = (
    (
        51848, 275670, 350906, 103767, 100070, 484189, 133301, 359433, 12313, 0,
        0, 0, 246251, 311138, 51020, 285388, 414091, 821398, 474935, 2364237,
        427976, 668756, 535943, 115434, 287488, 378162, 381586, 398072, 540599, 730297,
        471936, 322470, 63356, 213950, 16150, 90805, 97730, 2367, 652952, 714554,
        809764, 234055, 307868, 324446, 396265, 372339, 397456, 319383, 447234, 146337,
        289741, 300499, 322869, 421300, 989735, 599823, 931988, 828209, 331218, 396951,
        451024, 433441, 264113, 312474, 317257, 496815, 479872, 285240, 666830, 659806,
        496184, 303536, 339915, 156149, 176190, 182008, 340473, 523403, 536875, 597940,
        468167, 397904, 352100, 147258, 22112, 405952, 364910, 504431, 329892, 351835,
        287419, 182456, 239674, 310563, 556394, 370434, 275184, 116327, 723126, 882111,
        628258, 457286, 226154, 303383, 439292, 479480, 658188, 696276, 216581, 153144,
        124201, 260133, 400456, 276419, 286825, 412060, 292556, 393510, 490802, 324736,
        366420, 521413, 498201, 393122, 1164144, 951813, 293194, 268600, 413564, 578240,
        163063, 358316, 359225, 463324, 625623, 1132608,
    ),
    (
        0, 248421, 129862, 70634, 433792, 715070, 465993, 544699, 468571, 175553,
        20482, 0, 1329, 45181, 848931, 753033, 87728, 587153, 810621, 540250,
        204260, 698957, 552853, 277408, 0, 313184, 223930, 0, 3, 0,
        123162, 123534, 356197, 286456, 273423, 238810, 440239, 383366, 85575, 0,
        269701, 408384, 0, 0, 6102, 6, 385990, 269064, 628948, 462752,
        440600, 638757, 827612, 715060, 287337, 533331, 448387, 492785, 79734, 3,
        1229, 223092, 594968, 316047, 26, 360711, 204467, 199242, 6986, 1178,
        523898, 260228, 0, 749681, 131014, 313862, 168, 3854, 155794, 1338049,
        830960, 82718, 166853, 298397, 667096, 957208, 378293, 402868, 220325, 458564,
        1163488, 1274039, 250606, 397422, 266174, 137408, 204247, 76476, 816643, 954760,
        940170, 627790, 102666, 567426, 2476, 0, 7, 338610, 466194, 628571,
        492898, 705504, 1044622, 1000723, 131280, 440380, 0, 0, 376210, 548295,
        738702, 616592, 498199, 502577, 703148, 822914, 551309, 701375, 299367, 530645,
        463219, 1710029, 1433951, 996413, 975502, 910570,
    ),
    (
        8205, 369866, 23738, 1897, 86385, 23366, 21733, 174716, 922, 22010,
        0, 0, 402, 80340, 66, 74090, 255877, 236773, 637439, 612519,
        399853, 625618, 653890, 147582, 416449, 501453, 695648, 422783, 534240, 537999,
        699070, 14314, 18644, 5739, 63349, 9965, 149437, 45364, 1445, 274556,
        523979, 46190, 29034, 212071, 147830, 185004, 151655, 306224, 338624, 314890,
        420208, 238288, 177476, 369942, 519579, 759936, 693954, 1080093, 242999, 355231,
        316924, 330927, 311523, 434841, 254429, 93780, 241905, 320080, 354611, 564353,
        225995, 281438, 238247, 236062, 433556, 170214, 322538, 552977, 444443, 487720,
        684968, 67931, 360051, 216426, 385970, 123966, 387489, 692299, 464139, 438253,
        492835, 236819, 547796, 481241, 661817, 381045, 590821, 688015, 897333, 1352415,
        280482, 152067, 170565, 178537, 242360, 307691, 228397, 485121, 496749, 304100,
        463579, 229557, 591325, 640926, 683907, 354458, 559982, 482732, 775295, 293777,
        536277, 709459, 704152, 262100, 979851, 1581520, 479229, 500173, 608373, 695472,
        694184, 928894, 1100446, 1216753, 1062580, 1495803,
    ),
)

PERIM = (
    (0, 0), (1, 0), (2, 0), (3, 0),
    (3, 1), (3, 2), (3, 3),
    (2, 3), (1, 3), (0, 3),
    (0, 2), (0, 1),
)
PERIM_IDX = [4 * y + x for (x, y) in PERIM]


def build_tile_adj(black_faces):
    adj = [0] * 16
    for y in range(4):
        for x in range(4):
            u = 4 * y + x
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                if 0 <= nx < 4 and 0 <= ny < 4:
                    adj[u] |= 1 << (4 * ny + nx)
    for lx, ly in black_faces:
        require(0 <= lx <= 2 and 0 <= ly <= 2, f"non-interior face {(lx, ly)}")
        u00 = 4 * ly + lx
        adj[u00] |= 1 << (u00 + 5)
        adj[u00 + 5] |= 1 << u00
        adj[u00 + 1] |= 1 << (u00 + 4)
        adj[u00 + 4] |= 1 << (u00 + 1)
    return adj


def boundary_partition(mask, adj):
    seen = 0
    blocks = []
    for u in PERIM_IDX:
        if not ((mask >> u) & 1) or ((seen >> u) & 1):
            continue
        comp = front = 1 << u
        while front:
            nxt = 0
            f = front
            while f:
                lsb = f & -f
                v = lsb.bit_length() - 1
                f ^= lsb
                nxt |= adj[v] & mask & ~comp
            comp |= nxt
            front = nxt
        seen |= comp
        pb = 0
        for bj, v in enumerate(PERIM_IDX):
            if (comp >> v) & 1:
                pb |= 1 << bj
        blocks.append(pb)
    blocks.sort()
    return tuple(blocks)


def part_lt(u, w):
    if u == w:
        return False
    for bu in u:
        if not any((bu & bw) == bu for bw in w):
            return False
    return True


def is_noncrossing_pair(b1, b2):
    pts1 = [i for i in range(12) if (b1 >> i) & 1]
    pts2 = [i for i in range(12) if (b2 >> i) & 1]
    if len(pts1) < 2 or len(pts2) < 2:
        return True
    m = len(pts1)
    for idx in range(m):
        a = pts1[idx]
        b = pts1[(idx + 1) % m]
        if a < b:
            if all(a < q < b for q in pts2):
                return True
        else:
            if all(q > a or q < b for q in pts2):
                return True
    return False


def enumerate_c12():
    nc_cache = {}

    def nc_partitions(items):
        n = len(items)
        if n not in nc_cache:
            def dp(l, r):
                if l >= r:
                    return [()]
                out = []
                def extend(pos, blk, prefix_parts):
                    for rest in dp(pos + 1, r):
                        out.append((blk,) + prefix_parts + rest)
                    for nxt in range(pos + 1, r):
                        for mid in dp(pos + 1, nxt):
                            extend(nxt, blk + (nxt,), prefix_parts + mid)
                extend(l, (l,), ())
                return out
            nc_cache[n] = dp(0, n)
        return [tuple(sum(items[i] for i in grp) for grp in part) for part in nc_cache[n]]

    states = set()
    for s_mask in range(4096):
        if s_mask == 0:
            states.add(())
            continue
        if s_mask == 4095:
            states.add((4095,))
            continue
        start = 0
        while not (((s_mask >> start) & 1) and not ((s_mask >> ((start - 1) % 12)) & 1)):
            start += 1
        runs = []
        i = 0
        while i < 12:
            pos = (start + i) % 12
            if (s_mask >> pos) & 1:
                rm = 0
                while i < 12 and ((s_mask >> ((start + i) % 12)) & 1):
                    rm |= 1 << ((start + i) % 12)
                    i += 1
                runs.append(rm)
            else:
                i += 1
        for part in nc_partitions(tuple(runs)):
            states.add(tuple(sorted(part)))
    return sorted(states)


def build_c12_d2_orbit_dag(states, st_idx):
    n_st = len(states)
    adj_cyc = [(1 << ((v - 1) % 12)) | (1 << ((v + 1) % 12)) for v in range(12)]
    cover_edges = []
    for i, s in enumerate(states):
        um = 0
        for b in s:
            um |= b
        for v in range(12):
            if (um >> v) & 1:
                continue
            nb = 1 << v
            kept = []
            for b in s:
                if b & adj_cyc[v]:
                    nb |= b
                else:
                    kept.append(b)
            kept.append(nb)
            kept.sort()
            cover_edges.append((i, st_idx[tuple(kept)]))
        m = len(s)
        for a in range(m):
            for b in range(a + 1, m):
                merged = s[a] | s[b]
                if all(is_noncrossing_pair(merged, s[c]) for c in range(m) if c != a and c != b):
                    cand = tuple(sorted([merged] + [s[c] for c in range(m) if c != a and c != b]))
                    j = st_idx.get(cand)
                    if j is not None:
                        cover_edges.append((i, j))

    perim_pos = {v: i for i, v in enumerate(PERIM)}
    perms = [
        list(range(12)),
        [perim_pos[(3 - x, y)] for (x, y) in PERIM],
        [perim_pos[(x, 3 - y)] for (x, y) in PERIM],
        [perim_pos[(3 - x, 3 - y)] for (x, y) in PERIM],
    ]

    def apply_perm(st, perm):
        nb = []
        for b in st:
            mm = 0
            for i in range(12):
                if (b >> i) & 1:
                    mm |= 1 << perm[i]
            nb.append(mm)
        nb.sort()
        return tuple(nb)

    state_orb = [-1] * n_st
    orb_states = []
    sym_action = [[0] * n_st for _ in range(4)]
    for s_i, st in enumerate(states):
        for p_k, pm in enumerate(perms):
            sym_action[p_k][s_i] = st_idx[apply_perm(st, pm)]
        if state_orb[s_i] != -1:
            continue
        grp = sorted({sym_action[p_k][s_i] for p_k in range(4)})
        oid = len(orb_states)
        for g in grp:
            state_orb[g] = oid
        orb_states.append(grp)

    orb_edge_rep = {}
    for u, v in cover_edges:
        uo, vo = state_orb[u], state_orb[v]
        if uo != vo and (uo, vo) not in orb_edge_rep:
            orb_edge_rep[(uo, vo)] = (u, v)

    orb_edges = sorted(orb_edge_rep.keys())
    return orb_states, state_orb, sym_action, orb_edges, orb_edge_rep


def build_half_tables():
    def sym_orbits(w, h, fx, fy):
        oid = [-1] * (1 << (w * h))
        sz = []
        perms = [(False, False)]
        if fx:
            perms.append((True, False))
        if fy:
            perms.append((False, True))
        if fx and fy:
            perms.append((True, True))

        def xf(m, bx, by):
            nm = 0
            for y in range(h):
                for x in range(w):
                    if (m >> (y * w + x)) & 1:
                        nx = (w - 1 - x) if bx else x
                        ny = (h - 1 - y) if by else y
                        nm |= 1 << (ny * w + nx)
            return nm

        cnt = 0
        for m in range(1 << (w * h)):
            if oid[m] != -1:
                continue
            grp = sorted({xf(m, bx, by) for bx, by in perms})
            for g in grp:
                oid[g] = cnt
            sz.append(len(grp))
            cnt += 1
        return oid, sz

    oid_H, sz_H = sym_orbits(2, 4, False, True)
    oid_V, sz_V = sym_orbits(4, 2, True, False)
    H_L = [0] * 65536
    H_R = [0] * 65536
    H_sh_L = [0] * 65536
    H_sh_R = [0] * 65536
    for mL in range(256):
        oL = oid_H[mL]
        for mR in range(256):
            oR = oid_H[mR]
            tn = 0
            ts = 0
            for y in range(4):
                for x in range(2):
                    if (mL >> (y * 2 + x)) & 1:
                        tn |= 1 << (4 * y + x)
                        ts |= 1 << (4 * y + (1 - x))
                    if (mR >> (y * 2 + x)) & 1:
                        tn |= 1 << (4 * y + (3 - x))
                        ts |= 1 << (4 * y + (2 + x))
            H_L[tn] = oL
            H_R[tn] = oR
            H_sh_L[ts] = oL
            H_sh_R[ts] = oR

    V_B = [0] * 65536
    V_T = [0] * 65536
    V_sh_B = [0] * 65536
    V_sh_T = [0] * 65536
    for mB in range(256):
        oB = oid_V[mB]
        for mT in range(256):
            oT = oid_V[mT]
            tn = 0
            ts = 0
            for y in range(2):
                for x in range(4):
                    if (mB >> (y * 4 + x)) & 1:
                        tn |= 1 << (4 * y + x)
                        ts |= 1 << (4 * (1 - y) + x)
                    if (mT >> (y * 4 + x)) & 1:
                        tn |= 1 << (4 * (3 - y) + x)
                        ts |= 1 << (4 * (2 + y) + x)
            V_B[tn] = oB
            V_T[tn] = oT
            V_sh_B[ts] = oB
            V_sh_T[ts] = oT

    return sz_H, sz_V, H_L, H_R, H_sh_L, H_sh_R, V_B, V_T, V_sh_B, V_sh_T


class ExactBigIntDinic:
    def __init__(self, n_nodes, orb_edges):
        self.n = n_nodes
        self.src = n_nodes
        self.snk = n_nodes + 1
        E = len(orb_edges)
        total = 2 * E + 4 * n_nodes
        self.head = [-1] * (n_nodes + 2)
        self.to = [0] * total
        self.nxt = [-1] * total
        self.edges_u = [e[0] for e in orb_edges]
        self.edges_v = [e[1] for e in orb_edges]

        idx = 0
        head = self.head
        to = self.to
        nxt = self.nxt
        self.fwd_idx = []
        for u, v in orb_edges:
            to[idx] = v; nxt[idx] = head[u]; head[u] = idx; self.fwd_idx.append(idx); idx += 1
            to[idx] = u; nxt[idx] = head[v]; head[v] = idx; idx += 1
        self.src_idx = []
        for u in range(n_nodes):
            to[idx] = u; nxt[idx] = head[self.src]; head[self.src] = idx; self.src_idx.append(idx); idx += 1
            to[idx] = self.src; nxt[idx] = head[u]; head[u] = idx; idx += 1
        self.snk_idx = []
        for u in range(n_nodes):
            to[idx] = self.snk; nxt[idx] = head[u]; head[u] = idx; self.snk_idx.append(idx); idx += 1
            to[idx] = u; nxt[idx] = head[self.snk]; head[self.snk] = idx; idx += 1

    def solve_sparse_flow(self, num_lo_orb, num_hi_orb):
        tot = sum(num_lo_orb)
        require(tot == sum(num_hi_orb), "orbit mass mismatch")
        peeled = 0
        rem_lo = [0] * self.n
        rem_hi = [0] * self.n
        for u in range(self.n):
            a, b = num_lo_orb[u], num_hi_orb[u]
            if a <= b:
                peeled += a
                rem_hi[u] = b - a
            else:
                peeled += b
                rem_lo[u] = a - b
        rem_tot = tot - peeled
        cap = [0] * len(self.to)
        inf_cap = rem_tot + 1
        for i in self.fwd_idx:
            cap[i] = inf_cap
        for u, w in enumerate(rem_lo):
            cap[self.src_idx[u]] = w
        for u, w in enumerate(rem_hi):
            cap[self.snk_idx[u]] = w

        n_tot = self.n + 2
        src, snk = self.src, self.snk
        head = self.head
        to = self.to
        nxt = self.nxt
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 50000))

        def dfs(u, pushed, level, ptr):
            if pushed == 0 or u == snk:
                return pushed
            e = ptr[u]
            while e != -1:
                ptr[u] = e
                v = to[e]
                c = cap[e]
                if c > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < c else c, level, ptr)
                    if tr > 0:
                        cap[e] -= tr
                        cap[e ^ 1] += tr
                        return tr
                e = nxt[e]
            ptr[u] = -1
            return 0

        q = deque()
        flow_res = 0
        while True:
            level = [-1] * n_tot
            level[src] = 0
            q.clear()
            q.append(src)
            snk_lv = -1
            while q:
                u = q.popleft()
                if snk_lv != -1 and level[u] >= snk_lv:
                    break
                lu1 = level[u] + 1
                e = head[u]
                while e != -1:
                    if cap[e] > 0:
                        v = to[e]
                        if level[v] == -1:
                            level[v] = lu1
                            if v == snk:
                                snk_lv = lu1
                            else:
                                q.append(v)
                    e = nxt[e]
            if level[snk] == -1:
                break
            ptr = list(head)
            while True:
                pushed = dfs(src, inf_cap, level, ptr)
                if pushed == 0:
                    break
                flow_res += pushed

        require(flow_res == rem_tot, f"max-flow deficit {rem_tot - flow_res}")
        sparse = []
        for idx, (u, v) in enumerate(zip(self.edges_u, self.edges_v)):
            f = inf_cap - cap[self.fwd_idx[idx]]
            if f > 0:
                sparse.append((u, v, f))
        return sparse


def verify_upper_bound():
    q0 = F(Q0_NUM, Q0_DEN)
    p_hi = F(P_NUM, P_DEN)
    require(q0 > F(1, 2), "q0 must exceed 1/2 (Kesten 1980)")
    require(F(0) < p_hi < F(1), "p_hi in (0, 1)")

    sz_H, sz_V, H_L, H_R, H_sh_L, H_sh_R, V_B, V_T, V_sh_B, V_sh_T = build_half_tables()
    for j, w in enumerate(W_FIELDS):
        sz = sz_H if j in (0, 2) else sz_V
        require(len(w) == 136 and all(isinstance(v, int) and v >= 0 for v in w), f"invalid W_FIELDS[{j}]")
        require(sum(sz[o] * w[o] for o in range(136)) == HALF_DEN, f"sum mismatch W_FIELDS[{j}]")

    states = enumerate_c12()
    n_st = len(states)
    require(n_st == 31022, "expected 31022 noncrossing C_12 states")
    st_idx = {s: i for i, s in enumerate(states)}
    orb_states, state_orb, sym_action, orb_edges, orb_edge_rep = build_c12_d2_orbit_dag(states, st_idx)
    n_orb = len(orb_states)
    dinic = ExactBigIntDinic(n_orb, orb_edges)

    rem = {(x, y) for x in range(4) for y in range(4) if (x + y) % 2 == 0}
    step_maps = []
    for k in range(4):
        sx, sy = SHIFTS[k]
        if k < 3:
            nx, ny = SHIFTS[k + 1]
            dx, dy = (nx - sx) % 4, (ny - sy) % 4
            require((k in (0, 2) and dx == 2 and dy == 0) or (k == 1 and dx == 0 and dy == 2), "shift mismatch")
        f_in = sorted(((gx - sx) % 4, (gy - sy) % 4) for (gx, gy) in rem if ((gx - sx) % 4) <= 2 and ((gy - sy) % 4) <= 2)
        for gx, gy in REMOVED_FACES[k]:
            require((gx, gy) in rem, f"missing black face {(gx, gy)} at step {k}")
            lx, ly = (gx - sx) % 4, (gy - sy) % 4
            require(0 <= lx <= 2 and 0 <= ly <= 2, f"non-interior face {(gx, gy)} at step {k}")
            rem.remove((gx, gy))
        f_out = sorted(((gx - sx) % 4, (gy - sy) % 4) for (gx, gy) in rem if ((gx - sx) % 4) <= 2 and ((gy - sy) % 4) <= 2)
        adj_in = build_tile_adj(f_in)
        adj_out = build_tile_adj(f_out)
        mp_in = [st_idx[boundary_partition(m, adj_in)] for m in range(65536)]
        mp_out = [st_idx[boundary_partition(m, adj_out)] for m in range(65536)]
        step_maps.append((mp_in, mp_out))
    require(len(rem) == 0, "unremoved black faces remain")

    def bern_full(num, den, mp):
        w_pop = [(num ** k) * ((den - num) ** (16 - k)) for k in range(17)]
        res = [0] * n_st
        for m in range(65536):
            res[mp[m]] += w_pop[m.bit_count()]
        return res, den ** 16

    def half_full(w, i1, i2, mp):
        res = [0] * n_st
        for m in range(65536):
            res[mp[m]] += w[i1[m]] * w[i2[m]]
        return res, HALF_DEN ** 2

    full_lo = (
        bern_full(Q0_NUM, Q0_DEN, step_maps[0][0]),
        half_full(W_FIELDS[0], H_sh_L, H_sh_R, step_maps[1][0]),
        half_full(W_FIELDS[1], V_sh_B, V_sh_T, step_maps[2][0]),
        half_full(W_FIELDS[2], H_sh_L, H_sh_R, step_maps[3][0]),
    )
    full_hi = (
        half_full(W_FIELDS[0], H_L, H_R, step_maps[0][1]),
        half_full(W_FIELDS[1], V_B, V_T, step_maps[1][1]),
        half_full(W_FIELDS[2], H_L, H_R, step_maps[2][1]),
        bern_full(P_NUM, P_DEN, step_maps[3][1]),
    )

    total_lifted = 0
    for k in range(4):
        arr_lo, den_lo = full_lo[k]
        arr_hi, den_hi = full_hi[k]
        g = math.gcd(den_lo, den_hi)
        s_lo = den_hi // g
        s_hi = den_lo // g
        den_common = den_lo * s_lo
        num_lo = [x * s_lo for x in arr_lo]
        num_hi = [x * s_hi for x in arr_hi]
        require(sum(num_lo) == den_common and sum(num_hi) == den_common, "distribution total mismatch")

        orb_lo = [0] * n_orb
        orb_hi = [0] * n_orb
        for s_i in range(n_st):
            vl = num_lo[s_i]
            vh = num_hi[s_i]
            for pk in (1, 2, 3):
                t_i = sym_action[pk][s_i]
                require(num_lo[t_i] == vl and num_hi[t_i] == vh, f"D2 symmetry violated step {k}")
            oid = state_orb[s_i]
            orb_lo[oid] += vl
            orb_hi[oid] += vh

        sparse = dinic.solve_sparse_flow(orb_lo, orb_hi)
        net = [4 * (num_lo[s_i] - num_hi[s_i]) for s_i in range(n_st)]
        step_lifted = 0
        for uo, vo, f_orb in sparse:
            require(f_orb > 0, "nonpositive flow")
            u0, v0 = orb_edge_rep[(uo, vo)]
            e_orbit = sorted({(sym_action[pk][u0], sym_action[pk][v0]) for pk in range(4)})
            w_edge = (4 // len(e_orbit)) * f_orb
            require(w_edge * len(e_orbit) == 4 * f_orb, "non-integer lifted weight")
            for u_s, v_s in e_orbit:
                require(part_lt(states[u_s], states[v_s]), "invalid poset relation u < v")
                net[u_s] -= w_edge
                net[v_s] += w_edge
                step_lifted += 1
        require(all(x == 0 for x in net), f"exact conservation failed at step {k}")
        total_lifted += step_lifted

    print(
        f"[upper] Certified p_c^site(Z^2) <= {UPPER_STR} ({p_hi}): "
        f"4 steps verified across all {n_st} unquotiented C_12 states ({total_lifted} lifted arcs).",
        file=sys.stderr,
    )


def main():
    verify_lower_bound()
    verify_upper_bound()
    print(json.dumps({"interval": [LOWER_STR, UPPER_STR]}))


if __name__ == "__main__":
    main()
