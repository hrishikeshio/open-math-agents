"""Certified enclosure for spin-two-heisenberg-chain-haldane-gap (https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Use rigorous arithmetic (fractions, mpmath.iv, explicit error bounds): floats are not trusted.
Python 3.12, standard library, NumPy and mpmath; no network; 10 minutes, one core, 2 GB."""
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np

# D=12 integer-scaled 1-site rotated MPS tensors B_tilde[m] for m in {-2, -1, 0, 1, 2},
# where A[m] = B_tilde[m] for m != 0 and A[0] = B_tilde[0] / sqrt(6).
# Every factor of sqrt(6) cancels in E and E_h, making 6*E and 12*E_h exact integer matrices.
B_INT_DATA = [
    [[-30, 18, -29, 28, -5, -15, 16, 21, 7, -14, -10, -8], [16, 3, -32, 10, -31, 4, -9, -11, 19, 32, -26, 2], [-29, -27, -27, 2, 36, -20, -57, 5, -17, -50, -52, 10], [26, 9, 6, 7, 19, -10, -7, -2, -13, 21, 20, 8], [-8, -33, 36, 13, 21, -8, -45, 4, -13, -44, -20, 8], [-20, 6, -21, -10, -9, -50, -37, 35, -27, -39, -42, -35], [11, -8, -70, -9, -44, -42, -76, 5, -4, 2, -94, -23], [21, -12, 6, 2, 0, 33, 3, -20, 26, 26, 6, 27], [1, 22, -18, -13, -12, -25, -2, 28, -10, -4, 1, -16], [-17, 37, -56, 23, -40, -40, 6, 30, 0, 6, -29, -33], [-12, -18, -56, 19, -21, -39, -74, 8, -1, -24, -93, -11], [-12, 4, 9, 14, 7, -34, -19, 27, -17, -31, -12, -19]],
    [[-38, -9, 15, 6, 34, 65, 47, -20, 1, 1, 16, 17], [-5, -19, 22, -48, -22, 10, -3, -15, 12, -23, -11, -11], [9, 23, -17, -1, -22, -24, -36, 80, -16, 9, -48, -38], [6, -45, -1, -23, -17, -5, -19, -17, 21, 13, -11, 5], [35, -20, -26, -20, 36, -18, -84, 22, -26, -14, -43, 30], [75, 11, -20, -10, -15, -5, 0, -12, -7, 64, 10, 14], [52, -1, -40, -20, -85, 0, -11, 4, 69, 35, -48, 8], [-21, -16, 79, -16, 22, -7, 0, 17, -12, -58, 23, -12], [3, 13, -17, 27, -20, -5, 65, -15, 18, 29, 37, 12], [9, -29, 15, 13, -13, 62, 37, -65, 30, 37, 8, 28], [15, -9, -43, -11, -39, 7, -37, 22, 35, 5, -79, 4], [17, -9, -37, 5, 28, 17, 10, -11, 13, 26, 5, 41]],
    [[-59, 81, 133, 62, 119, 45, -31, 84, -197, -82, 74, -147], [76, 137, -48, 63, -73, -79, -13, 64, 5, 6, 9, 7], [140, -41, -185, 68, -20, 23, 114, -77, 58, 68, -8, 91], [62, 54, 67, -73, -48, -61, -70, 36, 44, -37, -61, -19], [118, -64, -24, -54, -58, -95, -136, 207, 63, 43, -107, 25], [58, -90, 25, -72, -106, -151, -1, -75, 74, 34, 95, 9], [-27, -19, 108, -73, -139, 8, 101, -78, 113, -90, -48, 38], [76, 62, -82, 37, 185, -54, -85, 54, -152, 1, 56, 125], [-205, -7, 59, 46, 57, 73, 98, -152, -33, 6, 54, 3], [-106, 11, 68, -51, 45, 29, -102, 14, 8, -169, 8, -31], [79, 4, 4, -59, -92, 71, -40, 49, 49, 3, -154, -8], [-148, 6, 99, -2, 22, 2, 37, 119, 0, -41, -18, -88]],
    [[61, -29, -102, 48, 50, -14, -8, -11, -54, 13, 74, 28], [-27, -52, -18, -9, -41, -2, 63, -76, 14, 24, -8, 20], [-98, -17, 70, -26, -23, 17, 10, -8, 9, 11, -15, -35], [48, -7, -27, -8, -24, -32, 10, 0, 19, -2, -6, 49], [59, -46, -26, -24, -20, -32, 27, 5, 38, 11, -50, 45], [-22, 0, 21, -41, -37, -82, 3, -33, 65, 20, 8, 49], [-13, 65, 6, 10, 21, 7, -16, -17, -40, -25, 9, 34], [-6, -67, -5, -1, 5, -29, -17, 80, -7, 54, 17, -3], [-53, 16, 14, 19, 36, 57, -43, -5, -40, -18, 33, -60], [18, 27, 11, 2, 12, 22, -23, 64, -18, 6, -43, 10], [68, -8, -13, -6, -40, 4, 5, 19, 31, -36, -15, 0], [28, 20, -34, 50, 50, 44, 33, -3, -61, 14, -9, -24]],
    [[-122, -60, 55, -42, -30, -48, -25, 33, 32, 87, 16, 14], [-73, 92, 48, -8, 5, 31, -63, -43, 34, -19, 25, -40], [51, 43, -39, 43, 42, 51, -22, -13, -22, -44, 28, -47], [-40, -6, 39, -31, -29, -37, 14, -1, 26, 22, -29, 39], [-31, 10, 47, -33, -25, -20, -7, 15, 29, 14, -30, 14], [-57, 40, 55, -44, -19, -57, 10, -31, 39, 27, -42, 60], [-23, -56, -22, 13, -9, 14, -20, 39, -34, 26, 47, -6], [39, -49, -14, -2, 17, -30, 46, 8, 7, 18, -31, -3], [35, 34, -24, 28, 26, 36, -32, 10, -19, -23, 22, -29], [105, -28, -50, 29, 16, 27, 38, 15, -24, -42, -17, -26], [13, 13, 23, -28, -24, -36, 40, -19, 19, -6, -53, 51], [17, -48, -47, 40, 11, 56, -7, 2, -33, -23, 59, -67]],
]


def certify_mps_t_min():
    """Certify a rigorous lower bound on t_infty = liminf (-E0(L)/L) via D=12 rotated MPS."""
    B_int = np.array(B_INT_DATA, dtype=np.int64)
    D = B_int.shape[1]
    N = D * D

    # Build 6*E in exact int64 arithmetic.
    E6_int = np.zeros((N, N), dtype=np.int64)
    for idx in range(5):
        w = 1 if idx == 2 else 6
        Bm = B_int[idx]
        E6_int += w * np.kron(Bm, Bm)
    assert np.max(np.abs(E6_int)) < (1 << 50)
    E6 = E6_int.astype(np.float64)

    # Build 12*E_h in exact int64 arithmetic.
    # For rotated nearest-neighbor bond h_tilde = -Sz1 Sz2 - 0.5*(Sp1 Sp2 + Sm1 Sm2),
    # 12 * <m1',m2'|h_tilde|m1,m2> * s(m1') s(m2') s(m1) s(m2) is always an exact integer,
    # where s(0) = 1/sqrt(6) and s(m != 0) = 1.
    ms = [-2, -1, 0, 1, 2]
    sp_c = {-2: 2.0, -1: math.sqrt(6.0), 0: math.sqrt(6.0), 1: 2.0}
    sm_c = {-1: 2.0, 0: math.sqrt(6.0), 1: math.sqrt(6.0), 2: 2.0}
    s_fac = [1.0, 1.0, 1.0 / math.sqrt(6.0), 1.0, 1.0]
    H12 = np.zeros((5, 5, 5, 5), dtype=np.float64)
    for i1, m1 in enumerate(ms):
        for i2, m2 in enumerate(ms):
            H12[i1, i2, i1, i2] += -12.0 * m1 * m2 * (s_fac[i1] ** 2) * (s_fac[i2] ** 2)
            if m1 < 2 and m2 < 2:
                H12[i1 + 1, i2 + 1, i1, i2] += -6.0 * sp_c[m1] * sp_c[m2] * s_fac[i1 + 1] * s_fac[i2 + 1] * s_fac[i1] * s_fac[i2]
            if m1 > -2 and m2 > -2:
                H12[i1 - 1, i2 - 1, i1, i2] += -6.0 * sm_c[m1] * sm_c[m2] * s_fac[i1 - 1] * s_fac[i2 - 1] * s_fac[i1] * s_fac[i2]
    H12_int = np.rint(H12).astype(np.int64)
    assert np.max(np.abs(H12 - H12_int)) < 1e-12

    T_int = np.einsum("mab,nbc->mnac", B_int, B_int)
    TH_int = np.einsum("pqmn,mnac->pqac", H12_int, T_int)
    Eh12_int = np.einsum("pqac,pqbd->abcd", T_int, TH_int).reshape(N, N)
    assert np.max(np.abs(Eh12_int)) < (1 << 50)
    Eh12 = Eh12_int.astype(np.float64)

    u = 2.0 ** -53

    def c_matmul_bound(Ar, Ai, Br, Bi):
        n = Ar.shape[1]
        g = (n * u) / (1.0 - n * u)
        P1 = Ar @ Br
        P2 = Ai @ Bi
        P3 = Ar @ Bi
        P4 = Ai @ Br
        Cr = P1 - P2
        Ci = P3 + P4
        aAr, aAi = np.abs(Ar), np.abs(Ai)
        aBr, aBi = np.abs(Br), np.abs(Bi)
        c1 = g / (1.0 - n * u)
        err_r = ((aAr @ aBr) + (aAi @ aBi)) * c1 + u * (np.abs(P1) + np.abs(P2)) / (1.0 - 2.0 * u)
        err_i = ((aAr @ aBi) + (aAi @ aBr)) * c1 + u * (np.abs(P3) + np.abs(P4)) / (1.0 - 2.0 * u)
        err_abs = (err_r + err_i) * (1.0 + 4.0 * u)
        return Cr, Ci, err_abs

    # Similarity transform S from float64 eigendecomposition of E6 (certified below).
    evals, V = np.linalg.eig(E6)
    idx = int(np.argmax(np.abs(evals)))
    perm = [idx] + [i for i in range(N) if i != idx]
    S = V[:, perm].copy()
    assert np.max(np.abs(S[:, 0].imag)) < 1e-10
    S[:, 0] = S[:, 0].real
    for j in range(N):
        S[:, j] /= np.linalg.norm(S[:, j])
    S_inv = np.linalg.inv(S)
    assert np.max(np.abs(S_inv[0, :].imag)) < 1e-10
    S_inv[0, :] = S_inv[0, :].real

    Sr, Si = S.real, S.imag
    Ir, Ii = S_inv.real, S_inv.imag
    Pr, Pi, err_P = c_matmul_bound(Ir, Ii, Sr, Si)
    Delta_res = np.abs((Pr - np.eye(N)) + 1j * Pi) + err_P
    eta = float(np.max(np.sum(Delta_res, axis=1))) * (1.0 + 4.0 * N * u)
    eta_col = float(np.max(np.sum(Delta_res, axis=0))) * (1.0 + 4.0 * N * u)
    assert eta < 0.01 and eta_col < 0.01

    # Row-wise Gershgorin & right-eigenvector bound for M_exact = S^{-1} E6 S.
    ESr, ESi, err_ES = c_matmul_bound(E6, np.zeros_like(E6), Sr, Si)
    Mr, Mi, err_M1 = c_matmul_bound(Ir, Ii, ESr, ESi)
    err_M_tot = err_M1 + ((np.abs(Ir) + np.abs(Ii)) @ err_ES) * (1.0 + 2.0 * N * u)
    M0 = Mr + 1j * Mi
    M_inf = float(np.max(np.sum(np.abs(M0) + err_M_tot, axis=1))) * (1.0 + 4.0 * N * u)
    row_pert = (eta / (1.0 - eta)) * M_inf

    abs_M = np.abs(M0) + err_M_tot
    row_sums = np.sum(abs_M, axis=1)
    radii = (row_sums - np.abs(np.diag(M0))) * (1.0 + 4.0 * N * u) + row_pert
    centers = np.diag(M0)
    assert centers[0].imag == 0.0
    lam1_lo = float(centers[0].real - radii[0])
    lam1_hi = float(centers[0].real + radii[0])
    rho_other = float(np.max(np.abs(centers[1:]) + radii[1:]))
    assert lam1_lo > rho_other > 0.0
    gap_row = float(np.min(np.abs(centers[0] - centers[1:]) - radii[0] - radii[1:]))
    assert gap_row > 0.0
    c_norm = float(np.max(np.abs(M0[1:, 0]) + err_M_tot[1:, 0] + row_pert))
    delta_y = c_norm / gap_row

    # Left-eigenvector bound via M_L = S^T E6^T (S_inv^T).
    ELr, ELi, err_EL = c_matmul_bound(E6.T, np.zeros_like(E6), Ir.T, Ii.T)
    MLr, MLi, err_ML1 = c_matmul_bound(Sr.T, Si.T, ELr, ELi)
    err_ML_tot = err_ML1 + ((np.abs(Sr.T) + np.abs(Si.T)) @ err_EL) * (1.0 + 2.0 * N * u)
    ML0 = MLr + 1j * MLi
    ML_inf = float(np.max(np.sum(np.abs(ML0) + err_ML_tot, axis=1))) * (1.0 + 4.0 * N * u)
    row_pert_L = (eta_col / (1.0 - eta_col)) * ML_inf
    abs_ML = np.abs(ML0) + err_ML_tot
    row_sums_L = np.sum(abs_ML, axis=1)
    radii_L = (row_sums_L - np.abs(np.diag(ML0))) * (1.0 + 4.0 * N * u) + row_pert_L
    centers_L = np.diag(ML0)
    assert centers_L[0].imag == 0.0
    assert float(centers_L[0].real - radii_L[0]) > float(np.max(np.abs(centers_L[1:]) + radii_L[1:])) > 0.0
    gap_L = float(np.min(np.abs(centers_L[0] - centers_L[1:]) - radii_L[0] - radii_L[1:]))
    assert gap_L > 0.0
    c_norm_L = float(np.max(np.abs(ML0[1:, 0]) + err_ML_tot[1:, 0] + row_pert_L))
    delta_z = c_norm_L / gap_L

    v1 = Sr[:, 0]
    w1 = Ir[0, :]
    S2_inf = float(np.max(np.sum(np.abs(Sr[:, 1:]) + np.abs(Si[:, 1:]), axis=1))) * (1.0 + 2.0 * N * u)
    dr_2 = math.sqrt(N) * S2_inf * delta_y
    SL2_inf = float(np.max(np.sum(np.abs(Ir[1:, :].T) + np.abs(Ii[1:, :].T), axis=1))) * (1.0 + 2.0 * N * u)
    w1_inf = float(np.max(np.abs(w1)))
    dl_inf_base = SL2_inf * delta_z
    dl_inf = dl_inf_base + (eta_col / (1.0 - eta_col)) * (w1_inf + dl_inf_base)
    dl_2 = math.sqrt(N) * dl_inf

    lr_err = (N - 1) * delta_y * delta_z + eta * max(1.0, delta_y) * (1.0 + (N - 1) * delta_z)
    assert lr_err < 1e-6
    lr_hi = 1.0 + lr_err

    Eh_v1 = Eh12 @ v1
    num_approx = float(np.dot(w1, Eh_v1))
    gN = (N * u) / (1.0 - N * u)
    err_Ehv = (np.abs(Eh12) @ np.abs(v1)) * (gN / (1.0 - N * u))
    err_dot = (
        float(np.dot(np.abs(w1), np.abs(Eh_v1))) * (gN / (1.0 - N * u))
        + float(np.dot(np.abs(w1), err_Ehv)) * (1.0 + 2.0 * N * u)
    )
    Eh_F = math.sqrt(float(np.sum(Eh12 * Eh12))) * (1.0 + 2.0 * N * u)
    v1_2 = math.sqrt(float(np.dot(v1, v1))) * (1.0 + 2.0 * N * u)
    w1_2 = math.sqrt(float(np.dot(w1, w1))) * (1.0 + 2.0 * N * u)
    num_hi = num_approx + err_dot + Eh_F * (dl_2 * v1_2 + w1_2 * dr_2 + dl_2 * dr_2)
    assert num_hi < 0.0

    # e_MPS = 3 * num / (lam1^2 * lr) <= -t_lo.
    t_lo = 3.0 * (-num_hi) / (lam1_hi * lam1_hi * lr_hi) * (1.0 - 16.0 * u)
    assert math.isfinite(t_lo) and t_lo > 4.75
    return Fraction(t_lo), lam1_lo, rho_other


def certify_cluster_lower_bound(m, f_int):
    """Build exact-radical Z2xZ2 blocks in Sz=0 and certify K_m >= C0_cert * I via Cholesky."""
    c0_f = sum(x * x for x in f_int)
    c_f = [c0_f] + [2 * sum(f_int[j] * f_int[j + r] for j in range(m - r)) for r in range(1, m)]

    pair_groups = {}
    for a in range(m):
        for b in range(a + 1, m):
            key = min((a, b), (m - 1 - b, m - 1 - a))
            pair_groups.setdefault(key, []).append((a, b))
    by_r = {}
    for k in sorted(pair_groups):
        by_r.setdefault(k[1] - k[0], []).append(k)

    # Optimized symmetric pair weights for f = [20, -24, 27, -28, 27, -24, 20].
    raw_x_norm = {
        (0, 1): 0.82407, (1, 2): 2.48722, (2, 3): 4.21710,
        (0, 2): -0.14252, (1, 3): 0.13795,
        (0, 3): -0.09432,
        (0, 4): 0.09110,
        (0, 5): -0.07630,
        (0, 6): 0.06358,
    }
    x_frac = {}
    den = 10000
    for r in range(1, m):
        ks = by_r[r]
        if r == 1:
            for k in ks:
                x_frac[k] = Fraction(round(raw_x_norm[k] * c0_f * den), den)
        else:
            for k in ks[:-1]:
                x_frac[k] = Fraction(round(raw_x_norm[k] * c0_f * den), den)
            dk = ks[-1]
            s_other = sum(len(pair_groups[ok]) * x_frac[ok] for ok in ks[:-1])
            x_frac[dk] = (Fraction(c_f[r], 3) - s_other) / len(pair_groups[dk])

    for r in range(2, m):
        assert sum(len(pair_groups[k]) * x_frac[k] for k in by_r[r]) == Fraction(c_f[r], 3)
    nu_frac = sum(len(pair_groups[k]) * x_frac[k] for k in by_r[1]) - Fraction(c_f[1], 3)
    assert nu_frac > 0

    lcm_den = 1
    for v in x_frac.values():
        lcm_den = math.lcm(lcm_den, v.denominator)
    x_int = {k: int(v * lcm_den) for k, v in x_frac.items()}
    ab_weight = {p: x_int[k] for k, plist in pair_groups.items() if x_int[k] != 0 for p in plist}

    # Enumerate Sz=0 basis states and Z2 (spin-flip) x Z2 (spatial reflection) orbits.
    states = []

    def gen(idx_s, cur, tot):
        if idx_s == m:
            if tot == 0:
                states.append(tuple(cur))
            return
        rem = 2 * (m - 1 - idx_s)
        for v in (-2, -1, 0, 1, 2):
            if abs(tot + v) <= rem:
                cur.append(v)
                gen(idx_s + 1, cur, tot + v)
                cur.pop()

    gen(0, [], 0)
    idx_map = {s: i for i, s in enumerate(states)}
    n = len(states)
    visited = [False] * n
    basis = {(pf, pr): [] for pf in (1, -1) for pr in (1, -1)}
    st_to_b = {(pf, pr): {} for pf in (1, -1) for pr in (1, -1)}

    for i, s in enumerate(states):
        if visited[i]:
            continue
        sF = tuple(-v for v in s)
        sR = s[::-1]
        sFR = tuple(-v for v in sR)
        orb = {s, sF, sR, sFR}
        for st in orb:
            visited[idx_map[st]] = True
        osize = len(orb)
        sc_num = 2 if osize == 1 else 1
        sc_rad2 = 1 if osize == 2 else 0
        for pf in (1, -1):
            for pr in (1, -1):
                vec = {}
                for g_s, sg in ((s, 1), (sF, pf), (sR, pr), (sFR, pf * pr)):
                    k = idx_map[g_s]
                    vec[k] = vec.get(k, 0) + sg
                nonzero = {k: (1 if v > 0 else -1) for k, v in vec.items() if v != 0}
                if nonzero:
                    assert len(nonzero) == osize
                    bi = len(basis[(pf, pr)])
                    basis[(pf, pr)].append((nonzero, sc_num, sc_rad2))
                    for si, sg in nonzero.items():
                        st_to_b[(pf, pr)][si] = (bi, sg, sc_num, sc_rad2)

    cp = {-2: (2, 0), -1: (1, 1), 0: (1, 1), 1: (2, 0)}
    cm = {-1: (2, 0), 0: (1, 1), 1: (1, 1), 2: (2, 0)}

    def mul_rad6(p1, p2):
        n1, r1 = p1
        n2, r2 = p2
        if r1 and r2:
            return n1 * n2 * 6, 0
        return n1 * n2, r1 | r2

    D_common = 8 * lcm_den
    s2 = math.sqrt(2.0)
    s3 = math.sqrt(3.0)
    s6 = math.sqrt(6.0)
    u = 2.0 ** -53

    blocks = {}
    lam_min_est = 1e30
    for sec, blist in basis.items():
        nb = len(blist)
        A0 = np.zeros((nb, nb), dtype=np.int64)
        A2 = np.zeros((nb, nb), dtype=np.int64)
        A3 = np.zeros((nb, nb), dtype=np.int64)
        A6 = np.zeros((nb, nb), dtype=np.int64)
        smap = st_to_b[sec]
        for bi, (nonzero, num_i, rad2_i) in enumerate(blist):
            for si, sg_i in nonzero.items():
                s = states[si]
                for (a, bsite), w_ab in ab_weight.items():
                    va, vb = s[a], s[bsite]
                    if va != 0 and vb != 0:
                        A0[bi, bi] += w_ab * (sg_i * sg_i) * (num_i * num_i) * (2 if rad2_i else 1) * (2 * va * vb)
                    if va < 2 and vb > -2:
                        s2_st = list(s)
                        s2_st[a] += 1
                        s2_st[bsite] -= 1
                        res = smap.get(idx_map[tuple(s2_st)])
                        if res is not None:
                            bj, sg_j, num_j, rad2_j = res
                            op_n, op_r6 = mul_rad6(cp[va], cm[vb])
                            if rad2_i and rad2_j:
                                r2 = 0
                                f2 = 2
                            else:
                                r2 = rad2_i | rad2_j
                                f2 = 1
                            val = w_ab * sg_i * sg_j * num_i * num_j * f2 * op_n
                            if r2 == 0 and op_r6 == 0:
                                A0[bi, bj] += val
                            elif r2 == 1 and op_r6 == 0:
                                A2[bi, bj] += val
                            elif r2 == 0 and op_r6 == 1:
                                A6[bi, bj] += val
                            else:
                                A3[bi, bj] += 2 * val
                    if va > -2 and vb < 2:
                        s2_st = list(s)
                        s2_st[a] -= 1
                        s2_st[bsite] += 1
                        res = smap.get(idx_map[tuple(s2_st)])
                        if res is not None:
                            bj, sg_j, num_j, rad2_j = res
                            op_n, op_r6 = mul_rad6(cm[va], cp[vb])
                            if rad2_i and rad2_j:
                                r2 = 0
                                f2 = 2
                            else:
                                r2 = rad2_i | rad2_j
                                f2 = 1
                            val = w_ab * sg_i * sg_j * num_i * num_j * f2 * op_n
                            if r2 == 0 and op_r6 == 0:
                                A0[bi, bj] += val
                            elif r2 == 1 and op_r6 == 0:
                                A2[bi, bj] += val
                            elif r2 == 0 and op_r6 == 1:
                                A6[bi, bj] += val
                            else:
                                A3[bi, bj] += 2 * val
        assert np.array_equal(A0, A0.T) and np.array_equal(A2, A2.T)
        assert np.array_equal(A3, A3.T) and np.array_equal(A6, A6.T)
        mx = max(int(np.max(np.abs(X))) for X in (A0, A2, A3, A6))
        assert mx < (1 << 50)
        blocks[sec] = (A0, A2, A3, A6)
        M_est = (A0.astype(np.float64) + A2.astype(np.float64) * s2 + A3.astype(np.float64) * s3 + A6.astype(np.float64) * s6) / D_common
        ev0 = float(np.linalg.eigvalsh(M_est)[0])
        if ev0 < lam_min_est:
            lam_min_est = ev0

    # Shift each block by exact integer C0_scaled / D_common below lam_min_est and certify PSD by direct Cholesky residual.
    C0_scaled = math.floor((lam_min_est - 1e-4) * D_common)
    C0_shift = Fraction(C0_scaled, D_common)
    max_delta = 0.0
    for sec, (A0, A2, A3, A6) in blocks.items():
        nb = A0.shape[0]
        A0_s = A0.copy()
        np.fill_diagonal(A0_s, np.diag(A0_s) - C0_scaled)
        A0f = A0_s.astype(np.float64)
        A2f = A2.astype(np.float64)
        A3f = A3.astype(np.float64)
        A6f = A6.astype(np.float64)
        M_s = (A0f + A2f * s2 + A3f * s3 + A6f * s6) / D_common
        M_s = 0.5 * (M_s + M_s.T)
        E_build = (10.0 * u / D_common) * (np.abs(A0f) + 1.5 * np.abs(A2f) + 1.8 * np.abs(A3f) + 2.5 * np.abs(A6f))

        L = np.linalg.cholesky(M_s)
        Q = L @ L.T
        P = 0.5 * (Q + Q.T)
        R = np.abs(M_s - P)
        ones = np.ones(nb, dtype=np.float64)
        absL = np.abs(L)
        row_L_bound = float(np.max(absL @ (absL.T @ ones))) * (1.0 + 4.0 * nb * u)
        g_nb = (nb * u) / (1.0 - nb * u)
        delta_block = (
            float(np.max(np.sum(R + E_build, axis=1))) * (1.0 + 4.0 * nb * u)
            + g_nb * row_L_bound
            + 2.0 * u * float(np.max(np.sum(np.abs(P), axis=1)))
        )
        assert math.isfinite(delta_block) and delta_block < 1e-3
        if delta_block > max_delta:
            max_delta = delta_block

    C0_cert = C0_shift - Fraction(max_delta)
    return C0_cert, nu_frac, c_f, max_delta


# Exact rational interval helpers for pi, arctan, ln, sqrt
def atan_bounds(x: Fraction, terms: int):
    assert 0 < x <= 1
    s = Fraction(0)
    x2 = x * x
    xp = x
    for k in range(terms):
        term = xp / (2 * k + 1)
        s = s + term if k % 2 == 0 else s - term
        xp *= x2
    if terms % 2 == 0:
        return s, s + xp / (2 * terms + 1)
    return s - xp / (2 * terms + 1), s


def pi_bounds():
    a1_lo, a1_hi = atan_bounds(Fraction(1, 5), 24)
    a2_lo, a2_hi = atan_bounds(Fraction(1, 239), 12)
    return 16 * a1_lo - 4 * a2_hi, 16 * a1_hi - 4 * a2_lo


def ln_gt1_bounds(y: Fraction, terms: int = 30):
    assert y > 1

    def ln_near_1(x: Fraction, nterms: int):
        t = (x - 1) / (x + 1)
        t2 = t * t
        tp = t
        s = Fraction(0)
        for j in range(nterms):
            s += tp / (2 * j + 1)
            tp *= t2
        tail = 2 * tp / ((2 * nterms + 1) * (1 - t2))
        if t >= 0:
            return 2 * s, 2 * s + tail
        return 2 * s + tail, 2 * s

    ln2_lo, ln2_hi = ln_near_1(Fraction(2), 30)
    k = 0
    z = y
    while z > Fraction(4, 3):
        z /= 2
        k += 1
    lnz_lo, lnz_hi = ln_near_1(z, terms)
    return k * ln2_lo + lnz_lo, k * ln2_hi + lnz_hi


def sqrt_bounds(q: Fraction, digits: int = 40):
    assert q > 0
    scale = 10 ** (2 * digits)
    num = q.numerator * scale
    den = q.denominator
    n_floor = math.isqrt(num // den)
    n_ceil = math.isqrt((num + den - 1) // den)
    if n_ceil * n_ceil * den < num:
        n_ceil += 1
    D = Fraction(10 ** digits)
    return Fraction(n_floor) / D, Fraction(n_ceil) / D


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def exact_integral_bounds(c_f):
    """Exact Fraction bounds on I1(phi_tilde) and I2(phi_tilde) for u=100, v=3."""
    m = len(c_f)
    d_list = [Fraction(c_f[r] * ((-1) ** r)) for r in range(m)]

    alpha = [Fraction(0)] * (m + 1)
    for r in range(m):
        dr = d_list[r]
        alpha[r] += dr / 2
        if r == 0:
            alpha[1] += dr / 2
        elif r == 1:
            alpha[0] += dr / 4
            alpha[2] += dr / 4
        else:
            alpha[r - 1] += dr / 4
            alpha[r + 1] += dr / 4

    T_polys = [[Fraction(1)], [Fraction(1), Fraction(-2)]]
    x_poly = [Fraction(1), Fraction(-2)]
    for _ in range(2, m):
        two_x_Tr = poly_mul([Fraction(2)], poly_mul(x_poly, T_polys[-1]))
        nxt = [Fraction(0)] * max(len(two_x_Tr), len(T_polys[-2]))
        for i, v in enumerate(two_x_Tr):
            nxt[i] += v
        for i, v in enumerate(T_polys[-2]):
            nxt[i] -= v
        T_polys.append(nxt)

    beta = [Fraction(0)] * m
    for r in range(m):
        for p, coeff in enumerate(T_polys[r]):
            beta[p] += d_list[r] * coeff

    u_py, v_py = Fraction(100), Fraction(3)
    s_py = 2 * u_py * v_py / (u_py * u_py + v_py * v_py)
    c_py = (u_py * u_py - v_py * v_py) / (u_py * u_py + v_py * v_py)
    assert s_py * s_py + c_py * c_py == 1

    sin_2n = [Fraction(0)]
    zr, zi = Fraction(1), Fraction(0)
    c2 = c_py * c_py - s_py * s_py
    s2 = 2 * s_py * c_py
    for _ in range(1, m + 1):
        zr, zi = zr * c2 - zi * s2, zr * s2 + zi * c2
        sin_2n.append(zi)

    phi_lo, phi_hi = atan_bounds(v_py / u_py, 18)
    phi_lo *= 2
    phi_hi *= 2

    assert alpha[0] >= 0
    I1_lo = alpha[0] * phi_lo
    I1_hi = alpha[0] * phi_hi
    for n in range(1, m + 1):
        term = alpha[n] * sin_2n[n] / (2 * n)
        I1_lo += term
        I1_hi += term

    ln_lo, ln_hi = ln_gt1_bounds(1 / s_py, 30)
    I2_tail = Fraction(0)
    s2p = s_py * s_py
    for p in range(1, m):
        I2_tail += beta[p] / (2 * p) * (1 - s2p)
        s2p *= s_py * s_py
    assert beta[0] >= 0
    I2_lo = beta[0] * ln_lo + I2_tail
    I2_hi = beta[0] * ln_hi + I2_tail
    return I1_hi, I2_hi


def enclosure():
    t0 = time.time()
    m = 7
    f_int = [20, -24, 27, -28, 27, -24, 20]

    t_min, lam1_lo, rho_other = certify_mps_t_min()
    print(f"[mps] t_min = {float(t_min):.8f}, lam1_lo={lam1_lo:.2f} > rho_other={rho_other:.2f}", file=sys.stderr)

    C0_cert, nu_frac, c_f, max_delta = certify_cluster_lower_bound(m, f_int)
    L_cert = 2 * c_f[0] + C0_cert + nu_frac * t_min
    print(f"[cluster] C0_cert/c0={float(C0_cert/c_f[0]):.6f}, delta={max_delta:.2e}, LHS={float(L_cert/c_f[0]):.6f}", file=sys.stderr)

    I1_hi, I2_hi = exact_integral_bounds(c_f)
    pi_lo, _ = pi_bounds()
    _, sq_t6_hi = sqrt_bounds(t_min / 6, 40)

    # R(b, t_min) <= A_num / b + B_num
    A_num = Fraction(8, 3) * t_min * I1_hi / pi_lo
    B_num = Fraction(2, 1) * sq_t6_hi * I2_hi / pi_lo

    assert L_cert > B_num and nu_frac * t_min > B_num
    b_thresh_1 = A_num / (L_cert - B_num)
    b_thresh_2 = A_num / (nu_frac * t_min - B_num)
    b_thresh = max(b_thresh_1, b_thresh_2)

    # Round strictly UP to 5 decimal places in exact rational arithmetic, then verify both inequalities!
    q_grid = 100000
    p_grid = (b_thresh.numerator * q_grid) // b_thresh.denominator + 1
    b_cert = Fraction(p_grid, q_grid)

    R_hi = A_num / b_cert + B_num
    assert L_cert > R_hi, "Contradiction inequality failed"
    assert nu_frac * t_min >= R_hi, "Concavity/slope elimination failed"
    print(f"[dls] b_thresh={float(b_thresh):.8f}, b_cert={b_cert} ({float(b_cert):.6f}), elapsed={time.time()-t0:.2f}s", file=sys.stderr)
    return Fraction(0), b_cert


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
