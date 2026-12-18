#!/usr/bin/env python3
"""Certified two-sided enclosure for the Berezinskii-Kosterlitz-Thouless critical
temperature T_c = 1 / beta_c of the square-lattice classical XY model:

    T_c in [310796899/1000000000, 2000/1929] ~= [0.310796899, 1.036806636]

1. Lower bound T_c >= 310796899/1000000000 (beta_c <= 3.217535317):
   Asymmetric van Engelenburg-Lis (CMP 2023) triangulation-and-Ginibre reduction +
   Lammers (PTRF 2022, Theorem 2.1) excited-potential delocalisation with split
   beta_0 = J_1 + J_2 (J_1 = 1159319921/10^9, J_2 = 2058215396/10^9), certified
   purely in exact stdlib fractions.Fraction arithmetic (I_1(J_1)/I_0(J_1) >= 1/2
   and (I_1(J_2)/I_0(J_2))^2 >= 1/2 via positive power series + geometric tail).

2. Upper bound T_c <= 2000/1929 ~= 1.036806636 (beta_c >= 1929/2000 = 0.9645):
   - Direct XY McBryan-Spencer clamped logarithmic contour shift + Ginibre GKS-II
     monotonicity proves C_beta(n) <= K(beta) n^{-eta} with
     eta = 1/2 - pi * B * E_XY(B) / 8 > 1/4 for 0 < beta < B whenever B * E_XY(B) < 2/pi.
     Combined with Theorem 1.1 of OpenAI (September 24, 2026; Family 216), this rules out
     beta_c < B, so T_c <= 1/B = 2000/1929.
   - Ginibre wired-strip convexity on width W = 7 with center row c = 3 and d = 1/350:
     E_XY(B) <= (log lam_7(d) - log lam_7(0)) / d.
   - Lower bound on lam_7(0): zero-aliasing positive truncated Fourier Rayleigh
     quotient on [-4, 4]^7 with bond truncation L = 6, outward-rounded float64
     arithmetic and chunked Higham Theorem 3.1 bounds accumulated in 50-digit mpmath.iv.
   - Upper bound on lam_7(d): Fourier orthogonal split A(d) = H^{1/2} V H^{1/2} into
     P = [-7, 7]^7 and Q = I - P gives lam_max(A) <= lam_max(A_PP) + lam_max(A_QQ);
     lam_max(A_QQ) <= ||V||_{L^2} sqrt(sum_{k in Q} h_k(d)^2) via Schur's test and
     exact Bessel Parseval identities in 50-digit mpmath.iv; lam_max(A_PP) is bounded
     above by the M = 15 discretized real-space transfer operator via Poisson
     summation, certified by a single spin-flip slice-streamed, zero-BLAS, explicitly
     outward-rounded float64 Collatz-Wielandt pass from 50-digit mpmath.iv kernels.

All certification checks raise ValueError via require() (no assert statements, safe
under python -O).
"""

from fractions import Fraction
import gc
import json
import math
import time
import numpy as np
import mpmath as mp


# ==============================================================================
# 0. Safe validation and outward-rounded IEEE-754 / 50-digit mpmath.iv helpers
# ==============================================================================

_U = 2.0 ** (-53)
_TINY = 2.0 ** (-900)
_E_UP = 1.0 + 4.0 * _U
_E_DN = 1.0 - 4.0 * _U

mp.mp.dps = 50
mp.iv.dps = 50


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _dn_pos(x):
    return np.maximum(0.0, x * _E_DN - _TINY)


def _up_pos(x):
    return x * _E_UP + _TINY


def _up_inplace(arr) -> None:
    arr *= _E_UP
    arr += _TINY


def _up_mul_add_inplace(acc, scalar, b_arr, tmp) -> None:
    np.multiply(scalar, b_arr, out=tmp)
    tmp *= _E_UP
    tmp += _TINY
    acc += tmp
    acc *= _E_UP
    acc += _TINY


def iv_const(mp_iv_val) -> tuple[float, float]:
    lo = float(mp_iv_val.a)
    while mp.mpf(lo) > mp_iv_val.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(mp_iv_val.b)
    while mp.mpf(hi) < mp_iv_val.b:
        hi = float(np.nextafter(hi, np.inf))
    require(
        mp.mpf(lo) <= mp_iv_val.a and mp.mpf(hi) >= mp_iv_val.b,
        "iv_const enclosure check failed",
    )
    return lo, hi


def mp_iv_besseli(m: int, x_iv, terms: int = 40):
    """Certified 50-digit mpmath.iv enclosure of I_m(x) via positive series + tail."""
    m = abs(int(m))
    require(x_iv.a >= 0, "x_iv must be nonnegative")
    half = x_iv / 2
    half2 = half * half
    t = mp.iv.mpf(1)
    for k in range(1, m + 1):
        t = t * half / k
    s = t
    for j in range(1, terms):
        t = t * half2 / (j * (j + m))
        s = s + t
    t_next = t * half2 / (terms * (terms + m))
    r = half2 / ((terms + 1) * (terms + m + 1))
    require(r.b < mp.mpf("0.5"), "Bessel geometric tail ratio >= 0.5")
    tail = mp.iv.mpf([0, (t_next / (1 - r)).b])
    res = s + tail
    ref = mp.besseli(m, x_iv.mid)
    require(abs(res.mid - ref) <= mp.mpf("1e-25") * max(mp.mpf(1), ref), "Bessel series disagreed with mpmath.besseli")
    return res


# ==============================================================================
# 1. Exact Fraction lower bound on T_c (asymmetric van Engelenburg-Lis + Lammers)
# ==============================================================================

def fraction_bessel_i_enclosure(k: int, x: Fraction, n_terms: int = 35) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure lo < I_k(x) < hi for k in {0, 1}, x > 0."""
    require(k in (0, 1) and x > 0 and n_terms >= 1, "invalid arguments to fraction_bessel_i_enclosure")
    half = x / 2
    half2 = half * half
    t = Fraction(1, 1) if k == 0 else half
    partial = t
    for m in range(1, n_terms):
        t = t * half2 / (m * (m + k))
        partial += t
    t_next = t * half2 / (n_terms * (n_terms + k))
    r = half2 / ((n_terms + 1) * (n_terms + k + 1))
    require(r < 1, "Bessel tail ratio >= 1")
    hi = partial + t_next / (1 - r)
    return partial, hi


def certify_lower_bound_Tc() -> tuple[Fraction, Fraction]:
    """Certify beta_c <= J1 + J2 and T_c >= 310796899/1000000000 in exact Fraction."""
    j1 = Fraction(1159319921, 10**9)
    j2 = Fraction(2058215396, 10**9)
    n_terms = 35

    _, i0_j1_hi = fraction_bessel_i_enclosure(0, j1, n_terms)
    i1_j1_lo, _ = fraction_bessel_i_enclosure(1, j1, n_terms)
    require(2 * i1_j1_lo >= i0_j1_hi, "Failed to certify I_1(J1)/I_0(J1) >= 1/2")

    _, i0_j2_hi = fraction_bessel_i_enclosure(0, j2, n_terms)
    i1_j2_lo, _ = fraction_bessel_i_enclosure(1, j2, n_terms)
    require(2 * i1_j2_lo * i1_j2_lo >= i0_j2_hi * i0_j2_hi, "Failed to certify (I_1(J2)/I_0(J2))^2 >= 1/2")

    beta_upper = j1 + j2
    t_lo_exact = Fraction(1, 1) / beta_upper
    t_lo_claim = Fraction(310796899, 1000000000)
    require(t_lo_claim <= t_lo_exact, "Claimed lower endpoint exceeds certified 1/(J1+J2)")
    return beta_upper, t_lo_claim


# ==============================================================================
# 2. Schur-test L^2 Fourier tail bound for W = 7 wired strip
# ==============================================================================

def schur_tail_bound(W: int, B_iv, delta_iv, K: int = 7):
    """Rigorous 50-digit mpmath.iv upper bound on lambda_max(A_QQ) for Q = I - P_M.

    For A = H^{1/2} V H^{1/2} in Fourier space with P projecting onto [-K, K]^W and
    Q = I - P: since V >= 0, <u, A u> <= lambda_max(A_PP) + lambda_max(A_QQ).
    By Schur's test on positive matrix A_QQ with weight w_k = sqrt(h_k):
        lambda_max(A_QQ) <= ||V||_{L^2} * sqrt(sum_{k in Q} h_k(delta)^2),
    with exact Parseval identities ||V||_{L^2}^2 = sum_m I_m(2B)^{W+1} and
    sum_{k in Z} I_k(x)^2 = I_0(2x).
    """
    twoB = 2 * B_iv
    m_max = 35
    v_l2_sq = mp_iv_besseli(0, twoB, 40) ** (W + 1)
    for m in range(1, m_max + 1):
        v_l2_sq = v_l2_sq + 2 * (mp_iv_besseli(m, twoB, 40) ** (W + 1))
    i_tail = mp_iv_besseli(m_max + 1, twoB, 40)
    r_m = (twoB / (2 * (m_max + 2))).b
    require(r_m < mp.mpf("0.1"), "V L^2 tail ratio too large")
    v_tail = 2 * (i_tail ** (W + 1)) / (1 - mp.iv.mpf(r_m) ** (W + 1))
    v_l2 = mp.iv.sqrt(v_l2_sq + mp.iv.mpf([0, v_tail.b]))

    def axis_sq_tail(x_iv):
        t = mp.iv.mpf(0)
        for k in range(K + 1, 26):
            t = t + mp_iv_besseli(k, x_iv, 40) ** 2
        i26 = mp_iv_besseli(26, x_iv, 40)
        r_k = (x_iv / (2 * 27)).b
        require(r_k < mp.mpf("0.1"), "axis tail ratio too large")
        return 2 * (t + (i26 ** 2) / (1 - mp.iv.mpf(r_k * r_k)))

    bd = B_iv + delta_iv
    tot_B = mp_iv_besseli(0, 2 * B_iv, 45)
    tot_Bd = mp_iv_besseli(0, 2 * bd, 45)
    t_B = axis_sq_tail(B_iv)
    t_Bd = axis_sq_tail(bd)
    sum_Q_h2 = t_Bd * (tot_B ** (W - 1)) + (W - 1) * t_B * tot_Bd * (tot_B ** (W - 2))
    return v_l2 * mp.iv.sqrt(sum_Q_h2)


# ==============================================================================
# 3. Zero-aliasing Fourier Rayleigh quotient lower bound on lam_W(0)
# ==============================================================================

def fourier_lower_bound(W: int, B_iv, K0: int = 4, L_bond: int = 6):
    """Certified lower bound on lam_W(0) via nonnegative truncated Fourier Rayleigh quotient."""
    M0 = 2 * K0 + 1
    sq_ib_dn = np.array(
        [iv_const(mp.iv.sqrt(mp_iv_besseli(k, B_iv, 40)))[0] for k in range(-K0, K0 + 1)],
        dtype=np.float64,
    )
    im_dn = np.array(
        [iv_const(mp_iv_besseli(m, B_iv, 40))[0] for m in range(-L_bond, L_bond + 1)],
        dtype=np.float64,
    )
    sqH = np.ones((M0,) * W, dtype=np.float64)
    for ax in range(W):
        sh = [1] * W
        sh[ax] = M0
        sqH = _dn_pos(sqH * sq_ib_dn.reshape(sh))

    def apply_V_trunc(arr, rigorous: bool):
        mul = (lambda a, b: _dn_pos(a * b)) if rigorous else (lambda a, b: a * b)
        add = (lambda a, b: _dn_pos(a + b)) if rigorous else (lambda a, b: a + b)
        cur = arr
        for ax in (0, W - 1):
            nxt = np.zeros_like(cur)
            for m in range(-L_bond, L_bond + 1):
                w = im_dn[m + L_bond]
                if m == 0:
                    nxt = add(nxt, mul(w, cur))
                elif m > 0:
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(m, M0)
                    ss[ax] = slice(0, M0 - m)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
                else:
                    am = -m
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(0, M0 - am)
                    ss[ax] = slice(am, M0)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
            cur = nxt
        for ax in range(W - 1):
            nxt = np.zeros_like(cur)
            for m in range(-L_bond, L_bond + 1):
                w = im_dn[m + L_bond]
                if m == 0:
                    nxt = add(nxt, mul(w, cur))
                elif m > 0:
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(m, M0)
                    ss[ax] = slice(0, M0 - m)
                    sd[ax + 1] = slice(0, M0 - m)
                    ss[ax + 1] = slice(m, M0)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
                else:
                    am = -m
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(0, M0 - am)
                    ss[ax] = slice(am, M0)
                    sd[ax + 1] = slice(am, M0)
                    ss[ax + 1] = slice(0, M0 - am)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
            cur = nxt
        return cur

    c = sqH.copy()
    c /= np.linalg.norm(c)
    for _ in range(15):
        wvec = sqH * apply_V_trunc(sqH * c, rigorous=False)
        c = wvec / np.linalg.norm(wvec)
    c = np.maximum(c, 0.0)
    require(float(c.min()) >= 0.0 and float(c.max()) > 0.0, "invalid Fourier test vector")

    tc_dn = _dn_pos(sqH * c)
    vtc_dn = apply_V_trunc(tc_dn, rigorous=True)

    # Accumulate numerator lower bound and denominator upper bound via Higham Thm 3.1 in 50-digit mpmath.iv
    prods = _dn_pos(tc_dn * vtc_dn).ravel()
    csq_up = _up_pos(c * c).ravel()
    require(bool(np.all(np.isfinite(prods))) and bool(np.all(np.isfinite(csq_up))), "nonfinite Fourier sum")

    num_iv = mp.iv.mpf(0)
    den_iv = mp.iv.mpf(0)
    chunk = 65536
    u_iv = mp.iv.mpf(2) ** (-53)
    for i in range(0, len(prods), chunk):
        ch = prods[i : i + chunk]
        s = float(np.sum(ch))
        gam = mp.iv.mpf(2 * len(ch)) * u_iv
        num_iv = num_iv + mp.iv.mpf(s) / (1 + gam)

        ch2 = csq_up[i : i + chunk]
        s2 = float(np.sum(ch2))
        gam2 = mp.iv.mpf(2 * len(ch2)) * u_iv
        den_iv = den_iv + mp.iv.mpf(s2) / (1 - gam2)

    lam0_lo = (num_iv / den_iv).a
    del sqH, c, tc_dn, vtc_dn, prods, csq_up
    gc.collect()
    return lam0_lo


# ==============================================================================
# 4. Spin-flip slice-streamed M=15 zero-BLAS Collatz-Wielandt upper bound
# ==============================================================================

def rev_all_axes(arr, n_axes: int):
    """Exact index reversal j -> (M - j) mod M across all axes (spin-flip phi -> -phi)."""
    tmp = arr
    for ax in range(n_axes):
        tmp = np.roll(np.flip(tmp, axis=ax), 1, axis=ax)
    return tmp


def cw_upper_bound(W: int, B_iv, d_iv, K: int = 7, center_ax: int = 3) -> float:
    """Rigorous zero-BLAS outward-rounded Collatz-Wielandt upper bound on T_W^{(M)}(d)."""
    M = 2 * K + 1
    H_HALF = K + 1
    two_pi = 2 * mp.iv.pi

    B_edge_hi = np.array(
        [iv_const(mp.iv.exp(B_iv * mp.iv.cos(a * two_pi / M)))[1] for a in range(M)],
        dtype=np.float64,
    )
    P_edge_hi = np.zeros((M, M), dtype=np.float64)
    K0_hi = np.zeros((M, M), dtype=np.float64)
    Kd_hi = np.zeros((M, M), dtype=np.float64)
    for a in range(M):
        for b in range(M):
            cd_iv = mp.iv.cos((a - b) * two_pi / M)
            P_edge_hi[a, b] = iv_const(mp.iv.exp(B_iv * cd_iv))[1]
            K0_hi[a, b] = iv_const(mp.iv.exp(B_iv * cd_iv) / M)[1]
            Kd_hi[a, b] = iv_const(mp.iv.exp((B_iv + d_iv) * cd_iv) / M)[1]

    def make_Vs_32(s: int):
        Vs = np.full((M,) * (W - 1), B_edge_hi[s], dtype=np.float64)
        Vs *= P_edge_hi[s, :].reshape([M] + [1] * (W - 2))
        for i in range(1, W - 1):
            sh = [1] * (W - 1)
            sh[i - 1] = M
            sh[i] = M
            Vs *= P_edge_hi.reshape(sh)
        Vs *= B_edge_hi.reshape([1] * (W - 2) + [M])
        return Vs.astype(np.float32)

    def fill_Vs_hi(s: int, out) -> None:
        out.fill(B_edge_hi[s])
        np.multiply(out, P_edge_hi[s, :].reshape([M] + [1] * (W - 2)), out=out)
        _up_inplace(out)
        for i in range(1, W - 1):
            sh = [1] * (W - 1)
            sh[i - 1] = M
            sh[i] = M
            np.multiply(out, P_edge_hi.reshape(sh), out=out)
            _up_inplace(out)
        np.multiply(out, B_edge_hi.reshape([1] * (W - 2) + [M]), out=out)
        _up_inplace(out)

    # Heuristic float32 power iteration on the spin-flip symmetric subspace (slices 0..K)
    # to construct the positive Collatz-Wielandt test vector v > 0.
    v = np.empty((H_HALF,) + (M,) * (W - 1), dtype=np.float32)
    for s in range(H_HALF):
        v[s] = (make_Vs_32(s).astype(np.float64) ** 0.75).astype(np.float32)
    nrm_sq = 0.0
    for s in range(H_HALF):
        nrm_sq += float(np.sum(v[s].astype(np.float64) ** 2)) * (1.0 if s == 0 else 2.0)
    v /= np.float32(math.sqrt(nrm_sq))

    K0_T32 = K0_hi.T.astype(np.float32)
    Kd_T32 = Kd_hi.T.astype(np.float32)
    K0_pos_32 = K0_hi[:H_HALF, :H_HALF].astype(np.float32)
    K0_neg_32 = K0_hi[:H_HALF, M - 1 : H_HALF - 1 : -1].astype(np.float32)

    v_rev = np.empty((H_HALF - 1,) + v.shape[1:], dtype=np.float32)
    v_next = np.empty_like(v)
    n_flat = v[0].size
    blk = 1_500_000

    for it in range(21):
        for j in range(1, H_HALF):
            v_rev[j - 1] = rev_all_axes(v[j], W - 1)
        v_mat = v.reshape(H_HALF, n_flat)
        vr_mat = v_rev.reshape(H_HALF - 1, n_flat)
        vn_mat = v_next.reshape(H_HALF, n_flat)
        for st in range(0, n_flat, blk):
            en = min(n_flat, st + blk)
            vn_mat[:, st:en] = K0_pos_32 @ v_mat[:, st:en] + K0_neg_32 @ vr_mat[:, st:en]
        min_r = 1e99
        max_r = 0.0
        for s in range(H_HALF):
            buf = v_next[s]
            for ax in range(1, W):
                KT = Kd_T32 if ax == center_ax else K0_T32
                if ax == W - 1:
                    buf = (buf.reshape(-1, M) @ KT).reshape(buf.shape)
                elif ax == 1:
                    buf = (KT.T @ buf.reshape(M, -1)).reshape(buf.shape)
                else:
                    sw = np.swapaxes(buf, ax - 1, W - 2)
                    buf = np.swapaxes((sw.reshape(-1, M) @ KT).reshape(sw.shape), ax - 1, W - 2).copy()
            buf *= make_Vs_32(s)
            v_next[s] = buf
            if it >= 16:
                ratios = buf.astype(np.float64) / v[s].astype(np.float64)
                min_r = min(min_r, float(ratios.min()))
                max_r = max(max_r, float(ratios.max()))
        nrm_sq = 0.0
        for s in range(H_HALF):
            nrm_sq += float(np.sum(v_next[s].astype(np.float64) ** 2)) * (1.0 if s == 0 else 2.0)
        inv_nrm = np.float32(1.0 / math.sqrt(nrm_sq))
        for s in range(H_HALF):
            np.multiply(v_next[s], inv_nrm, out=v[s])
        if it >= 16 and max_r - min_r < 2e-6:
            break

    del v_next
    for j in range(1, H_HALF):
        v_rev[j - 1] = rev_all_axes(v[j], W - 1)
    gc.collect()

    # Single zero-BLAS outward-rounded float64 Collatz-Wielandt verifying pass
    buf = np.empty((M,) * (W - 1), dtype=np.float64)
    out_m = np.empty((M,) + (M,) * (W - 2), dtype=np.float64)
    tmp1 = np.empty((M,) * (W - 1), dtype=np.float64)
    tmp2 = np.empty((M,) * (W - 1), dtype=np.float64)
    tmp_sub = np.empty((M,) * (W - 2), dtype=np.float64)
    cw_hi = 0.0

    for s in range(H_HALF):
        np.copyto(tmp2, v[0], casting="safe")
        np.multiply(K0_hi[s, 0], tmp2, out=buf)
        _up_inplace(buf)
        for j in range(1, H_HALF):
            np.copyto(tmp2, v[j], casting="safe")
            _up_mul_add_inplace(buf, K0_hi[s, j], tmp2, tmp1)
            np.copyto(tmp2, v_rev[j - 1], casting="safe")
            _up_mul_add_inplace(buf, K0_hi[s, M - j], tmp2, tmp1)
        for ax in range(1, W):
            K = Kd_hi if ax == center_ax else K0_hi
            buf_m = np.moveaxis(buf, ax - 1, 0)
            for a in range(M):
                acc = out_m[a]
                np.multiply(K[a, 0], buf_m[0], out=acc)
                _up_inplace(acc)
                for b in range(1, M):
                    np.multiply(K[a, b], buf_m[b], out=tmp_sub)
                    _up_inplace(tmp_sub)
                    acc += tmp_sub
                    _up_inplace(acc)
            np.copyto(buf, np.moveaxis(out_m, 0, ax - 1))
        fill_Vs_hi(s, tmp1)
        np.multiply(buf, tmp1, out=buf)
        _up_inplace(buf)
        np.copyto(tmp2, v[s], casting="safe")
        tmp2 *= _E_DN
        tmp2 -= _TINY
        require(float(tmp2.min()) > 0.0 and bool(np.all(np.isfinite(tmp2))), "invalid v_dn")
        np.divide(buf, tmp2, out=buf)
        _up_inplace(buf)
        require(bool(np.all(np.isfinite(buf))), "nonfinite Collatz-Wielandt ratio")
        cw_hi = max(cw_hi, float(buf.max()))

    del v, v_rev, buf, out_m, tmp1, tmp2, tmp_sub
    gc.collect()
    return cw_hi


def certify_upper_bound_Tc() -> tuple[Fraction, float, float]:
    """Certify beta_c >= 1929/2000 = 0.9645, i.e. T_c <= 2000/1929 ~= 1.036807."""
    W = 7
    K = 7
    B_num, B_den = 1929, 2000
    d_num, d_den = 1, 350
    B_iv = mp.iv.mpf(B_num) / mp.iv.mpf(B_den)
    d_iv = mp.iv.mpf(d_num) / mp.iv.mpf(d_den)

    lam0_lo = fourier_lower_bound(W, B_iv, K0=4, L_bond=6)
    cw_hi = cw_upper_bound(W, B_iv, d_iv, K=K, center_ax=3)
    tail_hi = iv_const(schur_tail_bound(W, B_iv, d_iv, K=K))[1]

    lam_d_hi = mp.iv.mpf(cw_hi) + mp.iv.mpf(tail_hi)
    E_hi = ((mp.iv.log(lam_d_hi) - mp.iv.log(lam0_lo)) / d_iv).b
    bE_hi = (B_iv * mp.iv.mpf(E_hi)).b
    two_over_pi_lo = (2 / mp.iv.pi).a
    require(bE_hi < two_over_pi_lo, f"Failed B*E_hi < 2/pi: {float(bE_hi)} >= {float(two_over_pi_lo)}")

    eta_lo = (mp.iv.mpf("0.5") - mp.iv.pi * B_iv * mp.iv.mpf(E_hi) / 8).a
    require(eta_lo > mp.mpf("0.25"), f"Failed eta > 1/4: {float(eta_lo)}")

    t_hi_claim = Fraction(B_den, B_num)
    return t_hi_claim, float(bE_hi), float(eta_lo)


def main() -> None:
    t0 = time.time()
    beta_upper, t_lo = certify_lower_bound_Tc()
    t_hi, bE_hi, eta_lo = certify_upper_bound_Tc()
    require(t_lo < t_hi, "empty or inverted certified interval")

    elapsed = time.time() - t0
    print(f"Lower bound: beta_c <= {beta_upper} => T_c >= {t_lo} ({float(t_lo):.9f})")
    print(f"Upper bound: B = {1/t_hi} = {float(1/t_hi):.6f}, B*E_XY(B) <= {bE_hi:.10f} < 2/pi, eta >= {eta_lo:.10f} > 0.25 => T_c <= {t_hi} ({float(t_hi):.9f})")
    print(f"Elapsed: {elapsed:.2f}s")
    print(json.dumps({"interval": [f"{t_lo.numerator}/{t_lo.denominator}", f"{t_hi.numerator}/{t_hi.denominator}"]}))


if __name__ == "__main__":
    main()
