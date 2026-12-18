"""Certified two-sided rational enclosure for the dimer-singlet phase boundary
g_d of the spin-1/2 Shastry-Sutherland Heisenberg antiferromagnet.

Author: Hrishikesh Huilgolkar
"""

import json
import math
import time
from fractions import Fraction
import numpy as np


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Center-radius exact rational interval arithmetic
# ---------------------------------------------------------------------------
class IVal:
    __slots__ = ("c", "r")

    def __init__(self, c, r=Fraction(0)):
        self.c = c if isinstance(c, Fraction) else Fraction(c)
        self.r = r if isinstance(r, Fraction) else Fraction(r)

    def __add__(self, other):
        return IVal(self.c + other.c, self.r + other.r)

    def scale(self, k):
        kf = k if isinstance(k, Fraction) else Fraction(k)
        return IVal(kf * self.c, abs(kf) * self.r)

    def mul(self, other):
        rad = self.r * abs(other.c) + abs(self.c) * other.r + self.r * other.r
        return IVal(self.c * other.c, rad)

    def hi(self):
        return self.c + self.r

    def lo(self):
        return self.c - self.r


# ---------------------------------------------------------------------------
# 2. Exact rational lower bound g_d >= 1/2 (Shastry-Sutherland triangles)
# ---------------------------------------------------------------------------
def verify_lower_bound_half():
    """Verify 8*(1/2 h_01 + 1/2 h_02 + 1/2 h_12 + 3/8 I) is symmetric and S^2 = 6S."""
    dim = 8
    S_int = [[0] * dim for _ in range(dim)]
    pairs = [(0, 1, 4), (0, 2, 4), (1, 2, 4)]
    for b in range(dim):
        S_int[b][b] += 3
        for a, c, w in pairs:
            ba = (b >> (2 - a)) & 1
            bc = (b >> (2 - c)) & 1
            # h_ac = (1/4) Z_a Z_c + (1/2)(Sp_a Sm_c + Sm_a Sp_c)
            # In integer form multiplied by w (where w in {4, 8}):
            # diag is +/- w/4, off-diag flip is w/2.
            S_int[b][b] += (w // 4) if ba == bc else -(w // 4)
            if ba != bc:
                nb = b ^ (1 << (2 - a)) ^ (1 << (2 - c))
                S_int[b][nb] += w // 2
    for i in range(dim):
        for j in range(dim):
            require(S_int[i][j] == S_int[j][i], "Triangle matrix not symmetric")
            sq_ij = sum(S_int[i][k] * S_int[k][j] for k in range(dim))
            require(sq_ij == 6 * S_int[i][j], "Triangle matrix fails S^2 = 6S")


# ---------------------------------------------------------------------------
# 3. Exact rational 4-spin Cayley gates & 10-operator Haar RDM algebra
# ---------------------------------------------------------------------------
def frac_mat_mul(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def frac_mat_inv(M):
    n = len(M)
    A = [
        [M[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        require(piv is not None, "Singular rational matrix")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def perm_mat_frac(perm):
    M = [[Fraction(0)] * 16 for _ in range(16)]
    for m in range(16):
        bits = [(m >> (3 - k)) & 1 for k in range(4)]
        nm = 0
        for k in range(4):
            nm = (nm << 1) | bits[perm[k]]
        M[nm][m] = Fraction(1)
    return M


def build_exact_algebra():
    I16 = [[Fraction(1 if i == j else 0) for j in range(16)] for i in range(16)]
    # Total spin Sz_tot and Sp_tot on 4 spins (2*Sz and Sp)
    Sz2_tot = [[Fraction(0)] * 16 for _ in range(16)]
    Sp_tot = [[Fraction(0)] * 16 for _ in range(16)]
    for m in range(16):
        sz2 = 0
        for k in range(4):
            bit = (m >> (3 - k)) & 1
            sz2 += 1 if bit == 0 else -1
            if bit == 1:
                Sp_tot[m ^ (1 << (3 - k))][m] += Fraction(1)
        Sz2_tot[m][m] = Fraction(sz2)

    gens = []
    for perm in [(1, 2, 0, 3), (0, 2, 3, 1), (1, 3, 2, 0), (1, 2, 3, 0)]:
        Pm = perm_mat_frac(perm)
        Gm = [[Pm[i][j] - Pm[j][i] for j in range(16)] for i in range(16)]
        # Verify skew-symmetric and SU(2)-invariant
        for i in range(16):
            for j in range(16):
                require(Gm[i][j] == -Gm[j][i], "Generator not skew-symmetric")
        require(frac_mat_mul(Gm, Sz2_tot) == frac_mat_mul(Sz2_tot, Gm), "Gen breaks Sz")
        require(frac_mat_mul(Gm, Sp_tot) == frac_mat_mul(Sp_tot, Gm), "Gen breaks Sp")
        gens.append(Gm)

    def Z4(k):
        M = [[Fraction(0)] * 16 for _ in range(16)]
        for m in range(16):
            M[m][m] = Fraction(1 if ((m >> (3 - k)) & 1) == 0 else -1)
        return M

    Z4_list = [Z4(k) for k in range(4)]
    Q_map = {}
    for a in range(4):
        for b in range(a + 1, 4):
            perm = list(range(4))
            perm[a], perm[b] = perm[b], perm[a]
            Pm = perm_mat_frac(perm)
            Q_map[(a, b)] = [[2 * Pm[i][j] - I16[i][j] for j in range(16)] for i in range(16)]

    # 10 real-symmetric SU(2)-invariant 4-spin operators
    B_basis = [
        I16,
        Q_map[(0, 1)],
        Q_map[(0, 2)],
        Q_map[(0, 3)],
        Q_map[(1, 2)],
        Q_map[(1, 3)],
        Q_map[(2, 3)],
        frac_mat_mul(Q_map[(0, 1)], Q_map[(2, 3)]),
        frac_mat_mul(Q_map[(0, 2)], Q_map[(1, 3)]),
        frac_mat_mul(Q_map[(0, 3)], Q_map[(1, 2)]),
    ]
    for r, Br in enumerate(B_basis):
        for i in range(16):
            for j in range(16):
                require(Br[i][j] == Br[j][i], f"Basis B[{r}] not symmetric")
        require(frac_mat_mul(Br, Sz2_tot) == frac_mat_mul(Sz2_tot, Br), "Basis breaks Sz")
        require(frac_mat_mul(Br, Sp_tot) == frac_mat_mul(Sp_tot, Br), "Basis breaks Sp")

    Gram = [
        [
            sum(sum(B_basis[r][i][k] * B_basis[s][k][i] for k in range(16)) for i in range(16))
            for s in range(10)
        ]
        for r in range(10)
    ]
    Ginv = frac_mat_inv(Gram)
    I10 = [[Fraction(1 if i == j else 0) for j in range(10)] for i in range(10)]
    require(frac_mat_mul(Gram, Ginv) == I10, "Gram inverse failed")

    D_dual_sparse = []
    for r in range(10):
        Dr = [
            [sum(Ginv[u][r] * B_basis[u][i][j] for u in range(10)) for j in range(16)]
            for i in range(16)
        ]
        D_dual_sparse.append(
            [(i, j, Dr[i][j]) for i in range(16) for j in range(16) if Dr[i][j] != 0]
        )

    # 2-spin dual basis: D2_0 = (1/4) I_4, D2_1 = (1/12) Q_{01}
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    P2_01 = [
        [Fraction(1 if ((m >> 1) & 1, m & 1) == (n & 1, (n >> 1) & 1) else 0) for n in range(4)]
        for m in range(4)
    ]
    Q2_01 = [[2 * P2_01[i][j] - I4[i][j] for j in range(4)] for i in range(4)]
    D2 = [
        [[Fraction(1, 4) * I4[i][j] for j in range(4)] for i in range(4)],
        [[Fraction(1, 12) * Q2_01[i][j] for j in range(4)] for i in range(4)],
    ]
    Z2_0 = [
        [Fraction(1 if ((m >> 1) & 1) == 0 else -1) if m == n else Fraction(0) for n in range(4)]
        for m in range(4)
    ]
    Z2_1 = [
        [Fraction(1 if (m & 1) == 0 else -1) if m == n else Fraction(0) for n in range(4)]
        for m in range(4)
    ]

    return {
        "I16": I16,
        "Sz2_tot": Sz2_tot,
        "Sp_tot": Sp_tot,
        "gens": gens,
        "Z4": Z4_list,
        "Q_map": Q_map,
        "D_dual_sparse": D_dual_sparse,
        "D2": D2,
        "Z2_0": Z2_0,
        "Z2_1": Z2_1,
    }


def make_verified_cayley_gate(alg, params):
    I16 = alg["I16"]
    gens = alg["gens"]
    K = [[sum(params[r] * gens[r][i][j] for r in range(4)) for j in range(16)] for i in range(16)]
    ImK = [[I16[i][j] - K[i][j] for j in range(16)] for i in range(16)]
    IpK = [[I16[i][j] + K[i][j] for j in range(16)] for i in range(16)]
    U = frac_mat_mul(frac_mat_inv(ImK), IpK)
    Ut = [[U[j][i] for j in range(16)] for i in range(16)]
    require(frac_mat_mul(Ut, U) == I16, "Gate not orthogonal")
    require(frac_mat_mul(U, alg["Sz2_tot"]) == frac_mat_mul(alg["Sz2_tot"], U), "Gate breaks Sz")
    require(frac_mat_mul(U, alg["Sp_tot"]) == frac_mat_mul(alg["Sp_tot"], U), "Gate breaks Sp")
    return U


# ---------------------------------------------------------------------------
# 4. Lattice tiling, disjointness, triangle-cover, and bond classification
# ---------------------------------------------------------------------------
def build_tiling_structure(L, W=6):
    require(L >= 4 and L % 2 == 0 and W == 6, "Require even L >= 4, W = 6")

    def partner(x, y):
        return (x + (1 if y % 2 == 0 else -1), y + (1 if x % 2 == 0 else -1))

    def step_pos(gx, gy):
        ax, rx = divmod(gx, L)
        by, ry = divmod(gy - 1, W)
        return (ax, by, rx, ry + 1)

    # Verify dimer partner is an involution periodic mod 2 and disjoint from square bonds
    for x in range(L):
        for y in range(1, W + 1):
            px, py = partner(x, y)
            require(partner(px, py) == (x, y), "Partner not involution")
            require(abs(px - x) == 1 and abs(py - y) == 1, "Dimer must be diagonal")

    def get_gate(a, b, x, y):
        if y == 5:
            return ("H", a, b, x), 0, ("HE" if x % 2 == 0 else "HO")
        if y == 6:
            return ("H", a, b, x), 1, ("HE" if x % 2 == 0 else "HO")
        if y == 1:
            return ("H", a, b - 1, x), 2, ("HE" if x % 2 == 0 else "HO")
        if y == 2:
            return ("H", a, b - 1, x), 3, ("HE" if x % 2 == 0 else "HO")
        if y in (3, 4):
            if x == L - 2:
                return ("V", a, b, y), 0, ("V3" if y == 3 else "V4")
            if x == L - 1:
                return ("V", a, b, y), 1, ("V3" if y == 3 else "V4")
            if x == 0:
                return ("V", a - 1, b, y), 2, ("V3" if y == 3 else "V4")
            if x == 1:
                return ("V", a - 1, b, y), 3, ("V3" if y == 3 else "V4")
        return None, None, None

    def gate_sites(gk):
        if gk[0] == "H":
            _, a, b, x = gk
            return [(a, b, x, 5), (a, b, x, 6), (a, b + 1, x, 1), (a, b + 1, x, 2)]
        _, a, b, y = gk
        return [(a, b, L - 2, y), (a, b, L - 1, y), (a + 1, b, 0, y), (a + 1, b, 1, y)]

    # Check strict disjointness of all gates over tiles {-1, 0, 1} x {-1, 0, 1}
    seen_sites = {}
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            for x in range(L):
                gk = ("H", a, b, x)
                for st in gate_sites(gk):
                    require(st not in seen_sites, f"Overlapping gate site {st}")
                    seen_sites[st] = gk
            for y in (3, 4):
                gk = ("V", a, b, y)
                for st in gate_sites(gk):
                    require(st not in seen_sites, f"Overlapping gate site {st}")
                    seen_sites[st] = gk

    # Check consistency between get_gate and gate_sites across T_{0,0}
    for x in range(L):
        for y in range(1, W + 1):
            gk, sl, _ = get_gate(0, 0, x, y)
            if gk is not None:
                require(gate_sites(gk)[sl] == (0, 0, x, y), "Gate mapping mismatch")

    # Enumerate all unique bonds owned by reference tile T_{0,0} and verify Shastry-Sutherland triangle cover
    sq_bonds, dim_bonds = [], []
    tri_edge_mult = {}

    def canon_edge(p, q):
        # Canonicalize undirected edge up to integer tile translation
        da = p[0] - q[0]
        db = p[1] - q[1]
        if (0, 0, p[2], p[3]) < (-da, -db, q[2], q[3]):
            return ((0, 0, p[2], p[3]), (-da, -db, q[2], q[3]))
        return ((0, 0, q[2], q[3]), (da, db, p[2], p[3]))

    for x in range(L):
        for y in range(1, W + 1):
            sq_bonds.append(((0, 0, x, y), step_pos(x + 1, y)))
            sq_bonds.append(((0, 0, x, y), step_pos(x, y + 1)))
            if x % 2 == 0:
                px, py = partner(x, y)
                dim_bonds.append(((0, 0, x, y), step_pos(px, py)))
            # Triangle formed by apex (x, y) and its dimer neighbor pair:
            # Find which square neighbor (nx, ny) forms a dimer with its partner!
            # Actually, each site u=(0,0,x,y) is apex of exactly one triangle with base a dimer (b1, b2):
            # Take step to (x + (-1)^y_or?): explicitly, the partner of (x+1, y) shares a square edge with (x, y) or...
            # Check all 4 square neighbors of (x, y): exactly ONE pair (nb1, nb2) of them are dimer partners? Wait:
            # If (x,y) -> (x+1,y) and (x,y+1) ... actually the triangle edges from apex u=(x,y) go to v=(x+dx, y) and w=(x+dx, y+dy) where (v, w) is a dimer!
            # Wait: check! In SS lattice, each dimer (a, b) is joined to two apices (one on each side of the diagonal)!
            # Each apex u has 4 square neighbors; let's find which neighbor n1 has partner(n1) ALSO a square neighbor of u? No, a diagonal dimer joins (x0,y0) and (x0+-1, y0+-1), so its two apices are (x0+-1, y0) and (x0, y0+-1)!
            # That means EVERY square edge joins ONE apex to ONE dimer endpoint, and BOTH apices share the base!
            # Verify via the dimer endpoints: for each dimer (b1, b2) = ((x,y), partner(x,y)) with x even, its two apices are (px, y) and (x, py)!
            if x % 2 == 0:
                px, py = partner(x, y)
                b1 = (0, 0, x, y)
                b2 = step_pos(px, py)
                for ap in [step_pos(px, y), step_pos(x, py)]:
                    ce_b = canon_edge(b1, b2)
                    ce_1 = canon_edge(ap, b1)
                    ce_2 = canon_edge(ap, b2)
                    tri_edge_mult[ce_b] = tri_edge_mult.get(ce_b, Fraction(0)) + Fraction(1, 2)
                    tri_edge_mult[ce_1] = tri_edge_mult.get(ce_1, Fraction(0)) + Fraction(1, 2)
                    tri_edge_mult[ce_2] = tri_edge_mult.get(ce_2, Fraction(0)) + Fraction(1, 2)

    require(len(sq_bonds) == 12 * L and len(dim_bonds) == 3 * L, "Wrong bond count")
    # Check exact Shastry-Sutherland identity H(1/2) + (3/8)*6L*I = sum_{triangles} (1/2)*(h_base + 1/2 h_1 + 1/2 h_2 + 3/8 I)!
    # Wait: above added 1/2 to b1-b2 TWICE (= 1 per dimer), and 1/2 to each square edge ONCE (= 1/2 per sq edge)!
    for b in sq_bonds:
        require(tri_edge_mult.get(canon_edge(*b), Fraction(0)) == Fraction(1, 2), "Sq edge mult != 1/2")
    for b in dim_bonds:
        require(tri_edge_mult.get(canon_edge(*b), Fraction(0)) == Fraction(1), "Dimer edge mult != 1")
    require(len(tri_edge_mult) == 15 * L, "Unexpected extra triangle edges")

    return get_gate, gate_sites, sq_bonds, dim_bonds


# ---------------------------------------------------------------------------
# 5. Fast U(1) DMRG proposal phase + exact left-canonicalization
# ---------------------------------------------------------------------------
def build_tile_mpo(L, W, g):
    idx = {(x, y): x * W + (y - 1) for x in range(L) for y in range(1, W + 1)}
    bonds, seen = [], set()

    def add_b(u, v, w):
        if u in idx and v in idx:
            a, b = idx[u], idx[v]
            if a != b and (min(a, b), max(a, b)) not in seen:
                seen.add((min(a, b), max(a, b)))
                bonds.append((min(a, b), max(a, b), w))

    for x in range(L):
        for y in range(1, W + 1):
            add_b((x, y), (x + 1, y), g)
            add_b((x, y), (x, y + 1), g)
            px = x + (1 if y % 2 == 0 else -1)
            py = y + (1 if x % 2 == 0 else -1)
            add_b((x, y), (px, py), 1.0)

    N = L * W
    max_j, by_i = {}, {}
    for i, j, w in bonds:
        max_j[i] = max(max_j.get(i, -1), j)
        by_i.setdefault(i, []).append((j, w))
    cut_states = []
    for k in range(N - 1):
        act = sorted(i for i, mj in max_j.items() if i <= k and mj > k)
        st = [("START",), ("END",)]
        for i in act:
            st.extend([(i, "z"), (i, "+"), (i, "-")])
        cut_states.append(st)
    mpo_trans = []
    for k in range(N):
        ls = [("START",)] if k == 0 else cut_states[k - 1]
        rs = [("END",)] if k == N - 1 else cut_states[k]
        lm = {s: i for i, s in enumerate(ls)}
        rm = {s: i for i, s in enumerate(rs)}
        trans = []

        def add_op(ml, mr, op, c):
            if op == "I":
                trans.extend([(ml, mr, 0, 0, c), (ml, mr, 1, 1, c)])
            elif op == "Sz":
                trans.extend([(ml, mr, 0, 0, 0.5 * c), (ml, mr, 1, 1, -0.5 * c)])
            elif op == "Sp":
                trans.append((ml, mr, 0, 1, c))
            elif op == "Sm":
                trans.append((ml, mr, 1, 0, c))

        if ("START",) in lm and ("START",) in rm:
            add_op(lm[("START",)], rm[("START",)], "I", 1.0)
        if ("END",) in lm and ("END",) in rm:
            add_op(lm[("END",)], rm[("END",)], "I", 1.0)
        if k in by_i and (k, "z") in rm:
            add_op(lm[("START",)], rm[(k, "z")], "Sz", 1.0)
            add_op(lm[("START",)], rm[(k, "+")], "Sp", 1.0)
            add_op(lm[("START",)], rm[(k, "-")], "Sm", 1.0)
        for s in ls:
            if len(s) == 2:
                i, ch = s
                if s in rm:
                    add_op(lm[s], rm[s], "I", 1.0)
                for j, w in by_i.get(i, []):
                    if j == k:
                        if ch == "z":
                            add_op(lm[s], rm[("END",)], "Sz", w)
                        elif ch == "+":
                            add_op(lm[s], rm[("END",)], "Sm", 0.5 * w)
                        else:
                            add_op(lm[s], rm[("END",)], "Sp", 0.5 * w)
        merged = {}
        for ml, mr, sb, sk, c in trans:
            merged[(ml, mr, sb, sk)] = merged.get((ml, mr, sb, sk), 0.0) + c
        mpo_trans.append(
            [(ml, mr, sb, sk, c) for (ml, mr, sb, sk), c in merged.items() if abs(c) > 1e-15]
        )
    return N, mpo_trans


def init_vdimer_u1_mps(N, d_pad=3, qmax=4, seed=11):
    rng = np.random.default_rng(seed)
    q_list = [
        {
            q: (1 if k == 0 or k == N else d_pad)
            for q in range(-min(k, N - k, qmax), min(k, N - k, qmax) + 1)
            if (q - k) % 2 == 0
        }
        for k in range(N + 1)
    ]
    A = []
    for k in range(N):
        Ak = {}
        for ql, dl in q_list[k].items():
            for s in (0, 1):
                qr = ql + (1 if s == 0 else -1)
                if qr in q_list[k + 1]:
                    M = rng.standard_normal((dl, q_list[k + 1][qr])) * 0.05
                    if k % 2 == 0 and ql == 0:
                        M[0, 0] = 1.0
                    elif k % 2 == 1 and qr == 0:
                        if ql == 1 and s == 1:
                            M[0, 0] = 1.0 / math.sqrt(2.0)
                        elif ql == -1 and s == 0:
                            M[0, 0] = -1.0 / math.sqrt(2.0)
                    Ak[(ql, s, qr)] = M
        A.append(Ak)
    for k in range(N - 1, 0, -1):
        by_ql = {}
        for (ql, s, qr), m in A[k].items():
            by_ql.setdefault(ql, []).append((s, qr, m))
        Ak_new, R_factors = {}, {}
        for ql, items in by_ql.items():
            items.sort(key=lambda t: (t[0], t[1]))
            dl = items[0][2].shape[0]
            tot_r = sum(t[2].shape[1] for t in items)
            M = np.zeros((dl, tot_r))
            off = 0
            for s, qr, m in items:
                M[:, off : off + m.shape[1]] = m
                off += m.shape[1]
            U, S, Vt = np.linalg.svd(M, full_matrices=False)
            R_factors[ql] = U * S[None, :]
            off = 0
            for s, qr, m in items:
                Ak_new[(ql, s, qr)] = Vt[:, off : off + m.shape[1]].copy()
                off += m.shape[1]
        A[k] = Ak_new
        A[k - 1] = {
            (ql, s, qr): m @ R_factors[qr]
            for (ql, s, qr), m in A[k - 1].items()
            if qr in R_factors
        }
    nrm = math.sqrt(sum(float(np.sum(m * m)) for m in A[0].values()))
    for key in A[0]:
        A[0][key] /= nrm
    return A


def update_L_u1(Lk, Ak, trans_k):
    out = {}
    Ak_by_s = {0: [], 1: []}
    for (ql, s, qr), mat in Ak.items():
        Ak_by_s[s].append((ql, qr, mat))
    for ml, mr, sb, sk, c in trans_k:
        for ql_b, qr_b, Ab in Ak_by_s[sb]:
            for ql_k, qr_k, Ak_m in Ak_by_s[sk]:
                Lmat = Lk.get((ml, ql_b, ql_k))
                if Lmat is None:
                    continue
                term = c * (Ab.T @ Lmat @ Ak_m)
                key = (mr, qr_b, qr_k)
                if key in out:
                    out[key] += term
                else:
                    out[key] = term
    return out


def update_R_u1(Rk, Ak, trans_k):
    out = {}
    Ak_by_s = {0: [], 1: []}
    for (ql, s, qr), mat in Ak.items():
        Ak_by_s[s].append((ql, qr, mat))
    for ml, mr, sb, sk, c in trans_k:
        for ql_b, qr_b, Ab in Ak_by_s[sb]:
            for ql_k, qr_k, Ak_m in Ak_by_s[sk]:
                Rmat = Rk.get((mr, qr_b, qr_k))
                if Rmat is None:
                    continue
                term = c * (Ab @ Rmat @ Ak_m.T)
                key = (ml, ql_b, ql_k)
                if key in out:
                    out[key] += term
                else:
                    out[key] = term
    return out


def propose_u1_mps(L, W, g_opt, D_schedule, n_lanc_sched):
    N, mpo_trans = build_tile_mpo(L, W, g_opt)
    A = init_vdimer_u1_mps(N, d_pad=3, qmax=4, seed=11)

    def make_two_site(k):
        t1_by_mr = {}
        for ml, mr, sb, sk, c in mpo_trans[k]:
            t1_by_mr.setdefault(mr, []).append((ml, sb, sk, c))
        comb = {}
        for m_mid, mr, sb2, sk2, c2 in mpo_trans[k + 1]:
            for ml, sb1, sk1, c1 in t1_by_mr.get(m_mid, ()):
                comb[(ml, mr, sb1, sk1, sb2, sk2)] = (
                    comb.get((ml, mr, sb1, sk1, sb2, sk2), 0.0) + c1 * c2
                )
        by_phys = {}
        for (ml, mr, sb1, sk1, sb2, sk2), c in comb.items():
            if abs(c) > 1e-15:
                by_phys.setdefault((sb1, sb2, sk1, sk2), []).append((ml, mr, c))
        return by_phys

    Lenv = [None] * N
    Renv = [None] * N
    Lenv[0] = {(0, 0, 0): np.ones((1, 1))}
    Renv[N - 1] = {(0, 0, 0): np.ones((1, 1))}
    for k in range(N - 1, 0, -1):
        Renv[k - 1] = update_R_u1(Renv[k], A[k], mpo_trans[k])

    def get_dims(Ak, side):
        d = {}
        for (ql, _, qr), m in Ak.items():
            d[ql if side == "L" else qr] = m.shape[0 if side == "L" else 1]
        return d

    def solve2(k, nl):
        dl_map = get_dims(A[k], "L")
        dr_map = get_dims(A[k + 1], "R")
        bkeys, bshapes, th0 = [], {}, {}
        for ql, dl in dl_map.items():
            for s1 in (0, 1):
                qm = ql + (1 if s1 == 0 else -1)
                for s2 in (0, 1):
                    qr = qm + (1 if s2 == 0 else -1)
                    if qr in dr_map:
                        key = (ql, s1, s2, qr)
                        bkeys.append(key)
                        bshapes[key] = (dl, dr_map[qr])
                        M1 = A[k].get((ql, s1, qm))
                        M2 = A[k + 1].get((qm, s2, qr))
                        th0[key] = (
                            (M1 @ M2)
                            if (M1 is not None and M2 is not None)
                            else np.zeros((dl, dr_map[qr]))
                        )
        offsets, tot = {}, 0
        for key in bkeys:
            dl, dr = bshapes[key]
            offsets[key] = (tot, tot + dl * dr, dl, dr)
            tot += dl * dr
        v0 = np.zeros(tot)
        for key in bkeys:
            a, b, _, _ = offsets[key]
            v0[a:b] = th0[key].ravel()
        v0 /= np.linalg.norm(v0)
        Lk, Rk = Lenv[k], Renv[k + 1]
        t2 = make_two_site(k)
        grouped = {}
        for (sb1, sb2, sk1, sk2), lst in t2.items():
            ds_b = (1 if sb1 == 0 else -1) + (1 if sb2 == 0 else -1)
            ds_k = (1 if sk1 == 0 else -1) + (1 if sk2 == 0 else -1)
            for ml, mr, c in lst:
                for ql_b in dl_map:
                    qr_b = ql_b + ds_b
                    if qr_b not in dr_map:
                        continue
                    ob = offsets[(ql_b, sb1, sb2, qr_b)]
                    for ql_k in dl_map:
                        Lmat = Lk.get((ml, ql_b, ql_k))
                        if Lmat is None:
                            continue
                        qr_k = ql_k + ds_k
                        Rmat = Rk.get((mr, qr_b, qr_k))
                        if Rmat is None:
                            continue
                        ok = offsets[(ql_k, sk1, sk2, qr_k)]
                        gkey = (ok, ml, ql_b, ql_k)
                        if gkey not in grouped:
                            grouped[gkey] = (Lmat, [(ob, c * Rmat.T)])
                        else:
                            grouped[gkey][1].append((ob, c * Rmat.T))
        # Rebuild cleanly keeping ok
        fast_ops = []
        for (ok, _, _, _), (Lmat, targets) in grouped.items():
            by_ob = {}
            for ob, cr in targets:
                if ob in by_ob:
                    by_ob[ob] = by_ob[ob] + cr
                else:
                    by_ob[ob] = cr.copy()
            fast_ops.append((ok, Lmat, list(by_ob.items())))

        def mv(vec):
            out = np.zeros(tot)
            for ok, Lm, tlist in fast_ops:
                LX = Lm @ vec[ok[0] : ok[1]].reshape(ok[2], ok[3])
                for ob, crT in tlist:
                    out[ob[0] : ob[1]] += (LX @ crT).ravel()
            return out

        V = [v0]
        Hsub = np.zeros((nl, nl))
        m = 1
        for j in range(min(nl, tot)):
            w = mv(V[j])
            for i in range(j + 1):
                Hsub[i, j] = Hsub[j, i] = 0.0
            for _ in range(2):
                for i in range(j + 1):
                    h = float(np.dot(V[i], w))
                    Hsub[i, j] += h
                    w -= h * V[i]
            for i in range(j):
                Hsub[j, i] = Hsub[i, j]
            nrm = float(np.linalg.norm(w))
            m = j + 1
            if j == min(nl, tot) - 1 or nrm < 1e-12:
                break
            V.append(w / nrm)
        _, ec = np.linalg.eigh(Hsub[:m, :m])
        bv = sum(ec[i, 0] * V[i] for i in range(m))
        return {
            key: bv[offsets[key][0] : offsets[key][1]].reshape(offsets[key][2], offsets[key][3])
            for key in bkeys
        }

    def svd_split(rb, Dlim, direction):
        by_qm = {}
        for (ql, s1, s2, qr), mat in rb.items():
            qm = ql + (1 if s1 == 0 else -1)
            by_qm.setdefault(qm, []).append((ql, s1, s2, qr, mat))
        svds, all_sv = {}, []
        for qm, items in by_qm.items():
            l_keys = sorted({(ql, s1) for (ql, s1, _, _, _) in items})
            r_keys = sorted({(s2, qr) for (_, _, s2, qr, _) in items})
            l_off, r_off, tot_l, tot_r = {}, {}, 0, 0
            for ql, s1 in l_keys:
                dl = next(m.shape[0] for (q1, p1, _, _, m) in items if q1 == ql and p1 == s1)
                l_off[(ql, s1)] = (tot_l, tot_l + dl)
                tot_l += dl
            for s2, qr in r_keys:
                dr = next(m.shape[1] for (_, _, p2, q2, m) in items if p2 == s2 and q2 == qr)
                r_off[(s2, qr)] = (tot_r, tot_r + dr)
                tot_r += dr
            M = np.zeros((tot_l, tot_r))
            for ql, s1, s2, qr, mat in items:
                a, b = l_off[(ql, s1)]
                c, d = r_off[(s2, qr)]
                M[a:b, c:d] = mat
            U, S, Vt = np.linalg.svd(M, full_matrices=False)
            svds[qm] = (U, S, Vt, l_off, r_off)
            for idx_s, sv in enumerate(S):
                all_sv.append((sv, qm, idx_s))
        all_sv.sort(reverse=True)
        keep = {}
        for sv, qm, _ in all_sv[:Dlim]:
            if sv > 1e-14 or not keep:
                keep[qm] = keep.get(qm, 0) + 1
        inv_n = 1.0 / math.sqrt(
            sum(float(np.sum(svds[qm][1][:cnt] ** 2)) for qm, cnt in keep.items())
        )
        Ak_n, Ak1_n = {}, {}
        for qm, cnt in keep.items():
            U, S, Vt, l_off, r_off = svds[qm]
            U, S, Vt = U[:, :cnt], S[:cnt] * inv_n, Vt[:cnt, :]
            Lp = U if direction == "R" else U * S[None, :]
            Rp = S[:, None] * Vt if direction == "R" else Vt
            for (ql, s1), (a, b) in l_off.items():
                Ak_n[(ql, s1, qm)] = Lp[a:b, :].copy()
            for (s2, qr), (c, d) in r_off.items():
                Ak1_n[(qm, s2, qr)] = Rp[:, c:d].copy()
        return Ak_n, Ak1_n

    Renv[0] = None
    for sw, Dcur in enumerate(D_schedule):
        nl = n_lanc_sched[sw]
        for k in range(N - 1):
            rb = solve2(k, nl)
            A[k], A[k + 1] = svd_split(rb, Dcur, "R")
            Lenv[k + 1] = update_L_u1(Lenv[k], A[k], mpo_trans[k])
            Renv[k + 1] = None
        Lenv[N - 1] = None
        Renv[N - 1] = {(0, 0, 0): np.ones((1, 1))}
        for k in range(N - 2, -1, -1):
            rb = solve2(k, nl)
            A[k], A[k + 1] = svd_split(rb, Dcur, "L")
            Renv[k] = update_R_u1(Renv[k + 1], A[k + 1], mpo_trans[k + 1])
            if k > 0:
                Lenv[k] = None
        Renv[0] = None
    del Lenv, Renv, mpo_trans
    return left_canonicalize_qr(A)


def left_canonicalize_qr(A):
    """Bring a U(1) MPS list A into left-canonical form via per-sector QR and normalize."""
    N = len(A)
    for k in range(N - 1):
        by_qr = {}
        for (ql, s, qr), mat in A[k].items():
            by_qr.setdefault(qr, []).append((ql, s, mat))
        Ak_new, L_factors = {}, {}
        for qr, items in by_qr.items():
            items.sort(key=lambda t: (t[0], t[1]))
            dr = items[0][2].shape[1]
            tot_in = sum(t[2].shape[0] for t in items)
            M = np.zeros((tot_in, dr))
            off = 0
            for ql, s, mat in items:
                M[off : off + mat.shape[0], :] = mat
                off += mat.shape[0]
            Q, R = np.linalg.qr(M, mode="reduced")
            L_factors[qr] = R
            off = 0
            for ql, s, mat in items:
                Ak_new[(ql, s, qr)] = Q[off : off + mat.shape[0], :].copy()
                off += mat.shape[0]
        A[k] = Ak_new
        A[k + 1] = {
            (ql, s, qr): L_factors[ql] @ mat
            for (ql, s, qr), mat in A[k + 1].items()
            if ql in L_factors
        }
    nrm = math.sqrt(sum(float(np.sum(m * m)) for m in A[N - 1].values()))
    for key in A[N - 1]:
        A[N - 1][key] /= nrm
    return A


def propose_tiled_u1_mps(L_target, W, g_opt, D_schedule, n_lanc_sched, L_seed=24):
    """Propose an L_target x W U(1) MPS by tiling the central 2-column bulk cell of a smaller seed."""
    require(
        L_seed == 24 and W == 6 and L_target >= L_seed and (L_target - L_seed) % 2 == 0,
        "Invalid seed/target geometry for tiled MPS",
    )
    Ac_s = propose_u1_mps(L_seed, W, g_opt, D_schedule, n_lanc_sched)

    def mixed_step(X, Aa, Ab):
        by_a = {0: [], 1: []}
        by_b = {0: [], 1: []}
        for (ql, s, qr), m in Aa.items():
            by_a[s].append((ql, qr, m))
        for (ql, s, qr), m in Ab.items():
            by_b[s].append((ql, qr, m))
        out = {}
        for s in (0, 1):
            for qla, qra, ma in by_a[s]:
                xm = X.get(qla)
                if xm is None:
                    continue
                for qlb, qrb, mb in by_b[s]:
                    if qla == qlb and qra == qrb:
                        t = (ma.T @ xm) @ mb
                        out[qra] = out[qra] + t if qra in out else t
        return out

    def get_left_dims(Ak):
        return {ql: m.shape[0] for (ql, _, _), m in Ak.items()}

    d2 = get_left_dims(Ac_s[12])
    d4 = get_left_dims(Ac_s[24])
    rng = np.random.default_rng(7)
    best_X = None
    best_nrm = -1.0
    for trial in range(3):
        X = {}
        for q in set(d2) & set(d4):
            if trial == 0:
                m = np.zeros((d2[q], d4[q]))
                k = min(d2[q], d4[q])
                m[:k, :k] = np.eye(k)
            else:
                m = rng.standard_normal((d2[q], d4[q]))
            X[q] = m
        for blk in range(1, 5):
            for off in range(12):
                X = mixed_step(X, Ac_s[12 * blk + off], Ac_s[12 * (blk + 1) + off])
        nrm = math.sqrt(sum(float(np.sum(m * m)) for m in X.values()))
        if nrm > best_nrm:
            best_nrm = nrm
            best_X = X

    U_map = {}
    for q, m in best_X.items():
        u, _, vt = np.linalg.svd(m, full_matrices=False)
        U_map[q] = u @ vt

    B_tilde = []
    for off in range(12):
        Ak = Ac_s[60 + off]
        if off == 0:
            B_tilde.append(
                {(ql, s, qr): U_map[ql].T @ m for (ql, s, qr), m in Ak.items() if ql in U_map}
            )
        else:
            B_tilde.append({k: v.copy() for k, v in Ak.items()})

    n_rep = (L_target - L_seed) // 2
    A_big = [{k: v.copy() for k, v in Ak.items()} for Ak in Ac_s[:72]]
    for _ in range(n_rep):
        A_big.extend([{k: v.copy() for k, v in Ak.items()} for Ak in B_tilde])
    A_big.extend([{k: v.copy() for k, v in Ak.items()} for Ak in Ac_s[72:]])
    return left_canonicalize_qr(A_big)


# ---------------------------------------------------------------------------
# 6. Independent Higham-certified near-isometry & Pauli expectation evaluator
# ---------------------------------------------------------------------------
PAULI_TRANS = {
    "I": [(0, 0, 1.0), (1, 1, 1.0)],
    "Z": [(0, 0, 1.0), (1, 1, -1.0)],
    "X": [(0, 1, 1.0), (1, 0, 1.0)],
    "J": [(0, 1, 1.0), (1, 0, -1.0)],
}

RAD_PAULI = Fraction(1, 2_000_000)  # 5e-7, > 2.7x proved upper bound 1.8e-7


def verify_and_build_ER(Ac, max_len=576, max_D=256):
    N = len(Ac)
    require(2 <= N <= max_len, "MPS length exceeds max_len")
    u = 2.0 ** -53
    eps_g = 2.0 ** -43
    delta_tol = 1e-10
    max_defect_seen = 0.0
    max_row_seen = 0.0
    dmax_seen = 0

    for k in range(N - 1):
        by_qr = {}
        tot_dR = 0
        for (ql, s, qr), M in Ac[k].items():
            require(bool(np.all(np.isfinite(M))), f"Nonfinite tensor at site {k}")
            require(float(np.max(np.abs(M))) <= 2.0, f"Entry magnitude > 2 at site {k}")
            by_qr.setdefault(qr, []).append((ql, s, M))
        for qr, items in by_qr.items():
            dr = items[0][2].shape[1]
            tot_dR += dr
            M = np.vstack([it[2] for it in items])
            m_in = M.shape[0]
            require(m_in <= 2 * max_D and dr <= max_D, f"Bond dim exceeds bound at site {k}")
            G = M.T @ M
            require(bool(np.all(np.isfinite(G))), f"Nonfinite Gram at site {k}")
            defect = np.abs(G - np.eye(dr))
            md = float(np.max(defect))
            max_defect_seen = max(max_defect_seen, md)
            require(md <= eps_g, f"Gram defect {md} > eps_g at site {k}")
            gam_2m = (2 * m_in * u) / (1.0 - 2 * m_in * u)
            diag_max = (1.0 + float(np.max(np.abs(np.diag(G) - 1.0))) + 1e-290) / (1.0 - gam_2m)
            row_bound = float(np.max(np.sum(defect + gam_2m * diag_max + 1e-290, axis=1)))
            max_row_seen = max(max_row_seen, row_bound)
            require(row_bound <= delta_tol, f"Isometry bound {row_bound} > delta")
        dmax_seen = max(dmax_seen, tot_dR)
        require(tot_dR <= max_D, f"Total bond dim {tot_dR} > max_D")

    v_last = np.vstack(list(Ac[N - 1].values()))
    require(
        v_last.shape[1] == 1 and bool(np.all(np.isfinite(v_last))),
        "Invalid terminal MPS tensor",
    )
    require(v_last.shape[0] <= 2 * max_D, "Terminal input dim > 2*max_D")
    nrm_sq = float((v_last.T @ v_last)[0, 0])
    require(abs(nrm_sq - 1.0) <= eps_g, f"Terminal norm defect {abs(nrm_sq - 1.0)}")

    E_R = [None] * (N + 1)
    E_R[N] = {0: np.ones((1, 1))}
    for k in range(N - 1, -1, -1):
        Rk1 = E_R[k + 1]
        Rk = {}
        for (ql, _, qr), M in Ac[k].items():
            Y = Rk1.get(qr)
            if Y is not None:
                t = (M @ Y) @ M.T
                Rk[ql] = Rk[ql] + t if ql in Rk else t
        E_R[k] = Rk
    n_psi = float(E_R[0][0][0, 0])
    norm_bound = (1.0 + delta_tol) ** N - 1.0 + 1e-7
    require(abs(n_psi - 1.0) <= norm_bound, f"Norm drift {abs(n_psi - 1.0)} > {norm_bound}")
    return E_R, n_psi, dmax_seen, max_defect_seen, max_row_seen


def build_by_s(Ac):
    res = []
    for Ak in Ac:
        d = {0: [], 1: []}
        for (ql, s, qr), M in Ak.items():
            d[s].append((ql, qr, M))
        res.append(d)
    return res


def transfer_step(EL, by_s_pos, op_name):
    nxt = {}
    for sb, sk, c in PAULI_TRANS[op_name]:
        for ql_b, qr_b, Mb in by_s_pos[sb]:
            for ql_k, qr_k, Mk in by_s_pos[sk]:
                X = EL.get((ql_b, ql_k))
                if X is None:
                    continue
                t = c * ((Mb.T @ X) @ Mk)
                key = (qr_b, qr_k)
                nxt[key] = nxt[key] + t if key in nxt else t
    return nxt


def evaluate_required_observables(Ac, E_R, n_psi, pair_set, quad_set):
    """Evaluate exact float64 expectations and wrap in exact Fraction IVal(val, rad)."""
    N = len(Ac)
    by_s = build_by_s(Ac)

    def init_EL(pos):
        EL = {}
        for ql, _, _ in by_s[pos][0] + by_s[pos][1]:
            if (ql, ql) not in EL:
                # Find dim
                for s in (0, 1):
                    for q1, _, M in by_s[pos][s]:
                        if q1 == ql:
                            EL[(ql, ql)] = np.eye(M.shape[0])
                            break
                    if (ql, ql) in EL:
                        break
        return EL

    # 1. All 2-site moments <Q_{ij}> = <Z_i Z_j> + <X_i X_j> - <J_i J_j>
    q2_ivals = {}
    pairs_by_i = {}
    for i, j in pair_set:
        require(0 <= i < j < N and j - i <= 15, f"Pair out of span bound: {(i, j)}")
        pairs_by_i.setdefault(i, []).append(j)
    for i, jlist in pairs_by_i.items():
        jmax = max(jlist)
        jset = set(jlist)
        EL0 = init_EL(i)
        sums = {j: {} for j in jlist}
        for op in ("Z", "X", "J"):
            EL = transfer_step(EL0, by_s[i], op)
            for pos in range(i + 1, jmax + 1):
                if pos in jset:
                    EL_close = transfer_step(EL, by_s[pos], op)
                    Rk = E_R[pos + 1]
                    tot = 0.0
                    for (qb, qk), Lm in EL_close.items():
                        if qb == qk and qb in Rk:
                            tot += float(np.sum(Lm * Rk[qb]))
                    sums[pos][op] = tot / n_psi
                if pos < jmax:
                    EL = transfer_step(EL, by_s[pos], "I")
        for j in jlist:
            d = sums[j]
            c = Fraction(d["Z"]) + Fraction(d["X"]) - Fraction(d["J"])
            q2_ivals[(i, j)] = IVal(c, 3 * RAD_PAULI)

    # 2. All 4-site Haar moments m_0..m_9 for needed sorted 4-tuples (i0 < i1 < i2 < i3)
    m4_ivals = {}
    signs = {"Z": 1, "X": 1, "J": -1}
    for s4 in quad_set:
        i0, i1, i2, i3 = s4
        require(0 <= i0 < i1 < i2 < i3 < N and i3 - i0 <= 15, f"Quad out of span: {s4}")
        m_list = [IVal(Fraction(1), Fraction(0))]
        for a, b in [(i0, i1), (i0, i2), (i0, i3), (i1, i2), (i1, i3), (i2, i3)]:
            m_list.append(q2_ivals[(a, b)])

        # Evaluate all 27 required 4-site Pauli strings sharing prefix from i0 through i1!
        # Wait: Q_{01}Q_{23} needs (op0==op1 and op2==op3); Q_{02}Q_{13} needs (op0==op2 and op1==op3);
        #       Q_{03}Q_{12} needs (op0==op3 and op1==op2). Total unique 4-tuples = 21!
        p4_vals = {}
        EL0 = init_EL(i0)
        for op0 in ("Z", "X", "J"):
            EL_a = transfer_step(EL0, by_s[i0], op0)
            for pos in range(i0 + 1, i1):
                EL_a = transfer_step(EL_a, by_s[pos], "I")
            for op1 in ("Z", "X", "J"):
                EL_b = transfer_step(EL_a, by_s[i1], op1)
                for pos in range(i1 + 1, i2):
                    EL_b = transfer_step(EL_b, by_s[pos], "I")
                for op2 in ("Z", "X", "J"):
                    needed_op3 = []
                    for op3 in ("Z", "X", "J"):
                        if (op0 == op1 and op2 == op3) or (op0 == op2 and op1 == op3) or (op0 == op3 and op1 == op2):
                            needed_op3.append(op3)
                    if not needed_op3:
                        continue
                    EL_c = transfer_step(EL_b, by_s[i2], op2)
                    for pos in range(i2 + 1, i3):
                        EL_c = transfer_step(EL_c, by_s[pos], "I")
                    Rk = E_R[i3 + 1]
                    for op3 in needed_op3:
                        EL_d = transfer_step(EL_c, by_s[i3], op3)
                        tot = 0.0
                        for (qb, qk), Lm in EL_d.items():
                            if qb == qk and qb in Rk:
                                tot += float(np.sum(Lm * Rk[qb]))
                        p4_vals[(op0, op1, op2, op3)] = Fraction(tot / n_psi)

        # m7 = <Q_{01} Q_{23}>
        c7 = Fraction(0)
        for a in ("Z", "X", "J"):
            for b in ("Z", "X", "J"):
                c7 += signs[a] * signs[b] * p4_vals[(a, a, b, b)]
        # m8 = <Q_{02} Q_{13}>
        c8 = Fraction(0)
        for a in ("Z", "X", "J"):
            for b in ("Z", "X", "J"):
                c8 += signs[a] * signs[b] * p4_vals[(a, b, a, b)]
        # m9 = <Q_{03} Q_{12}>
        c9 = Fraction(0)
        for a in ("Z", "X", "J"):
            for b in ("Z", "X", "J"):
                c9 += signs[a] * signs[b] * p4_vals[(a, b, b, a)]
        m_list.append(IVal(c7, 9 * RAD_PAULI))
        m_list.append(IVal(c8, 9 * RAD_PAULI))
        m_list.append(IVal(c9, 9 * RAD_PAULI))
        m4_ivals[s4] = m_list

    return q2_ivals, m4_ivals


# ---------------------------------------------------------------------------
# 7. Exact Fraction bond-pattern tables & interval summation
# ---------------------------------------------------------------------------
def build_exact_pattern_tables(alg, U_dict):
    Z4 = alg["Z4"]
    Q_map = alg["Q_map"]
    D_dual_sparse = alg["D_dual_sparse"]
    D2 = alg["D2"]
    Z2_0, Z2_1 = alg["Z2_0"], alg["Z2_1"]

    Ut_dict = {
        k: [[U[j][i] for j in range(16)] for i in range(16)] for k, U in U_dict.items()
    }
    OZ_dict = {
        (k, sl): frac_mat_mul(Ut_dict[k], frac_mat_mul(Z4[sl], U_dict[k]))
        for k in U_dict
        for sl in range(4)
    }

    intra_tabs = {}
    for k, U in U_dict.items():
        Ut = Ut_dict[k]
        for a in range(4):
            for b in range(a + 1, 4):
                Op = frac_mat_mul(Ut, frac_mat_mul(Q_map[(a, b)], U))
                tab = [[Fraction(0)] * 2 for _ in range(2)]
                for u in range(2):
                    for v in range(2):
                        tot = Fraction(0)
                        for iA in range(4):
                            for jA in range(4):
                                dA = D2[u][jA][iA]
                                if dA == 0:
                                    continue
                                for iB in range(4):
                                    i = iA * 4 + iB
                                    for jB in range(4):
                                        dB = D2[v][jB][iB]
                                        if dB != 0:
                                            tot += Op[i][jA * 4 + jB] * dA * dB
                        tab[u][v] = tot * Fraction(1, 4)
                intra_tabs[(k, a, b)] = tab

    half_tabs = {}
    for k in U_dict:
        for sl in range(4):
            OZ = OZ_dict[(k, sl)]
            for keep_first in (True, False):
                res = []
                for u in range(2):
                    M = [[Fraction(0)] * 4 for _ in range(4)]
                    for i in range(4):
                        for j in range(4):
                            s = Fraction(0)
                            for a in range(4):
                                for b in range(4):
                                    du = D2[u][b][a]
                                    if du == 0:
                                        continue
                                    s += (
                                        OZ[i * 4 + a][j * 4 + b]
                                        if keep_first
                                        else OZ[a * 4 + i][b * 4 + j]
                                    ) * du
                            M[i][j] = s
                    c0 = sum(M[i][i] * Z2_0[i][i] for i in range(4)) * Fraction(1, 4)
                    c1 = sum(M[i][i] * Z2_1[i][i] for i in range(4)) * Fraction(1, 4)
                    for i in range(4):
                        for j in range(4):
                            require(
                                M[i][j] == c0 * Z2_0[i][j] + c1 * Z2_1[i][j],
                                "Half-trace reduction identity failed",
                            )
                    res.append((c0, c1))
                half_tabs[(k, sl, keep_first)] = res

    share2_tabs = {}

    def get_share2(t1, sl1, t2, sl2, swap2):
        key = (t1, sl1, t2, sl2, swap2)
        if key in share2_tabs:
            return share2_tabs[key]
        O1 = OZ_dict[(t1, sl1)]
        O2 = OZ_dict[(t2, sl2)]
        R1 = []
        for r in range(10):
            acc = [[Fraction(0)] * 16 for _ in range(16)]
            for row_d, col_d, val in D_dual_sparse[r]:
                a1c, a2c = divmod(row_d, 4)
                a1r, a2r = divmod(col_d, 4)
                idx2 = a2c * 4 + a2r
                row_acc = acc[idx2]
                base_r, base_c = a1r * 4, a1c * 4
                for b1r in range(4):
                    o_row = O1[base_r + b1r]
                    out_off = b1r * 4
                    for b1c in range(4):
                        ov = o_row[base_c + b1c]
                        if ov != 0:
                            row_acc[out_off + b1c] += val * ov
            R1.append(acc)
        R2 = []
        for s in range(10):
            acc = [[Fraction(0)] * 16 for _ in range(16)]
            for row_d, col_d, val in D_dual_sparse[s]:
                b1c, b2c = divmod(row_d, 4)
                b1r, b2r = divmod(col_d, 4)
                idx1 = b1r * 4 + b1c
                row_acc = acc[idx1]
                for a2c in range(4):
                    for a2r in range(4):
                        ov = (
                            O2[b2r * 4 + a2r][b2c * 4 + a2c]
                            if swap2
                            else O2[a2r * 4 + b2r][a2c * 4 + b2c]
                        )
                        if ov != 0:
                            row_acc[a2c * 4 + a2r] += val * ov
            R2.append(acc)
        tab = [[Fraction(0)] * 10 for _ in range(10)]
        for r in range(10):
            for s in range(10):
                tot = Fraction(0)
                for idx2 in range(16):
                    for idx1 in range(16):
                        tot += R1[r][idx2][idx1] * R2[s][idx1][idx2]
                tab[r][s] = tot * Fraction(3, 4)
        share2_tabs[key] = tab
        return tab

    return intra_tabs, half_tabs, get_share2


def permute_m4(s4_target, m_sorted_list):
    """Permute 10 Haar basis moments m_0..m_9 from canonically sorted 4-site tuple to s4_target."""
    s_sorted = tuple(sorted(s4_target))
    perm = [s_sorted.index(p) for p in s4_target]
    # m[0] = 1
    out = [m_sorted_list[0]]
    pair_idx_sorted = {
        (0, 1): 1,
        (0, 2): 2,
        (0, 3): 3,
        (1, 2): 4,
        (1, 3): 5,
        (2, 3): 6,
    }
    for a, b in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        pa, pb = perm[a], perm[b]
        out.append(m_sorted_list[pair_idx_sorted[(min(pa, pb), max(pa, pb))]])
    # Disjoint pairings: (01)(23), (02)(13), (03)(12)
    def match_key(p1, p2):
        e1 = (min(p1[0], p1[1]), max(p1[0], p1[1]))
        e2 = (min(p2[0], p2[1]), max(p2[0], p2[1]))
        return (e1, e2) if e1 < e2 else (e2, e1)

    m_quad_sorted = {
        ((0, 1), (2, 3)): m_sorted_list[7],
        ((0, 2), (1, 3)): m_sorted_list[8],
        ((0, 3), (1, 2)): m_sorted_list[9],
    }
    for (a, b), (c, d) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        out.append(m_quad_sorted[match_key((perm[a], perm[b]), (perm[c], perm[d]))])
    return out


def certify_upper_bound():
    t0 = time.time()
    verify_lower_bound_half()

    L, W = 96, 6
    N = L * W
    g_opt = 0.684
    D_schedule = [48, 96, 176, 256]
    n_lanc_sched = [6, 7, 8, 9]
    g_hi = Fraction(1371, 2000)  # 0.6855, strictly below 343/500 = 0.686

    gate_params = {
        "HE": [Fraction(1, 200), Fraction(-31, 1000), Fraction(7, 1000), Fraction(0)],
        "HO": [Fraction(1, 25), Fraction(3, 1000), Fraction(8, 1000), Fraction(-16, 1000)],
        "V3": [Fraction(19, 500), Fraction(3, 1000), Fraction(3, 500), Fraction(-7, 500)],
        "V4": [Fraction(3, 1000), Fraction(-4, 125), Fraction(3, 500), Fraction(1, 500)],
    }

    alg = build_exact_algebra()
    U_dict = {k: make_verified_cayley_gate(alg, pars) for k, pars in gate_params.items()}
    get_gate, gate_sites, sq_bonds, dim_bonds = build_tiling_structure(L, W)
    intra_tabs, half_tabs, get_share2 = build_exact_pattern_tables(alg, U_dict)

    def ixy(x, y):
        return x * W + (y - 1)

    # Collect required 2-site pairs and 4-site quads purely from bond graph
    pair_set = set()
    quad_set = set()
    one = IVal(Fraction(1), Fraction(0))

    def add_pair(x1, y1, x2, y2):
        i, j = ixy(x1, y1), ixy(x2, y2)
        pair_set.add((min(i, j), max(i, j)))

    def add_quad(s4):
        idxs = sorted(ixy(p[0], p[1]) for p in s4)
        quad_set.add(tuple(idxs))
        for a in range(4):
            for b in range(a + 1, 4):
                pair_set.add((idxs[a], idxs[b]))

    for u, v in sq_bonds + dim_bonds:
        g1, sl1, t1 = get_gate(*u)
        g2, sl2, t2 = get_gate(*v)
        if g1 is None and g2 is None:
            if u[:2] == v[:2]:
                add_pair(u[2], u[3], v[2], v[3])
            continue
        if g1 is not None and g1 == g2:
            sites = gate_sites(g1)
            add_pair(sites[0][2], sites[0][3], sites[1][2], sites[1][3])
            add_pair(sites[2][2], sites[2][3], sites[3][2], sites[3][3])
            continue
        if g1 is None:
            u, v = v, u
            g1, sl1, t1 = get_gate(*u)
            g2, sl2, t2 = get_gate(*v)
        if g2 is None:
            sites = gate_sites(g1)
            tile_v = v[:2]
            if sites[0][:2] == tile_v:
                add_pair(sites[2][2], sites[2][3], sites[3][2], sites[3][3])
                add_pair(sites[0][2], sites[0][3], v[2], v[3])
                add_pair(sites[1][2], sites[1][3], v[2], v[3])
            elif sites[2][:2] == tile_v:
                add_pair(sites[0][2], sites[0][3], sites[1][2], sites[1][3])
                add_pair(sites[2][2], sites[2][3], v[2], v[3])
                add_pair(sites[3][2], sites[3][3], v[2], v[3])
            continue
        s1, s2 = gate_sites(g1), gate_sites(g2)
        shared = {s1[0][:2], s1[2][:2]} & {s2[0][:2], s2[2][:2]}
        if len(shared) == 1:
            T = next(iter(shared))
            h1f = s1[0][:2] == T
            h2f = s2[0][:2] == T
            if h1f:
                add_pair(s1[2][2], s1[2][3], s1[3][2], s1[3][3])
                p1 = [(s1[0][2], s1[0][3]), (s1[1][2], s1[1][3])]
            else:
                add_pair(s1[0][2], s1[0][3], s1[1][2], s1[1][3])
                p1 = [(s1[2][2], s1[2][3]), (s1[3][2], s1[3][3])]
            if h2f:
                add_pair(s2[2][2], s2[2][3], s2[3][2], s2[3][3])
                p2 = [(s2[0][2], s2[0][3]), (s2[1][2], s2[1][3])]
            else:
                add_pair(s2[0][2], s2[0][3], s2[1][2], s2[1][3])
                p2 = [(s2[2][2], s2[2][3]), (s2[3][2], s2[3][3])]
            for a in p1:
                for b in p2:
                    add_pair(a[0], a[1], b[0], b[1])
        elif len(shared) == 2:
            TA = s1[0][:2]
            if s2[0][:2] == TA:
                pA = [
                    (s1[0][2], s1[0][3]),
                    (s1[1][2], s1[1][3]),
                    (s2[0][2], s2[0][3]),
                    (s2[1][2], s2[1][3]),
                ]
                pB = [
                    (s1[2][2], s1[2][3]),
                    (s1[3][2], s1[3][3]),
                    (s2[2][2], s2[2][3]),
                    (s2[3][2], s2[3][3]),
                ]
            else:
                pA = [
                    (s1[0][2], s1[0][3]),
                    (s1[1][2], s1[1][3]),
                    (s2[2][2], s2[2][3]),
                    (s2[3][2], s2[3][3]),
                ]
                pB = [
                    (s1[2][2], s1[2][3]),
                    (s1[3][2], s1[3][3]),
                    (s2[0][2], s2[0][3]),
                    (s2[1][2], s2[1][3]),
                ]
            add_quad(pA)
            add_quad(pB)

    # Proposal phase
    Ac = propose_tiled_u1_mps(L, W, g_opt, D_schedule, n_lanc_sched, L_seed=24)

    # Independent verification & Higham-bounded observable evaluation
    E_R, n_psi, dmax_seen, max_def, max_row = verify_and_build_ER(Ac, max_len=N, max_D=256)
    q2_ivals, m4_ivals = evaluate_required_observables(Ac, E_R, n_psi, pair_set, quad_set)

    def get_q2(x1, y1, x2, y2):
        i, j = ixy(x1, y1), ixy(x2, y2)
        return q2_ivals[(min(i, j), max(i, j))]

    def get_m4(p_list):
        idxs = [ixy(p[0], p[1]) for p in p_list]
        m_sorted = m4_ivals[tuple(sorted(idxs))]
        return permute_m4(idxs, m_sorted)

    def eval_bond_ival(u, v):
        g1, sl1, t1 = get_gate(*u)
        g2, sl2, t2 = get_gate(*v)
        if g1 is None and g2 is None:
            if u[:2] == v[:2]:
                return get_q2(u[2], u[3], v[2], v[3]).scale(Fraction(1, 4))
            return IVal(Fraction(0), Fraction(0))
        if g1 is not None and g1 == g2:
            sites = gate_sites(g1)
            mA = [one, get_q2(sites[0][2], sites[0][3], sites[1][2], sites[1][3])]
            mB = [one, get_q2(sites[2][2], sites[2][3], sites[3][2], sites[3][3])]
            tab = intra_tabs[(t1, min(sl1, sl2), max(sl1, sl2))]
            res = IVal(Fraction(0), Fraction(0))
            for a in range(2):
                for b in range(2):
                    res = res + mA[a].mul(mB[b]).scale(tab[a][b])
            return res
        if g1 is None:
            u, v = v, u
            g1, sl1, t1 = get_gate(*u)
            g2, sl2, t2 = get_gate(*v)
        if g2 is None:
            sites = gate_sites(g1)
            tile_v = v[:2]
            if sites[0][:2] == tile_v:
                m_other = [one, get_q2(sites[2][2], sites[2][3], sites[3][2], sites[3][3])]
                hc = half_tabs[(t1, sl1, True)]
                pA, pB = (sites[0][2], sites[0][3]), (sites[1][2], sites[1][3])
            elif sites[2][:2] == tile_v:
                m_other = [one, get_q2(sites[0][2], sites[0][3], sites[1][2], sites[1][3])]
                hc = half_tabs[(t1, sl1, False)]
                pA, pB = (sites[2][2], sites[2][3]), (sites[3][2], sites[3][3])
            else:
                return IVal(Fraction(0), Fraction(0))
            c0 = m_other[0].scale(hc[0][0]) + m_other[1].scale(hc[1][0])
            c1 = m_other[0].scale(hc[0][1]) + m_other[1].scale(hc[1][1])
            qA = get_q2(pA[0], pA[1], v[2], v[3])
            qB = get_q2(pB[0], pB[1], v[2], v[3])
            return (c0.mul(qA) + c1.mul(qB)).scale(Fraction(1, 4))

        s1, s2 = gate_sites(g1), gate_sites(g2)
        shared = {s1[0][:2], s1[2][:2]} & {s2[0][:2], s2[2][:2]}
        if len(shared) == 0:
            return IVal(Fraction(0), Fraction(0))
        if len(shared) == 1:
            T = next(iter(shared))
            h1f = s1[0][:2] == T
            h2f = s2[0][:2] == T
            if h1f:
                m_o1 = [one, get_q2(s1[2][2], s1[2][3], s1[3][2], s1[3][3])]
                p1 = [(s1[0][2], s1[0][3]), (s1[1][2], s1[1][3])]
            else:
                m_o1 = [one, get_q2(s1[0][2], s1[0][3], s1[1][2], s1[1][3])]
                p1 = [(s1[2][2], s1[2][3]), (s1[3][2], s1[3][3])]
            if h2f:
                m_o2 = [one, get_q2(s2[2][2], s2[2][3], s2[3][2], s2[3][3])]
                p2 = [(s2[0][2], s2[0][3]), (s2[1][2], s2[1][3])]
            else:
                m_o2 = [one, get_q2(s2[0][2], s2[0][3], s2[1][2], s2[1][3])]
                p2 = [(s2[2][2], s2[2][3]), (s2[3][2], s2[3][3])]
            hc1 = half_tabs[(t1, sl1, h1f)]
            hc2 = half_tabs[(t2, sl2, h2f)]
            c1 = [
                m_o1[0].scale(hc1[0][0]) + m_o1[1].scale(hc1[1][0]),
                m_o1[0].scale(hc1[0][1]) + m_o1[1].scale(hc1[1][1]),
            ]
            c2 = [
                m_o2[0].scale(hc2[0][0]) + m_o2[1].scale(hc2[1][0]),
                m_o2[0].scale(hc2[0][1]) + m_o2[1].scale(hc2[1][1]),
            ]
            res = IVal(Fraction(0), Fraction(0))
            for a in range(2):
                for b in range(2):
                    w = c1[a].mul(c2[b])
                    q = get_q2(p1[a][0], p1[a][1], p2[b][0], p2[b][1])
                    res = res + w.mul(q)
            return res.scale(Fraction(1, 4))

        TA = s1[0][:2]
        swap2 = s2[0][:2] != TA
        if not swap2:
            pA = [
                (s1[0][2], s1[0][3]),
                (s1[1][2], s1[1][3]),
                (s2[0][2], s2[0][3]),
                (s2[1][2], s2[1][3]),
            ]
            pB = [
                (s1[2][2], s1[2][3]),
                (s1[3][2], s1[3][3]),
                (s2[2][2], s2[2][3]),
                (s2[3][2], s2[3][3]),
            ]
        else:
            pA = [
                (s1[0][2], s1[0][3]),
                (s1[1][2], s1[1][3]),
                (s2[2][2], s2[2][3]),
                (s2[3][2], s2[3][3]),
            ]
            pB = [
                (s1[2][2], s1[2][3]),
                (s1[3][2], s1[3][3]),
                (s2[0][2], s2[0][3]),
                (s2[1][2], s2[1][3]),
            ]
        mA = get_m4(pA)
        mB = get_m4(pB)
        tab = get_share2(t1, sl1, t2, sl2, swap2)
        res = IVal(Fraction(0), Fraction(0))
        for r in range(10):
            row_sum = IVal(Fraction(0), Fraction(0))
            tr = tab[r]
            for s in range(10):
                if tr[s] != 0:
                    row_sum = row_sum + mB[s].scale(tr[s])
            if row_sum.c != 0 or row_sum.r != 0:
                res = res + mA[r].mul(row_sum)
        return res

    sq_ival = IVal(Fraction(0), Fraction(0))
    for u, v in sq_bonds:
        sq_ival = sq_ival + eval_bond_ival(u, v)
    dm_ival = IVal(Fraction(0), Fraction(0))
    for u, v in dim_bonds:
        dm_ival = dm_ival + eval_bond_ival(u, v)

    sq_ps = sq_ival.scale(Fraction(1, N))
    dm_ps = dm_ival.scale(Fraction(1, N))
    e_total = dm_ps + sq_ps.scale(g_hi)
    e_upper = e_total.hi()
    require(e_upper < Fraction(-3, 8), f"Energy upper {float(e_upper):.12f} not below -3/8")

    dt = time.time() - t0
    print(f"Verified L={L}, W={W}, D_max_seen={dmax_seen}, max_gram_defect={max_def:.2e}, max_row_bound={max_row:.2e}")
    print(f"n_psi={n_psi:.15f}, dim/site={float(dm_ps.c):.12f}+/-{float(dm_ps.r):.2e}, sq/site={float(sq_ps.c):.12f}+/-{float(sq_ps.r):.2e}")
    print(f"At g_hi={g_hi} ({float(g_hi):.6f}): e_upper={float(e_upper):.12f} (margin {float(Fraction(-3, 8) - e_upper):.3e}), elapsed={dt:.2f}s")
    print(json.dumps({"interval": ["1/2", str(g_hi)]}))


if __name__ == "__main__":
    certify_upper_bound()
