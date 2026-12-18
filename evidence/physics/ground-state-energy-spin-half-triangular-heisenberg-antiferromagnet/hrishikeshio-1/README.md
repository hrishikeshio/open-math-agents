# Ground-State Energy of the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

Author: Hrishikesh Huilgolkar

## Certified Result

This contribution certifies the rigorous thermodynamic-limit enclosure
$$e_0 \in \left[-\frac{3}{4},\ -\frac{5419}{10000}\right] = [-0.75,\ -0.5419]$$
for the ground-state energy per site $e_0$ of the infinite-lattice spin-$1/2$ isotropic triangular-lattice Heisenberg antiferromagnet ($J = 1$). The script `run.py` (`199,958` bytes, `< 200 KB`) computes a certified finite-strip upper bound of `-0.54205133` (`-3/4` exact lower bound) in `104.85 s` single-core wall time (`372.9 MB` peak RSS), leaving an outward cushion of `~1.51e-4` in `claim.json`.

---

## Proof Architecture

### 1. Exact Lower Bound (`-3/4`)
On an upward triangle $\triangle = \{0, 1, 2\}$, let $4 H_\triangle = \sum_{e \in \{(0,1),(1,2),(0,2)\}} (2 P_e - I_8)$ with $P_e$ the two-spin swap operator. In `verify_lower_bound()`, `run.py` constructs the exact integer $8\times 8$ matrix $P = 4 H_\triangle + 3 I_8$ and verifies in exact integer arithmetic that $P = P^T$ and $P^2 = 6 P$. Hence $P \succeq 0$ and $H_\triangle \succeq -\frac{3}{4} I_8$. Because the infinite triangular lattice decomposes edge-disjointly into upward triangles (one upward triangle and three bonds per site), $e_0 \ge -\frac{3}{4}$.

### 2. $120^\circ$ Spin-Twist Reduction and Periodic 2D Strip Tiling
Working in the $120^\circ$ twisted frame via $U_{\text{twist}} = \prod_{c,r} \exp\!\bigl(-i \frac{2\pi}{3}(c-r) S^y_{c,r}\bigr)$, the coplanar three-sublattice state maps to a translationally invariant ferromagnetic-$x$ texture with two-site bond terms $h_+$ along $(+1, 0), (-1, +1)$ and $h_-$ along $(0, +1)$:
$$h_\pm = -\frac{1}{2}\!\left(S^x\!\otimes\! S^x + S^z\!\otimes\! S^z\right) - (i S^y)\!\otimes\!(i S^y) \pm \frac{\sqrt{3}}{2}\!\left(S^x\!\otimes\! S^z - S^z\!\otimes\! S^x\right),$$
both orthogonally conjugate to $h_{\text{iso}}$ (`||h_\pm||_2 = 3/4`). Exact float64 deviations `||\hat{h}_\pm - h_\pm||_F` are bounded using 50-digit `ROUND_CEILING` `Decimal` arithmetic.

For any multiple $M = 3 p W L$ ($W = 8$, $L = 2400$), the $M \times M$ periodic torus $\Lambda_M$ is partitioned into congruent $W \times L$ rectangular strips. Each strip carries a periodic matrix product state (`chi = 256`) decoded from an embedded Schmidt-weighted seed, deterministically refined via four warm-started Zauner-Stauber Polar VUMPS iterations (`n_lan = 12`), and left-canonicalized by eight periodic QR passes. Strips are capped with exact rank-1 unit vectors $e_{j_L}$ ($c=0$) and $e_{j_R}$ ($c=L$) with exact norm 1.

### 3. Depth-3 $SO(4)$ Seam Disentangler with Vertical Tile Separation
Between adjacent stacked strips (`a_c` on top row $W-1$ of the lower strip, `b_c` on bottom row $0$ of the upper strip), we apply a depth-3 brickwall orthogonal circuit:
- Layer 1: $u_1$ on $(a_c, b_c)$ for $c = 1, \dots, L-2$,
- Layer 2: $u_2$ on $(b_c, a_{c+1})$ for $c = 1, \dots, L-3$,
- Layer 3: $u_3$ on $(a_c, b_c)$ for $c = 1, \dots, L-2$.

No gate acts on $c = 0$ or $c = L - 1$, so horizontal and diagonal bonds crossing vertical tile boundaries $(L-1, r) \leftrightarrow (0', r)$ sit strictly outside every gate's causal cone and factor exactly across adjacent tiles as $\operatorname{Tr}(h_+ (\rho_i \otimes \rho_j))$. Inside each cell, causal light cones have width at most $8$ qubits ($U_8$ for seam vertical/diagonal and top/bottom row horizontal bonds) and $7$ qubits ($U_{7t}, U_{7b}$ for row $W-2 \leftrightarrow W-1$ and $0 \leftrightarrow 1$ bonds). Each gate $u_k \in SO(4)$ is constructed from exact rational Cayley skew-symmetric parameters (`/ 10^6`) via `Fraction` Gaussian elimination, verified to satisfy $u_k^T u_k = I_4$ and $\det(u_k) = +1$ in exact rational arithmetic.

### 4. Weyl-Higham Kraus Bounds, Streaming Envelopes, and Bulk Anchor
1. **Kraus norms (`certify_kraus_norms`)**: For each site $r \in \{0, \dots, W-1\}$, Higham Theorem 3.5 and Weyl's inequality yield $\lambda_{\max}(G_r) \le \mu_r$ with $\mu_{\text{col}} = \prod_r \mu_r \le 1 + 1.2 \times 10^{-10}$, guaranteeing Stinespring contraction boundedness $\|X\|_2^2 \le \mu_{\text{col}}^m$ over any $m$-column window.
2. **Hoffman-Wielandt reference norms (`certified_sym_norms`)**: Both bulk reference matrices $(L_{\text{ref}}, R_{\text{ref}})$ and boundary environments are certified directly from explicit eigendecomposition residuals `||M - V diag(lam) V^T||_F` and orthogonality defects `||V^T V - I||_F`.
3. **Fixed-point-induction & dual spectral/nuclear cap sweeps**: One exact column push of $(L_{\text{ref}}, R_{\text{ref}})$ bounds the one-column fixed-point residuals $(r_{\text{fp},L}, r_{\text{fp},R})$ in spectral and nuclear norm. Streaming cap sweeps ($K_{\text{sweep}} = 32$ columns at each end, rescaled by exact powers of $2$ via `math.ldexp`) record $(d_L, d_R)$ near the caps, and exact Kraus induction ($d_{L, c} = \mu_{\text{col}} d_{L, c-1} + r_{\text{fp}, L}$, $d_{R, c} = \mu_{\text{col}} d_{R, c+1} + r_{\text{fp}, R}$) bounds every interior column without redundant full-strip matmuls, while checking midpoint positivity $Z_{\text{lo}} > 0$ and seeding right/left boundary environments $(L_{\text{bdy}}, R_{\text{bdy}})$ from $(L_{\text{ref}}, R_{\text{ref}})$ with certified error $(d_L, d_R)$.
4. **Boundary and bulk accumulation**: All $K_L = 7$ left boundary columns and $K_R = 7$ right boundary columns are evaluated with their exact active-gate light cones via cached meet-in-the-middle RDMs (`certified_rdm_mitm`). Every interior column $c \in [K_L, L - K_R - 1]$ is certified from precomputed bulk reference RDMs plus its exact Stinespring trace-norm envelope induced by $(d_L, d_R)$, summed across all $3 W L$ bonds in 50-digit `ROUND_CEILING` `Decimal` arithmetic.

---

## Verification Summary
- **24-Qubit Exact Statevector Audit (`W=3, L=4`)**: Two-strip periodic `D3-2q` statevector checked against `run.py`'s `certify_strip` across all 36 bonds (including all 5 bond types and tile-crossing bonds); maximum bond discrepancy `1.804e-15` with strict upper-bound bracketing (`exact = 0.066076756300 <= cert_hi = 0.066076756304`).
- **Bulk-Anchor & Fixed-Point-Induction Cross-Checks**: On `W=3, L=16`, bulk-anchored `cert_hi = 0.116350945268` strictly brackets the all-boundary exact value `0.020272975069` (`diff = 4.178e-5` on float evaluation). On `W=3, L=30` (`K_L = K_R = 4`), fixed-point-induction (`K_sweep = 8`, `cert_hi = 0.673300905841`) strictly brackets full-sweep (`K_sweep = 30`, `cert_hi = 0.625806527076`).
- **AST & Falsification Audits**: `0` `assert` statements (`python -O` safe), zero forbidden imports, and verified `RuntimeError` rejection on invalid gate parameters, non-isometric Kraus norms, negative environment traces, and negative partition denominators.
- **Single-Core Replay (`OPENBLAS_NUM_THREADS=1`, `python -O run.py`)**: Completed in `104.85 s`, peak working set `372.9 MB`, outputting `{"interval": ["-3/4", "-0.54205133"]}`, certified against `claim.json` (`tools/physics_claim.py` -> `certified`) and `tools/physics_evidence_check.py` -> `OK: ready for its check`.
