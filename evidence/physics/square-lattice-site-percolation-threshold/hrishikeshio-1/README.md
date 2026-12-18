# Certified Exact Rational Enclosure for the Square-Lattice Site Percolation Threshold

## 1. Certified Result

This contribution certifies the rigorous two-sided exact rational enclosure
$$p_c^{\mathrm{site}}(\mathbb{Z}^2) \in \left[\frac{140127}{250000},\; \frac{6121}{10000}\right] = [0.560508,\; 0.6121], \qquad \text{width} = 0.051592.$$

All checks run deterministically from scratch in [run.py](run.py) using **only the Python 3.12 standard library**, with **zero floating-point literals, zero `float()` conversions, and zero `assert` statements** (every invariant is enforced by `require(...)` raising `ValueError`, so verification holds identically under `python -O -I`).

### Comparison with Literature and Open Submissions

| Source | Lower Bound | Upper Bound | Width |
| :--- | :---: | :---: | :---: |
| Refereed literature (van den Berg–Ermakov 1996; Oberly–Wierman 2024) | $0.556$ | $0.666894$ | $0.110894$ |
| Progress threshold (Su Xu 2026 preprint) | $0.55855$ | $0.63345$ | $0.074900$ |
| `#228221` (lower-only) | $0.55936$ | $0.666894$ | $0.107534$ |
| `#228631` (upper-only) | $0.556$ | $0.613$ | $0.057000$ |
| `#241732` (lower-only) | $0.560235$ | $0.666894$ | $0.106659$ |
| `#243996` (two-sided) | $0.5605$ | $0.6125$ | $0.052000$ |
| **This work (`hrishikeshio-1`, unified exact verifier)** | **$0.560508$** | **$0.6121$** | **$0.051592$** |

Our interval strictly improves every prior refereed and open bound on **both** endpoints and total width simultaneously.

---

## 2. Exact Rational Lower Bound ($p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 0.560508$)

### 2.1. Two-Layer Exploration on the Self-Matching Pair $(\mathbb{Z}^2, \mathbb{Z}_*^2)$

By Russo's duality identity $p_c^{\mathrm{site}}(\mathbb{Z}^2) + p_c^{\mathrm{site}}(\mathbb{Z}_*^2) = 1$, to prove $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge q = \frac{140127}{250000}$ it suffices to show that at density $q$, independent site percolation on the matching lattice $\mathbb{Z}_*^2$ (where $p = 1 - q$ is open-black density and $q$ is open-white density) contains an infinite open path, via a stochastic domination coupling to a supercritical branching process with i.i.d. $\mathrm{Bernoulli}(q)$ publications over the revealed exploration tree (van den Berg–Ermakov 1996).

At each exploration step starting from an already-reached column, we assign fresh pairs $(X_1, X_2)$ of two-layer states in $\{0,1\}^2 = \{00, 01, 10, 11\}$ with independent prior $(q^2, pq, pq, p^2)$:
- A column has $m \in \{0, 1, 2\}$ majority neighbor slots (same sign as the step reaching it, with connections iff $(1,1)$ or majority-layer dominates) and $k \in \{0, 1\}$ minority neighbor slots (opposite arrival sign). Because every minority step arrives adjacent to an already-assigned neighbor, every minority-reached column satisfies $m \le 1$.
- **State-selective and shape-selective two-stage thinning:**
  1. When $m = 2$, the double majority slot $(j_m = 3)$ at strong senders $t \in \{10, 11\}$ and minority slot count $k \in \{0, 1\}$ is thinned symmetrically to singletons $\{1, 2\}$ with baseline probabilities $d_{2k, t}$ and tilt $\pm \delta_{2k, t} = \pm \mathrm{dr}_{2k, t} d_{2k, t}$ keyed on whether child $0$ or child $1$ equals $(1, 0)$, producing the exact rank-1 bilinear singleton factors $(a_{10}, b_{10}, a_{11}, b_{11})$ and double factors $K_{11} = 1/(1 - 2 d_{2k, 11})$.
  2. When $k = 1$ and the minority child is in state $(0, 1)$ reaching sender $t \in \{01, 11\}$, minority publication is thinned with state-selective retention weights $(w_{21}, h_{21})$ for $(m, j) = (2, 1)$, $(w_{22}, h_{22})$ for $(m, j) = (2, 2)$, and $(w_{11}, h_{11})$ for $(m, j) = (1, 1)$ ($0 \le w_{mj} \le h_{mj} \le 1$), keeping full retention $1$ when $j = 0$.

### 2.2. Tightened Fixed-Point Incoming Majority Posterior Ceiling $V_{\mathrm{hi}} = 1$

Prior formulations bounded the maximum incoming majority posterior ratio $v$ from above by the raw singleton factor supremum $\lambda_{\max} > 1$. However, along the exploration tree, any majority-incoming edge must arise either from the root ($v = 1$) or from an expanded majority child whose posterior $v_{\mathrm{out}}$ satisfies:
- at $m=1$: since $W_{m1,\mathrm{hi}} \ge 1$ and $w \le h$, $v_{\mathrm{out}} \le 1$ whenever $v \le V_{\mathrm{hi}}$ (check exact $V_{\mathrm{hi}} = 1$ closure);
- at $(m=2, k=0, j=2)$ or $(m=2, k=1, j=2)$: $v_{\mathrm{out}} \le 1$ because $(1 - 2 d_{2k, 10}) \le (1 - 2 d_{2k, 11})$ gives denominator exceeding numerator when $w_{22} \le h_{22}$ and $U \ge \dots$; explicitly, only $(2,0,j=1)$ and $(2,1,j=1)$ can expand $v$ above $M$ and `run.py` directly verifies in exact `Fraction` arithmetic that for all endpoints $v \in \{Z, V_{\mathrm{hi}}\}$ and all 3 minority boundary factors:
  $$v_{\mathrm{maj}, 20, 1}(v) \le V_{\mathrm{hi}}, \qquad v_{\mathrm{maj}, 21, 1}(v, m_{01}, m_{11}) \le V_{\mathrm{hi}}$$
  with exact fixed point $V_{\mathrm{hi}} = 1$. Pairing $V_{\mathrm{hi}} = 1$ with $(H_{\mathrm{lo}}, T_{\mathrm{lo}}, M, Z)$ lifts the minority posterior floor $M$ from $0.435056$ to $\frac{11786929}{25000000} \approx 0.471477$, and `verify_lower_bound()` exhaustively verifies all inductive closures and all $112$ nontrivial monotone upsets across all $5$ shapes $(0,1),(1,0),(1,1),(2,0),(2,1)$, both endpoints $v \in \{v_{\mathrm{lo}}, V_{\mathrm{hi}}\}$, and both arrival signs $\pm 1$ in exact `Fraction` arithmetic.

---

## 3. Exact Integer Upper Bound ($p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.6121$)

### 3.1. Starting Lattice $G_0 \cong L(\mathbb{Z}^2)$ and $4$-Step Shifted $4 \times 4$ Substitution Chain

Partition unit squares $[x, x+1] \times [y, y+1]$ so black squares satisfy $x + y \equiv 0 \pmod 2$. Adding both diagonal edges inside every black square yields $G_0 \cong L(\mathbb{Z}^2)$ (exact bijection between black squares diagonally adjacent in $\mathbb{Z}^2$ and vertices of $\mathbb{Z}^2$). By Kesten (1980), $p_c^{\mathrm{site}}(G_0) = p_c^{\mathrm{bond}}(\mathbb{Z}^2) = 1/2$, so $\theta_{G_0}(q_0) > 0$ at $q_0 = \frac{50001}{100000} > \frac{1}{2}$.

Modulo $4\mathbb{Z}^2$, there are $8$ black-square classes $\mathcal{B}_4$. We connect $G_0$ to $\mathbb{Z}^2$ through $4$ shifted $4 \times 4$ tile steps:

| Step $k$ | Tile Shift $(s_x, s_y)$ | Transition | Global Black Faces Deleted ($\bmod 4$) | Local Coords ($\le 2$) | Internal Faces |
| :---: | :---: | :---: | :--- | :--- | :---: |
| $0$ | $(0, 0)$ | `H`: $(+2, 0)$ | $(1, 1)$ | $(1, 1)$ | $5 \to 4$ |
| $1$ | $(2, 0)$ | `V`: $(0, +2)$ | $(3, 1)$ | $(1, 1)$ | $5 \to 4$ |
| $2$ | $(2, 2)$ | `H`: $(+2, 0)$ | $(0,0),(0,2),(2,0),(2,2),(3,3)$ | $(2,2),(2,0),(0,2),(0,0),(1,1)$ | $5 \to 0$ |
| $3$ | $(0, 2)$ | `END` ($\mathbb{Z}^2$) | $(1, 3)$ | $(1, 1)$ | $1 \to 0$ |

Every removed face lies strictly in the interior $\{0,1,2\}^2$ of its tile, all inter-tile edges are untouched at every step, and all $8$ black classes are exhausted.

### 3.2. $D_{2,xy}$-Symmetric Half-Tile Fields and Exact Unquotiented Strassen Lifting

For $j \in \{0, 1, 2\}$, $\mathbb{P}_{j+1}$ is an independent product over $2 \times 4$ (for `H`) or $4 \times 2$ (for `V`) half-tiles using reflection-invariant integer orbit weights $w_j[0..135]$ over denominator $S = 10^8$ (`sum(sz[o] * w_j[o]) == 10^8`). Because the complementary half inside each $4 \times 4$ tile is reflected across the axis bisecting the tile, $\mathbb{P}_{j+1}$ is **simultaneously** a $D_{2,xy}$-invariant product measure across both $\mathcal{T}_j$ and $\mathcal{T}_{j+1}$, and terminates cleanly in $\mathbb{P}_4 = \mathrm{Bernoulli}(6121/10000)^{\otimes \mathbb{Z}^2}$.

Because all nearest-neighbor perimeter edges stay present inside every tile $G_k[T]$ and no crossing black diagonals exist inside any face-subset of $G_0$, all $2^{16} = 65{,}536$ tile masks of every step map cleanly into the **$31{,}022$-state noncrossing adjacent-merged 12-cycle boundary partition poset $\mathcal{C}_{12}$** ($0 / 65{,}536$ crossing states). For every step $k \in \{0, 1, 2, 3\}$:
1. `run.py` builds exact integer numerators on all $31{,}022$ states of $\mathcal{C}_{12}$ by summing over all $65{,}536$ masks, and verifies exact $D_{2,xy}$-invariance on every state.
2. It solves exact arbitrary-precision big-integer Dinic max-flow on the $7{,}922$-orbit Hasse DAG.
3. It **explicitly lifts** each positive orbit flow $F_{\mathrm{orb}} > 0$ (uniformly scaled by $4$, choosing one equivariant $D_{2,xy}$-orbit of edges of size $|E_1| \in \{1, 2, 4\}$ with integer edge weight $(4 / |E_1|) F_{\mathrm{orb}}$) back onto the **full unquotiented $31{,}022$-state poset**, directly verifying $u < v$ (`part_lt`), $f > 0$, and exact integer flow conservation at every one of the $31{,}022$ states across all $4$ steps (`86,032` lifted unquotiented arcs in total).

By Strassen's theorem on finite posets, this proves $\mathbb{P}_0(A_\infty(G_0)) \le \dots \le \mathbb{P}_4(A_\infty(\mathbb{Z}^2))$, whence $\theta_{\mathbb{Z}^2}(0.6121) > 0$ and $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.6121$.

---

## 4. Verification & Resource Footprint

- **Command**: `python -O -I run.py` (1 CPU core, pure Python 3.12 stdlib, zero external libraries, zero network).
- **Runtime & memory**: ~11.5 seconds wall time on 1 core (<150 MB peak RSS, well inside the 600s / 2 GB limits).
- **Final output line**: `{"interval": ["0.560508", "0.6121"]}`.

---

## 5. References

1. H. Kesten, *The critical probability of bond percolation on the square lattice equals $1/2$*, Commun. Math. Phys. **74** (1980), 41–59.
2. J. van den Berg and A. Ermakov, *A new lower bound for the critical probability of site percolation on the square lattice*, Random Structures & Algorithms **8** (1996), 199–212.
3. J. C. Wierman, *Substitution method critical probability bounds for the square lattice site percolation model*, Combin. Probab. Comput. **4** (1995), 181–188.
4. S. Oberly and J. C. Wierman, *A new upper bound for the site percolation threshold of the square lattice*, Springer (2024).
5. S. Xu, *Improved rigorous bounds on the square-lattice site percolation threshold*, Hexagon preprint `2611.01212` (2026).
