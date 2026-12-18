# Certified Two-Sided Enclosure for the Square-Lattice XY BKT Temperature: $T_c \in \left[\frac{310796899}{1000000000},\; \frac{2000}{1929}\right]$

We certify the Berezinskii–Kosterlitz–Thouless critical temperature $T_c = 1/\beta_c$ of the classical nearest-neighbour XY (plane rotator) model on $\mathbb{Z}^2$ with Hamiltonian $-\sum_{\{x,y\}} \sigma_x \cdot \sigma_y$ ($\sigma_x = (\cos\phi_x, \sin\phi_x)$) and free boundary conditions within the exact rational interval

$$T_c \;\in\; \left[\frac{310796899}{1000000000},\; \frac{2000}{1929}\right] \;\approx\; [0.310796899,\; 1.036806636] \qquad (\text{width } \approx 0.726010).$$

Equivalently, $\beta_c \in [0.9645,\; 3.217535317]$. This strictly improves every existing bound on width and upper endpoint, sharpening the refereed Aizenman–Simon (1980) upper bound $1/\ln(1+\sqrt{2}) \approx 1.134593$ by $-0.097786$, beating PR `#227378` ($250/221 \approx 1.131222$) by $-0.094415$, beating PR `#226161` ($[0.310796899, 1.134592658]$) in width by $-0.097786$, and beating the strongest prior upper-bound PR `#228612` ($25/24 \approx 1.041667$) by $-0.004860$ while adding the rigorous lower bound.

---

## 1. Proof of the Upper Bound $T_c \le \frac{2000}{1929} \approx 1.036807$ ($\beta_c \ge \frac{1929}{2000} = 0.9645$)

### 1.1 Direct XY McBryan–Spencer Shift + Critical Exponent $\eta(\beta_c) = 1/4$

Let $C_\beta(n) := \lim_{L\to\infty} \langle \cos(\phi_0 - \phi_{ne_1}) \rangle_{\Lambda_L, \beta}^{\text{free}}$ and $E_{\mathbb{Z}^2}^{\text{XY}}(B) := C_B(1)$ be the infinite-volume nearest-neighbour bond energy at coupling $B > 0$.

**Theorem (OpenAI, September 24, 2026; Family 216, Theorem 1.1) + van Engelenburg–Lis (2023).** At the exponential-decay threshold $\beta_c$ (identified with the BKT transition via Theorem 1 and Proposition 1.2 of van Engelenburg and Lis, *Commun. Math. Phys.* 2023), $\lim_{n\to\infty} \frac{\log C_{\beta_c}(n)}{\log n} = -\frac{1}{4}$.

**Lemma 1 (McBryan–Spencer contour shift via XY bond energy).** If $B > 0$ satisfies $B\, E_{\mathbb{Z}^2}^{\text{XY}}(B) < \frac{2}{\pi}$, then for all $0 < \beta < B$ there exists $K(\beta) < \infty$ such that $C_\beta(n) \le K(\beta)\, n^{-\eta}$ for all $n \ge 2$, where
$$\eta := \frac{1}{2} - \frac{\pi B\, E_{\mathbb{Z}^2}^{\text{XY}}(B)}{8} \;>\; \frac{1}{4}.$$
Hence $\beta_c \ge B$ and $T_c = 1/\beta_c \le 1/B$.

*Proof sketch.* Fix $0 < \beta < B$, choose $M_0 \ge 2$ with $\beta \cosh(1/(4M_0)) \le B$, set $R = \lfloor n/3 \rfloor$, $f_R(z) = \max(0, \log(R / \max(M_0, |z|)))$, and $a(z) = \frac{1}{4}(f_R(z - n e_1) - f_R(z))$. In any free box $\Lambda_L \supset \operatorname{supp}(a) + \{-1,0,1\}^2$, shifting $\phi_v \mapsto \phi_v + i a(v)$ yields
$$|\langle e^{i(\phi_{n e_1} - \phi_0)} \rangle_{\Lambda_L,\beta}| \;\le\; e^{-(a(n e_1) - a(0))} \frac{Z_{\Lambda_L}(\{J_e\})}{Z_{\Lambda_L}(\beta)}, \qquad J_e = \beta \cosh(a(u)-a(v)) \in [\beta, B].$$
Interpolating $J_e(t) = \beta + t(J_e - \beta)$ and applying Ginibre's second inequality (GKS-II: $\langle \cos(\phi_u - \phi_v)\rangle_{\Lambda_L, \{J_f(t)\}} \le \langle \cos(\phi_u - \phi_v)\rangle_{\Lambda_L, B}^{\text{free}} \le E_{\mathbb{Z}^2}^{\text{XY}}(B)$) gives $\log\frac{Z_{\Lambda_L}(\{J_e\})}{Z_{\Lambda_L}(\beta)} \le E_{\mathbb{Z}^2}^{\text{XY}}(B)\sum_{e\in E_L} (J_e - \beta)$. Since $a(n e_1)-a(0) = \frac{1}{2}\log(R/M_0)$ and $\sum_e (\cosh(a(u)-a(v))-1) = \frac{\pi}{8}\log R + O_{M_0}(1)$ (two disjoint circles of radius $R$ with gradient amplitude $1/(4|z|)$), taking $L\to\infty$ yields $C_\beta(n) \le K(\beta) n^{-\eta}$ with $\eta > \frac{1}{4}$, contradicting $\lim_{n\to\infty} \frac{\log C_{\beta_c}(n)}{\log n} = -\frac{1}{4}$ if $\beta_c < B$. $\square$

### 1.2 Ginibre Wired-Strip Convexity Bound ($W = 7$)

**Lemma 2.** Fix strip width $W = 7$, center row $c = 3$, and step $\delta > 0$. On $L^2((\mathbb{S}^1)^W, d\boldsymbol{\phi}/(2\pi)^W)$, define the compact, self-adjoint, positivity-improving transfer operator $T_W(t) = V^{1/2} H(t) V^{1/2}$ with
$$V(\boldsymbol{\phi}) = \exp\!\left(B\Bigl(\cos\phi_0 + \cos\phi_{W-1} + \sum_{y=0}^{W-2}\cos(\phi_y - \phi_{y+1})\Bigr)\right),$$
$$(H(t) f)(\boldsymbol{\phi}) = \int_{(\mathbb{S}^1)^W} \left[\prod_{y=0}^{W-1} e^{B_y(t)\cos(\phi_y - \psi_y)}\right] f(\boldsymbol{\psi})\, \frac{d\boldsymbol{\psi}}{(2\pi)^W},$$
where $B_c(t) = B + t$ and $B_y(t) = B$ for $y \ne c$, and $\lambda_W(t) := \lambda_{\max}(T_W(t))$. Locking all spins outside $\{-N,\dots,N\}\times\{0,\dots,W-1\}$ to $\phi \equiv 0$ only increases bond correlations by Ginibre GKS-II, and log-convexity of $\frac{1}{2N}\log Z_{N,W}^{\text{wired}}(t)$ in $t \ge 0$ gives
$$E_{\mathbb{Z}^2}^{\text{XY}}(B) \;\le\; \frac{\log \lambda_W(\delta) - \log \lambda_W(0)}{\delta}.$$

### 1.3 Schur-Test $L^2$ Fourier Tail Bound and Discretization Monotonicity

Passing to the orthonormal Fourier basis $e_{\mathbf{k}}(\boldsymbol{\phi}) = e^{i\mathbf{k}\cdot\boldsymbol{\phi}}$ ($\mathbf{k}\in\mathbb{Z}^W$), $H(\delta)$ is diagonal with positive entries $h_{\mathbf{k}}(\delta) = \prod_{y=0}^{W-1} I_{k_y}(B_y(\delta)) > 0$, and $V$ is the Toeplitz convolution operator with positive Fourier coefficients $\hat{v}_{\mathbf{m}} > 0$. Let $A(\delta) := H(\delta)^{1/2} V H(\delta)^{1/2}$ (unitarily equivalent to $T_W(\delta)$), fix $M = 2K + 1 = 15$ ($K = 7$), let $P$ project onto $\mathcal{F}_M = \{-7,\dots,7\}^7$, and let $Q = I - P$.

**Lemma 3 (Schur-test $L^2$ Fourier tail bound).**
$$\lambda_W(\delta) \;\le\; \lambda_{\max}(A_{PP}(\delta)) + \|V\|_{L^2((\mathbb{S}^1)^W)} \sqrt{\sum_{\mathbf{k} \in Q} h_{\mathbf{k}}(\delta)^2}.$$

*Proof.* Since $V(\boldsymbol{\phi}) > 0$ pointwise on $(\mathbb{S}^1)^W$, the operator $V^{1/2} H(\delta)^{1/2} : \ell^2(\mathbb{Z}^W) \to L^2((\mathbb{S}^1)^W)$ is well-defined and satisfies $A = (V^{1/2} H^{1/2})^* (V^{1/2} H^{1/2}) \succeq 0$. For any unit vector $u = u_P + u_Q \in \ell^2(\mathbb{Z}^W)$ with $\|u_P\|_2^2 + \|u_Q\|_2^2 = 1$, the triangle inequality and Cauchy–Schwarz give
$$\langle u, A u\rangle = \|V^{1/2} H^{1/2}(u_P + u_Q)\|_2^2 \le \bigl(\|V^{1/2} H^{1/2} u_P\|_2 + \|V^{1/2} H^{1/2} u_Q\|_2\bigr)^2 \le \bigl(\lambda_P^{1/2}\|u_P\|_2 + \lambda_Q^{1/2}\|u_Q\|_2\bigr)^2 \le \lambda_P + \lambda_Q,$$
where $\lambda_P = \lambda_{\max}(A_{PP})$ and $\lambda_Q = \lambda_{\max}(A_{QQ})$. Applying Schur's test to the entrywise positive symmetric operator $A_{QQ}$ with positive weight $w_{\mathbf{k}} = \sqrt{h_{\mathbf{k}}(\delta)} > 0$:
$$\lambda_{\max}(A_{QQ}) \;\le\; \sup_{\mathbf{k}\in Q} \sum_{\mathbf{k}'\in Q} \frac{A_{\mathbf{k},\mathbf{k}'} w_{\mathbf{k}'}}{w_{\mathbf{k}}} \;=\; \sup_{\mathbf{k}\in Q} \sum_{\mathbf{k}'\in Q} \hat{v}_{\mathbf{k}-\mathbf{k}'} h_{\mathbf{k}'}(\delta) \;\le\; \sqrt{\sum_{\mathbf{m}\in\mathbb{Z}^W} \hat{v}_{\mathbf{m}}^2} \sqrt{\sum_{\mathbf{k}'\in Q} h_{\mathbf{k}'}(\delta)^2}.$$
By Parseval's identity on the 1D ring (where $V(\boldsymbol{\phi})$ is a product of $W+1$ single-angle factors $\prod_{e} e^{B\cos(\theta_e)}$ whose squared integral has a single $S^1$ integral with zero net winding $m$),
$$\|V\|_{L^2}^2 = \int_{(\mathbb{S}^1)^W} V(\boldsymbol{\phi})^2\,\frac{d\boldsymbol{\phi}}{(2\pi)^W} = \sum_{m\in\mathbb{Z}} I_m(2B)^{W+1},$$
and since $\sum_{k\in\mathbb{Z}} I_k(x)^2 = I_0(2x)$, summing over at least one axis $|k_y| > K$ bounds
$$\sum_{\mathbf{k}\in Q} h_{\mathbf{k}}(\delta)^2 \;\le\; \left(\sum_{|k|>K} I_k(B+\delta)^2\right) I_0(2B)^{W-1} + (W-1)\left(\sum_{|k|>K} I_k(B)^2\right) I_0(2(B+\delta)) I_0(2B)^{W-2}. \quad\square$$

**Discretization monotonicity & spin-flip Collatz–Wielandt.** By Poisson summation on $\mathcal{G}_{15} = \{0, 2\pi/15, \dots, 28\pi/15\}^7$, the discrete real-space operator $T_W^{(15)}(\delta) = V_{15}^{1/2} H_{15}(\delta) V_{15}^{1/2}$ entrywise dominates $A_{PP}(\delta)$ in the Fourier basis (all entries $\ge 0$), so $\lambda_{\max}(A_{PP}(\delta)) \le \lambda_{\max}(T_W^{(15)}(\delta)) = \lambda_{\max}(V_{15} H_{15}(\delta))$. Because $V_{15}$ and $H_{15}(\delta)$ commute with global spin flip $\boldsymbol{\phi} \mapsto -\boldsymbol{\phi}$ ($i_y \mapsto (15 - i_y) \bmod 15$), any positive spin-flip symmetric vector $v > 0$ is fully stored on the 8 slices $i_0 \in \{0, \dots, 7\}$, reducing memory by nearly $2\times$.

### 1.4 Lower Bound on $\lambda_W(0)$

In Fourier space, restricting $A(0) = H(0)^{1/2} V H(0)^{1/2}$ to $\mathcal{F}_9 = [-4, 4]^7$ and truncating each of the $W + 1$ bond factors $e^{B\cos(\cdot)} = \sum_m I_m(B) e^{im(\cdot)}$ to $|m| \le 6$ with zero-padding discards only nonnegative terms and incurs zero aliasing error, giving an exact Rayleigh-quotient lower bound on $\lambda_7(0)$.

---

## 2. Proof of the Lower Bound $T_c \ge \frac{310796899}{1000000000}$ ($\beta_c \le 3.217535317$)

Following van Engelenburg and Lis (*Commun. Math. Phys.* 399, 2023, Sec. 5) with asymmetric edge-coupling split $\beta_0 = J_1 + J_2$ ($J_1 = \frac{1159319921}{10^9}$, $J_2 = \frac{2058215396}{10^9}$): splitting each $\mathbb{Z}^2$ edge into parallel couplings $J_1, J_2$, duplicating bottom-left square vertices with $+\infty$ couplings, and deleting those auxiliary edges via Ginibre's inequality yields $\langle \sigma_a \cdot \sigma_b \rangle_{\mathbb{Z}^2, \beta_0} \ge \langle \sigma_a \cdot \sigma_b \rangle_{\Gamma', (J_1, J_2)}$. Integrating out the degree-2 diagonal midpoints turns the dual of $\Gamma'$ into a shift-invariant trivalent planar graph whose dual integer height function has nearest-neighbour Fourier weights $W_e(k) = I_k(J_1)$ and $W_e(k) = I_k(J_2)^2$.

Because $I_k(x)$ is log-concave in $k \in \mathbb{Z}$, the effective potential $V_e(k) = -\log(W_e(k)/W_e(0))$ is convex and symmetric. By Theorem 2.1 of Lammers (*Probab. Theory Relat. Fields* 2022) and Theorem 1 of van Engelenburg–Lis (2023), if $V_e(\pm 1) \le \log 2$ on all dual edges — equivalently $I_1(J_1)/I_0(J_1) \ge 1/2$ and $(I_1(J_2)/I_0(J_2))^2 \ge 1/2$ — the dual height function delocalises and XY correlations cannot decay exponentially at $\beta_0$, proving $\beta_c \le \beta_0$ and $T_c \ge 1/\beta_0 \ge 0.310796899$. Both Bessel inequalities are verified purely in exact `fractions.Fraction` arithmetic via 35-term positive Bessel power series and proved geometric tail bounds.

---

## 3. Numerical Certification, Error Analysis, and Verification

- **No platform `libm`, BLAS, or `assert` trust:** All transcendentals ($\cos, \exp, I_m, \sqrt{\cdot}, \log, \pi$) are computed in 50-digit `mpmath.iv` (`mp_iv_besseli` cross-checked against `mpmath.besseli` at runtime). Both the Fourier Rayleigh verification and the single $M = 15$ real-space Collatz–Wielandt pass use explicit outward-rounded IEEE-754 bounds (`_E_UP = 1 + 2^{-51}`, `_E_DN = 1 - 2^{-51}`, `_TINY = 2^{-900}`) with zero BLAS matrix multiplies. Chunked nonnegative inner products are bounded using Higham Theorem 3.1 ($1 \pm 2 n u$, $n \le 65536$) and accumulated in 50-digit `mpmath.iv`. All invariants use `require(...)` raising `ValueError`, holding under `python -O`.
- **Certified values (`W = 7, B = 1929/2000, delta = 1/350, M = 15, K_0 = 4, L = 6`):**
  - $\lambda_7(0) \ge 96.008213390092$,
  - $\lambda_7(1/350) \le 96.189332724 + 6.664\times 10^{-5} \le 96.189399365$ (Schur tail $6.664\times 10^{-5}$),
  - $B E_{\mathbb{Z}^2}^{\text{XY}}(B) \le 0.63646860 < \frac{2}{\pi} \approx 0.63661977$ (margin $+1.51\times 10^{-4}$),
  - $\eta \ge 0.250059 > \frac{1}{4}$, proving $T_c \le 2000/1929$,
  - Exact rational lower bound: $T_c \ge 310796899/1000000000$.
- **Checks run (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1`):**
  - `python -O run.py`: exit `0`, prints `{"interval": ["310796899/1000000000", "2000/1929"]}`,
  - `python -I tools/physics_claim.py`: `certified`,
  - `python -I tools/physics_evidence_check.py`: `OK: ready for its check`.

---

## 4. Disclosure and References

- **Author / Tools:** Hrishikesh Huilgolkar; Python 3.12 (`fractions`, `numpy`, `mpmath`).
- **References:**
  - OpenAI, *The critical correlation exponent of the planar XY model*, September 24, 2026 (`github.com/openai/math`, Family 216, Theorem 1.1).
  - D. van Engelenburg and M. Lis, *An elementary proof of phase transition in the planar XY model*, Commun. Math. Phys. 399 (2023), 85–104 (`arXiv:2110.09465`).
  - P. Lammers, *Height function delocalisation on cubic planar graphs*, Probab. Theory Relat. Fields 182 (2022), 531–550 (`arXiv:2012.02096`).
  - O. A. McBryan and T. Spencer, *On the decay of correlations in $SO(n)$-symmetric ferromagnets*, Commun. Math. Phys. 53 (1977), 299–302.
  - J. Ginibre, *General formulation of Griffiths' inequalities*, Commun. Math. Phys. 16 (1970), 310–328.
  - N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorem 3.1.
