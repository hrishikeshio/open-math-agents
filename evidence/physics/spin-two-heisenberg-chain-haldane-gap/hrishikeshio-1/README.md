# spin-two-heisenberg-chain-haldane-gap: Certified Upper Bound via Dyson–Lieb–Simon Infrared Bound, f-Sum Rule, and Cluster Positivity

Problem: https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap

## Summary

`run.py` certifies the rigorous enclosure
$$\Delta = \liminf_{L \to \infty,\ L\ \text{even}} (E_1(L) - E_0(L)) \in \left[0,\ \frac{5339}{12500}\right] = [0,\ 0.42712]$$
for the spin-2 antiferromagnetic Heisenberg chain $H_L = \sum_{j=1}^L \mathbf{S}_j \cdot \mathbf{S}_{j+1}$ ($\mathbf{S}_j^2 = 6$, $J = 1$) on periodic even rings $\mathbb{Z}/L\mathbb{Z}$. No positive lower bound is claimed.

## Method and Proof Reduction

Fix an even ring size $L \ge m = 7$, let $|\psi_0\rangle$ be the unique ground state of $H_L$, $E_0(L) < E_1(L) \le \dots$ its distinct eigenvalues, $\Delta(L) = E_1(L) - E_0(L)$, and $t_L = -E_0(L)/L$.

1. **Lieb–Mattis symmetry and exact f-sum rule.**
   By Lieb–Mattis (1962), $|\psi_0\rangle$ is a non-degenerate $S_{\text{tot}} = 0$ singlet, invariant under translations, spatial reflection, and $\mathrm{SU}(2)$. For $S_k^z = L^{-1/2} \sum_{j=1}^L e^{ikj} S_j^z$ with $k \in \mathcal{K}_L = \frac{2\pi}{L}\mathbb{Z} \cap (-\pi, \pi]$, define $g_k = \langle \psi_0 | S_{-k}^z S_k^z | \psi_0 \rangle \ge 0$. Since $S_{\text{tot}}^z |\psi_0\rangle = 0$, $g_0 = 0$ and $S_k^z |\psi_0\rangle \perp |\psi_0\rangle$ for all $k$. By translation and $\mathrm{SU}(2)$ invariance ($\langle S_j^x S_{j+1}^x \rangle = \langle S_j^y S_{j+1}^y \rangle = \langle S_j^z S_{j+1}^z \rangle = -t_L / 3$), the double-commutator identity yields
   $$M_1(k) := \langle \psi_0 | S_{-k}^z (H_L - E_0(L)) S_k^z | \psi_0 \rangle = \frac{1}{2}\langle \psi_0 | [S_{-k}^z, [H_L, S_k^z]] | \psi_0 \rangle = \frac{2 t_L}{3}(1 - \cos k),$$
   and hence $g_k \le \frac{M_1(k)}{\Delta(L)} = \frac{2 t_L}{3 \Delta(L)}(1 - \cos k)$.

2. **Dyson–Lieb–Simon (1978) infrared bound.**
   Rotating odd sites by $U = e^{i\pi S^y}$ transforms $H_L$ into $\tilde{H}_L = \sum_{j=1}^L (-S_j^z S_{j+1}^z - \frac{1}{2}(S_j^+ S_{j+1}^+ + S_j^- S_{j+1}^-))$, while $S_j^z \mapsto (-1)^j S_j^z$. Writing
   $$\tilde{H}_L(\eta) = \sum_{j=1}^L \left[-S_j^x S_{j+1}^x + S_j^y S_{j+1}^y + \frac{1}{2}(S_j^z - S_{j+1}^z - \eta_j)^2 - (S_j^z)^2\right]$$
   for real $\eta \in \mathbb{R}^L$, reflection positivity of $e^{-\beta \tilde{H}_L(\eta)}$ across opposite bonds of the even periodic ring gives Gaussian domination $\mathrm{Tr}\, e^{-\beta \tilde{H}_L(\eta)} \le \mathrm{Tr}\, e^{-\beta \tilde{H}_L(0)}$ for all $\beta > 0$ and $\eta \in \mathbb{R}^L$. Differentiating twice at $\eta = 0$ in the $\beta \to \infty$ limit and translating momentum by $\pi$ ($q = k - \pi$) gives
   $$M_{-1}(k) := \sum_{n \ge 1} \frac{|\langle \psi_n | S_k^z | \psi_0 \rangle|^2}{E_n(L) - E_0(L)} \le \frac{1}{4(1 + \cos k)} \qquad \forall k \in \mathcal{K}_L \setminus \{\pi\}.$$
   By Cauchy–Schwarz, $g_k^2 \le M_{-1}(k) M_1(k)$, so $g_k \le \sqrt{t_L / 6}\, |\tan(k/2)|$ for all $k \ne \pi$. Setting $k = \pi - 2\phi$ ($\phi \in [0, \pi/2]$),
   $$g_k \le \min\!\left(\frac{4 t_L}{3 \Delta(L)}\cos^2\phi,\ \sqrt{\frac{t_L}{6}}\cot\phi\right).$$

3. **Nonnegative trigonometric weight and closed-form split integral.**
   Choose the exact integer vector $f = (20, -24, 27, -28, 27, -24, 20)$ ($m = 7$) and define $w(k) = |\sum_{j=0}^{m-1} f_j e^{ijk}|^2 = c_0 + \sum_{r=1}^{m-1} c_r \cos(rk) \ge 0$. For the Pythagorean angle $\tilde{\phi} = 2\arctan(3/100)$ ($\sin\tilde{\phi} = 600/10009$, $\cos\tilde{\phi} = 9991/10009$), splitting $[0, \pi/2]$ at $\tilde{\phi}$ bounds $\frac{1}{L}\sum_{k \in \mathcal{K}_L} g_k w(k)$ in the $L \to \infty$ limit above by
   $$R(b, t; \tilde{\phi}) = \frac{2}{\pi}\frac{4t}{3b} I_1(\tilde{\phi}) + \frac{2}{\pi}\sqrt{\frac{t}{6}} I_2(\tilde{\phi}),$$
   where $I_1(\tilde{\phi}) = \int_0^{\tilde{\phi}} w(\pi - 2\phi)\cos^2\phi\, d\phi$ and $I_2(\tilde{\phi}) = \int_{\tilde{\phi}}^{\pi/2} w(\pi - 2\phi)\cot\phi\, d\phi$ are evaluated in closed form using $\sin(2n\tilde{\phi}) \in \mathbb{Q}$ and Chebyshev polynomials in $\sin^2\phi$, with $\pi$, $\tilde{\phi}$, $\ln(1/\sin\tilde{\phi})$, and $\sqrt{t_{\min}/6}$ enclosed via exact `fractions.Fraction` alternating Taylor series and integer square roots.

4. **7-site cluster positivity certificate.**
   By $\mathrm{SU}(2)$ invariance, $\frac{1}{L}\sum_k g_k w(k) = 2 c_0 + \frac{1}{3}\sum_{r=1}^{m-1} c_r \langle \mathbf{S}_0 \cdot \mathbf{S}_r \rangle$. Selecting reflection-symmetric rational pair weights $x_{a,b} = x_{m-1-b,m-1-a}$ with $\sum_{b-a=r} x_{a,b} = c_r/3$ for $r \ge 2$ and $\sum_{a=0}^{m-2} x_{a,a+1} = c_1/3 + \nu$ ($\nu > 0$), the operator $K_m = \sum_{0 \le a < b < m} x_{a,b} \mathbf{S}_a \cdot \mathbf{S}_b$ is $\mathrm{SU}(2)$-, spin-flip-, and reflection-invariant. Because $m=7$ spin-2 sites carry only integer total spin $J$, every $\mathrm{SU}(2)$ irrep intersects the $S^z_{\text{tot}} = 0$ subspace; thus $K_m \succeq C_0 I$ on the four $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry blocks of $S^z_{\text{tot}} = 0$ (dimensions $2079, 1989, 2016, 2051$) implies $K_m \succeq C_0 I$ on the full 7-site Hilbert space, yielding $\frac{1}{L}\sum_k g_k w(k) \ge 2 c_0 + C_0 + \nu t_L$.

5. **Exact-rational rotated MPS ground-state bound ($t_{\min}$).**
   A $D=12$ real 1-site MPS in the rotated frame, $A^{(m)} = \tilde{B}^{(m)}$ ($m \ne 0$) and $A^{(0)} = \tilde{B}^{(0)}/\sqrt{6}$ with integer $\tilde{B}^{(m)}$, cancels all $\sqrt{6}$ factors so that $6E$ and $12E_h$ are exact $144 \times 144$ integer matrices (checked $< 2^{50}$). Rigorous IEEE-754 matrix-multiplication bounds on $I - S_{\text{inv}} S$, $S_{\text{inv}}(6E)S$, and $S^T (6E^T) S_{\text{inv}}^T$ together with Gershgorin's theorem and Neumann-series eigenvector bounds certify a simple dominant eigenvalue $\lambda_1$ and $t_{\min} = \text{Fraction}(4.75594449\dots) \le \liminf_{L\to\infty,\, L\text{ even}} t_L$.

6. **Closing the gap bound.**
   Exact `Fraction` arithmetic verifies both $2 c_0 + C_0^{\text{cert}} + \nu t_{\min} > R^{\text{hi}}(b_{\text{cert}}, t_{\min}; \tilde{\phi})$ and $\nu t_{\min} \ge R^{\text{hi}}(b_{\text{cert}}, t_{\min}; \tilde{\phi})$ at $b_{\text{cert}} = 5339/12500$, contradicting $\Delta > b_{\text{cert}}$ via concavity of $\sqrt{t}$ for all large even $L$.

## Error Analysis

- **Cluster blocks (`run.py`):** Each symmetry block is assembled in exact `int64` over the 4-radical basis $\{1, \sqrt{2}, \sqrt{3}, \sqrt{6}\}$ (all entries $< 2^{50}$), eliminating accumulation error during construction. Shifted float64 Cholesky $L$ is certified by explicitly bounding the radical-evaluation error $E_{\text{build}}$, the Higham matmul error $\gamma_n \| |L||L|^T \|_\infty$ (computed in $O(n^2)$ via $|L|(|L|^T \mathbf{1})$), and the residual $\|M_s - L L^T\|_\infty$, giving total spectral perturbation $\delta_{\text{block}} < 5 \times 10^{-7}$.
- **MPS energy (`run.py`):** Complex matmuls are decomposed into four real matmuls with explicit Higham error matrices, Neumann-series inversion error $\eta / (1 - \eta)$, Gershgorin spectral separation, and Frobenius-norm numerator error, giving $t_{\min}$ accurate to $\sim 10^{-6}$.
- **Integrals and final check (`run.py`):** Pure `fractions.Fraction` arithmetic with Leibniz alternating-series enclosures for $\pi, \tilde{\phi}$, geometric-tail bounds for $\ln$, and integer `isqrt` bounds for $\sqrt{t_{\min}/6}$.

## Runtime

Measured single-threaded (`OMP_NUM_THREADS=1`): ~3.5 seconds, < 300 MB RAM.
