# Certified Bounds for the Monomer–Dimer Entropy of the Honeycomb Lattice

## Result

We prove the rigorous enclosure
$$
0.58170036637956955875 \le h_{\mathrm{hc}} \le 0.58170036637956956598,
$$
an interval of width $7.23 \times 10^{-18}$. This tightens the previously best published rigorous enclosure $[0.58170036482,\; 0.58170036794]$ (width $3.12 \times 10^{-9}$, Abért–Csikvári–Hubai 2015, arXiv:1405.6740) by more than eight orders of magnitude, and rigorously confirms and extends the 15-digit tensor-network estimate $0.581700366379569$ of Li–Liu–Wang (2026, arXiv:2609.07899).

---

## Mathematical Proof

Let $H(m, n)$ be the brick-wall honeycomb graph on $\{1, \dots, m\} \times \{1, \dots, n\}$ with horizontal edges $(i, j)\text{--}(i, j+1)$ ($1 \le j < n$) and vertical edges $(i, j)\text{--}(i+1, j)$ ($1 \le i < m$, $i + j$ even), let $M(m, n)$ be its number of matchings, and let $h_{\mathrm{hc}} = \lim_{m,n\to\infty} \frac{\ln M(m, n)}{mn}$.

### 1. Periodic Tori and Exact Transfer Matrices

For integers $k \ge 1$ and $M \ge 2$, define two 3-regular periodic honeycomb tori on $4kM$ vertices:

1. **Rectangular brick-wall torus $T_{\mathrm{rect}}(2k, 2M)$**: vertex set $\mathbb{Z}_{2k} \times \mathbb{Z}_{2M}$, horizontal edges $(i, j)\text{--}(i, j+1 \bmod 2M)$, and vertical edges $(i, j)\text{--}(i+1 \bmod 2k, j)$ whenever $i + j$ is even. Let $Z_{\mathrm{rect}}(2k, 2M)$ denote its number of matchings.
2. **Parallelogram torus $P(2k, M)$**: vertex set $\{A(u, v), B(u, v) : (u, v) \in \mathbb{Z}_{2k} \times \mathbb{Z}_M\}$, with edges $A(u,v)\text{--}B(u,v)$, $A(u,v)\text{--}B(u, v-1 \bmod M)$, and $A(u,v)\text{--}B(u-1 \bmod 2k, v)$. Let $Z_{\mathrm{para}}(2k, M)$ denote its number of matchings.

#### Vertical transfer matrix (PSD)
Cutting $T_{\mathrm{rect}}(2k, 2M)$ horizontally between consecutive rows crosses $M$ vertical edges (at even columns $2v$ between rows $2r$ and $2r+1$, and at odd columns $2v+1$ between rows $2r+1$ and $2r+2 \bmod 2k$). Let $B_M$ be the $2^M \times 2^M$ matrix where $B_M(x, y)$ counts matchings of the cycle $C_{2M}$ after removing vertices $\{2v : x_v = 1\} \cup \{2v+1 : y_v = 1\}$. Even rows have transfer matrix $B_M^T$ and odd rows have transfer matrix $B_M$, hence
$$
Z_{\mathrm{rect}}(2k, 2M) = \operatorname{Tr}\!\left((B_M B_M^T)^k\right) = \operatorname{Tr}(T_M^k), \qquad T_M := B_M B_M^T \succeq 0.
$$
Because $B_M$ is real, $T_M$ is symmetric positive semidefinite with eigenvalues $\lambda_1(T_M) \ge \lambda_2(T_M) \ge \dots \ge \lambda_{2^M}(T_M) \ge 0$.

#### Parallelogram transfer matrix and trace identity
Cutting $P(2k, M)$ across the $M$ edges $A(u,v)\text{--}B(u-1, v)$ between layers $u-1$ and $u$, each layer $u$ is a $2M$-cycle $B(u,0)\text{--}A(u,1)\text{--}B(u,1)\text{--}\cdots\text{--}B(u,M-1)\text{--}A(u,0)\text{--}B(u,0)$ with $B(u,v)$ at position $2v$ and $A(u,v)$ at position $(2v-1) \bmod 2M$. Thus its $2^M \times 2^M$ transfer matrix $C_M$ satisfies $Z_{\mathrm{para}}(2k, M) = \operatorname{Tr}(C_M^{2k})$ and $C_M = S^T B_M^T$, where $S$ is the cyclic 1-bit shift permutation matrix on $\{0, 1\}^M$. Since $S$ is orthogonal,
$$
C_M C_M^T = S^T B_M^T B_M S \implies \operatorname{Tr}\!\left((C_M C_M^T)^k\right) = \operatorname{Tr}\!\left((B_M B_M^T)^k\right) = Z_{\mathrm{rect}}(2k, 2M).
$$

#### Horizontal transfer matrix (strictly positive)
Slicing $T_{\mathrm{rect}}(2k, 2M)$ vertically across the $2k$ horizontal edges between columns $j-1$ and $j$, an even column $j = 2c$ consists of $k$ independent vertical edge pairs $\{(2r, 2c), (2r+1, 2c)\}$, giving transfer matrix $A_0 = K^{\otimes k}$ where
$$
K = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix}
$$
in the basis $\{00, 01, 10, 11\}$. An odd column is shifted by one row: $A_1 = P A_0 P^T$, where $P$ is the cyclic 1-bit shift on $\{0,1\}^{2k}$. Therefore, setting $M_{2k} := A_0 A_1$,
$$
Z_{\mathrm{rect}}(2k, 2M) = \operatorname{Tr}\!\left(M_{2k}^M\right).
$$
Since $K(00, s) \ge 1$ and $K(s, 00) \ge 1$ for every $s \in \{0,1\}^2$, we have $A_0(x, 0) \ge 1$ and $A_1(0, y) \ge 1$ for all $x, y \in \{0,1\}^{2k}$, so every entry of $M_{2k} = A_0 A_1$ satisfies $(M_{2k})_{x,y} \ge A_0(x, 0) A_1(0, y) \ge 1$. By the Perron–Frobenius theorem, $M_{2k}$ has a unique simple dominant eigenvalue $\rho_k := \rho(M_{2k}) > 0$, and
$$
\lim_{M \to \infty} \frac{\ln Z_{\mathrm{rect}}(2k, 2M)}{M} = \ln \rho_k.
$$

---

### 2. Theorem 1 (Rigorous Lower Bound)

For any integers $1 \le a < b$ and $M \ge 2$, because the eigenvalues $\lambda_r$ of $T_M = B_M B_M^T$ satisfy $0 \le \lambda_r \le \lambda_1(T_M)$,
$$
Z_{\mathrm{rect}}(2b, 2M) = \sum_{r=1}^{2^M} \lambda_r^b \le \lambda_1(T_M)^{b-a} \sum_{r=1}^{2^M} \lambda_r^a = \lambda_1(T_M)^{b-a} Z_{\mathrm{rect}}(2a, 2M),
$$
so
$$
\frac{\ln Z_{\mathrm{rect}}(2b, 2M) - \ln Z_{\mathrm{rect}}(2a, 2M)}{4M(b-a)} \le \frac{\ln \lambda_1(T_M)}{4M}.
$$
Meanwhile, deleting the $2k + M$ wrap-around edges from $T_{\mathrm{rect}}(2k, 2M)$ yields $H(2k, 2M)$. Removing a single edge reduces the number of matchings by at most a factor of $2$, so for all $k \ge 1$,
$$
\lambda_1(T_M)^k \le Z_{\mathrm{rect}}(2k, 2M) \le 2^{2k+M} M(2k, 2M).
$$
Furthermore, because both $2k$ and $2M$ are even, $H(2kp, 2Mq)$ contains $pq$ vertex-disjoint isomorphic copies of $H(2k, 2M)$ as a spanning subgraph, giving $M(2k, 2M)^{pq} \le M(2kp, 2Mq)$ and hence $\frac{\ln M(2k, 2M)}{4kM} \le h_{\mathrm{hc}}$. Taking $\frac{1}{4kM}\ln(\cdot)$ above and letting $k \to \infty$ yields $\frac{\ln \lambda_1(T_M)}{4M} \le \frac{\ln 2}{2M} + h_{\mathrm{hc}}$. Finally, letting $M \to \infty$ gives
$$
\frac{\ln \rho_b - \ln \rho_a}{4(b - a)} \le h_{\mathrm{hc}}.
$$

---

### 3. Theorem 2 (Rigorous Upper Bound)

Fix $k_0 \ge 1$. For every $k \ge k_0$ and $M > k$, by Weyl's inequality (Horn & Johnson, *Topics in Matrix Analysis*, Cor. 3.3.14), the eigenvalues $\mu_r$ and singular values $\sigma_r$ of $C_M$ satisfy
$$
Z_{\mathrm{para}}(2k, M) = \operatorname{Tr}(C_M^{2k}) \le \sum_{r=1}^{2^M} |\mu_r|^{2k} \le \sum_{r=1}^{2^M} \sigma_r^{2k} = \operatorname{Tr}\!\left((C_M C_M^T)^k\right).
$$
Since the eigenvalues $\lambda_r = \sigma_r^2 \ge 0$ of $C_M C_M^T$ are nonnegative and $k \ge k_0$, the elementary $\ell_p$-norm monotonicity $(\sum_r \lambda_r^k)^{1/k} \le (\sum_r \lambda_r^{k_0})^{1/k_0}$ gives
$$
Z_{\mathrm{para}}(2k, M) \le \left(\operatorname{Tr}\!\left((C_M C_M^T)^{k_0}\right)\right)^{k/k_0} = Z_{\mathrm{rect}}(2k_0, 2M)^{k/k_0}.
$$
Next, embed $H(2k, 2(M-k))$ into $P(2k, M)$ via the explicit map $\psi(i, j) = A((-i)\bmod 2k,\; \lfloor (i+j)/2 \rfloor \bmod M)$ when $i+j$ is even, and $B((-i)\bmod 2k,\; \lfloor (i+j)/2 \rfloor \bmod M)$ when $i+j$ is odd. Since $1 \le i \le 2k$, $(-i) \bmod 2k$ uniquely determines $i$; for fixed $i$ and parity of $i+j$, as $j$ runs over $\{1, \dots, 2(M-k)\}$, $\lfloor (i+j)/2 \rfloor$ takes $M-k < M$ consecutive integer values, so its residue modulo $M$ uniquely determines $j$. Direct substitution confirms every edge of $H(2k, 2(M-k))$ maps to an edge of $P(2k, M)$. Hence $M(2k, 2(M-k)) \le Z_{\mathrm{para}}(2k, M)$, giving
$$
\frac{M - k}{M} \cdot \frac{\ln M(2k, 2(M - k))}{4k(M - k)} \le \frac{\ln Z_{\mathrm{rect}}(2k_0, 2M)}{4 k_0 M}.
$$
Setting $M = k^2$ and letting $k \to \infty$ (with $k_0$ fixed), the left-hand side converges to $h_{\mathrm{hc}}$ while the right-hand side converges to $\frac{\ln \rho_{k_0}}{4 k_0}$, proving
$$
h_{\mathrm{hc}} \le \frac{\ln \rho_{k_0}}{4 k_0}.
$$

---

## Numerical Certification and Error Analysis

`run.py` applies Theorems 1 and 2 at $a = 9$, $b = k_0 = 10$ ($2k = 18$ and $20$ rows; state spaces of size $4^9 = 262{,}144$ and $4^{10} = 1{,}048{,}576$).

1. **Zero floating-point trust in the certificate**: `float64` power iteration is used solely to warm-start a strictly positive integer vector $v \in \mathbb{Z}_{>0}^{4^k}$, refined by exact integer power iterations. The final certificate verifies in **exact multi-limb integer arithmetic** (base $B = 2^{25}$, stored in `int64` NumPy arrays) that:
   - every component of $v$ is strictly positive ($v_x \ge 1$);
   - $w = M_{2k} v$ is computed without overflow (each butterfly stage of $A_0 = K^{\otimes k}$ multiplies limb entries $< 2^{25}$ by at most $5$, so after $k \le 10$ stages every intermediate value is $< 2^{25} \cdot 5^{10} < 2^{49} \ll 2^{63}$, explicitly asserted);
   - with $Q = 2^{75}$, exact integers $p_{\mathrm{lo}}, p_{\mathrm{hi}}$ satisfy $p_{\mathrm{lo}} v_x \le Q w_x \le p_{\mathrm{hi}} v_x$ for **all** $x \in \{0, \dots, 4^k - 1\}$ (checked by exact multi-limb multiplication and limb-by-limb lexicographic comparison; every partial sum is bounded below $2^{58} \ll 2^{63}$ and explicitly asserted).

   By the Collatz–Wielandt theorem for positive matrices, $\frac{p_{\mathrm{lo}}}{Q} \le \rho_k \le \frac{p_{\mathrm{hi}}}{Q}$.

2. **Exact rational logarithm bounds**: For any rational $x > 0$, `run.py` scales $x = 2^e y$ with $y \in [3/4, 3/2]$ (asserted exactly), evaluates $\ln y = 2 \sum_{j=0}^{27} \frac{t^{2j+1}}{2j+1} + R_{28}$ where $t = \frac{y-1}{y+1} \in [-1/7, 1/5]$, and bounds the remainder rigorously by $|R_{28}| \le \frac{2|t|^{57}}{57(1 - t^2)} < 10^{-39}$ in exact `fractions.Fraction` arithmetic. Likewise $\ln 2 = 2\ln(4/3) + \ln(9/8)$ is enclosed using the same verified series.

3. **Outward exact decimal rounding**: The final rational bounds $h_{\mathrm{lo}} = (\ln_{\mathrm{lo}}(\rho_{10}^{\mathrm{lo}}) - \ln_{\mathrm{hi}}(\rho_9^{\mathrm{hi}})) / 4$ and $h_{\mathrm{hi}} = \ln_{\mathrm{hi}}(\rho_{10}^{\mathrm{hi}}) / 40$ are rounded outward to 20 decimal places via exact integer floor/ceiling division, asserted with `Fraction(lo_str) <= h_lo < h_hi <= Fraction(hi_str)`.

4. **Built-in self-checks**: Before running the certification, `run.py` independently verifies the matching counts $M(1,2)=2$, $M(2,3)=18$, $M(2,5)=148$, $M(4,4)=2679$ from the problem statement and checks $\operatorname{Tr}((C_M C_M^T)^k) = \operatorname{Tr}(M_{2k}^M)$ for small $(k, M)$.

5. **Parameters and runtime**: `run.py` uses strip half-widths $k = 9, 10$ (`float_iters=70`, `exact_iters=10`, `target_bits=95`, `q_bits=75`, `terms=28` in the artanh series). It uses only the Python standard library and NumPy (no network access), peaks under 200 MB RAM, and completes in ~43 seconds on a single CPU core (well within the 10-minute / 2 GB sandbox limits).
