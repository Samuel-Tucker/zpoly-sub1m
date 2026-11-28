# Mathematical Note: Sub-1M Rank-7 Counterexamples to Z-Polynomial Log-Concavity

## 1. Setup and Construction

Let $q$ be a prime power, $V = \mathbb{F}_q^4$, and let $\mathcal{S}_1, \dots, \mathcal{S}_m$ be $m$ pairwise line-disjoint spreads of $\mathrm{PG}(3, q)$ (the hyperplane at infinity of $\mathrm{AG}(4, q)$). Since $\mathrm{PG}(3, q)$ has $(q^2+1)(q^2+q+1)$ lines and each spread partitions the points of $\mathrm{PG}(3, q)$ into $q^2+1$ disjoint lines, a full packing (parallelism) consists of $q^2 + q + 1$ pairwise disjoint spreads. By Denniston (1972, 1973) and Beutelspacher (1974), a packing of $\mathrm{PG}(3, q)$ exists for every prime power $q \ge 2$ (in particular, $651$ spreads for $q = 25 = 5^2$ and $757$ spreads for $q = 27 = 3^3$). Any subset of $m \le q^2 + q + 1$ spreads from a packing is pairwise disjoint.

Following Bérczi, Coron, Eur, and Li (arXiv:2610.17135, Proposition `prop:flats-Mq`), let $X = \{p_1, \dots, p_m\}$ be $m$ auxiliary points and $E = V \sqcup X$ ($|E| = q^4 + m$). The simple rank-4 matroid $M_q(\mathcal{S}_1, \dots, \mathcal{S}_m)$ has proper nonempty flats:
- **Rank 1:** the $q^4 + m$ singletons of $E$.
- **Rank 2:** the $N_2 = q^3(q^3+q^2+q+1)$ affine lines of $\mathrm{AG}(4, q)$, the $q^4 m$ pairs $\{x, p_i\}$, and the $\binom{m}{2}$ pairs $\{p_i, p_j\}$.
- **Rank 3 (hyperplanes):** the $N_3 = q^2(q^2+1)(q^2+q+1)$ affine planes of $\mathrm{AG}(4, q)$ (where a plane $P$ absorbs $p_i$ if and only if its direction line at infinity lies in $\mathcal{S}_i$), the $q^4 \binom{m}{2}$ triples $\{x, p_i, p_j\}$, and the $\binom{m}{3}$ triples $\{p_i, p_j, p_k\}$.

Because each spread $\mathcal{S}_i$ covers every point at infinity exactly once, every affine line $L$ lies in a unique affine plane whose direction belongs to $\mathcal{S}_i$; hence $\mathrm{cl}(L \cup \{p_i\})$ is that absorbed affine plane and no unabsorbed rank-3 flats of the form $L \cup \{p_i\}$ arise (unlike the rank-metric Gabidulin family). Disjointness of the spreads guarantees that no affine plane absorbs two distinct auxiliary points, keeping $\{x, p_i, p_j\}$ closed. Nothing in this characterization depends on $m$ being maximal.

By BCEL Corollary `cor:flag-Mq`, the seven flag Whitney numbers of $M_q(\mathcal{S}_1, \dots, \mathcal{S}_m)$ depend only on $q$ and $m$:
$$\begin{aligned}
W_1 &= N_1 + m, \\
W_2 &= N_2 + N_1 m + \binom{m}{2}, \\
W_3 &= N_3 + N_1 \binom{m}{2} + \binom{m}{3}, \\
\alpha(1,2) &= q N_2 + 2 N_1 m + 2 \binom{m}{2}, \\
\alpha(1,3) &= q^2 N_3 + m q^2(q^2+1) + 3 N_1 \binom{m}{2} + 3 \binom{m}{3}, \\
\alpha(2,3) &= (q^2+q) N_3 + m q^4(q^2+1) + 3 N_1 \binom{m}{2} + 3 \binom{m}{3}, \\
\alpha(1,2,3) &= q(q^2+q) N_3 + 2 m q^4(q^2+1) + 6 N_1 \binom{m}{2} + 6 \binom{m}{3}.
\end{aligned}$$

## 2. Rank-7 Truncation and $Z$-Polynomial Coefficients

For any two loopless rank-4 matroids $M_1, M_2$, let $M = T_7(M_1 \oplus M_2)$ be the rank-7 truncation of their direct sum (the mechanism used by Mingfei Guo in `guoriyue/z123` for $G_{4,27}$). The flats of $M$ of rank $\le 6$ coincide with those of $M_1 \oplus M_2$, so for any rank subset $S = \{s_1 < \dots < s_k\} \subseteq \{1,\dots,6\}$,
$$\alpha_M(S) = \sum_{\substack{0 \le i_1 \le \dots \le i_k \le 4 \\ 0 \le s_1-i_1 \le \dots \le s_k-i_k \le 4}} \alpha_{M_1}(\{i_j\} \cap \{1,2,3\}) \cdot \alpha_{M_2}(\{s_j - i_j\} \cap \{1,2,3\}).$$

By palindromicity of the $Z$-polynomial $Z_M(t) = \sum_{F \in \mathcal{L}(M)} t^{\mathrm{rk}(F)} P_{M/F}(t)$ and the degree bound $\deg P_N < \frac{1}{2} \mathrm{rk}(N)$ for $\mathrm{rk}(N) \ge 1$, the first three nontrivial coefficients $z_k = [t^{7-k}] Z_M(t)$ depend only on contractions of rank $\le 5$:
$$\begin{aligned}
z_1 &= \alpha_M(6), \\
z_2 &= \alpha_M(5) + \alpha_M(4,6) - \alpha_M(4,5), \\
z_3 &= \alpha_M(4) + \alpha_M(3,6) - \alpha_M(3,4) + \alpha_M(2,5) - \alpha_M(2,4) \\
    &\quad + \alpha_M(2,4,6) - \alpha_M(2,4,5) - \alpha_M(2,3,6) + \alpha_M(2,3,4).
\end{aligned}$$

Expanding in the seven flag numbers $(n, L, P, a, b, c, d)$ of $M_1$ and $(n', L', P', a', b', c', d')$ of $M_2$ gives the subtraction-free form (up to a single final difference $z_3 = P_3 - N_3$) used in `ZPolyRecordSub1M.lean` and cross-checked in `verify_zpoly.py`.

## 3. Exact Results and Verification

1. **Sub-1M minimum in the searched family:** At $q = 25$ with $m = 510 \le 651$, $M = T_7(M_{25}(510) \oplus M_{25}(510))$ has $|E| = 2(25^4 + 510) = 782{,}270$ elements and violates log-concavity at index 2:
   - $z_1 = 2{,}598{,}741{,}624{,}705{,}805{,}046{,}115$
   - $z_2 = 227{,}161{,}616{,}895{,}494{,}183{,}278{,}295$
   - $z_3 = 19{,}858{,}856{,}526{,}380{,}018{,}985{,}700{,}772$
   - $z_2^2 - z_1 z_3 = -5{,}633{,}915{,}117{,}621{,}256{,}661{,}554{,}904{,}625{,}581{,}209{,}355{,}833{,}980 < 0$ ($z_2^2 / (z_1 z_3) \approx 0.99989083$).
2. **Robust full-packing and deepest-$q{=}25$ companions:** $m = 537$ at $q = 25$ ($|E| = 782{,}324$) gives ratio $0.99669628$; full Denniston packing at $q = 27$ ($|E| = 1{,}064{,}396$, $m = 757$) needs no sub-packing choice and gives ratio $0.91410865$; mixed full packing $T_7(M^{\mathrm{pk}}_{25} \oplus M^{\mathrm{pk}}_{27})$ ($|E| = 923{,}474$) gives ratio $0.97560783$.
3. **Infinite family for all prime powers $q \ge 27$:** Substituting $m = q^2 + q + 1$ and $q = 27 + k$ into $1296(z_1 z_3 - z_2^2)$ yields a degree-34 polynomial in $k$ with all 35 integer coefficients strictly positive (verified in `verify_zpoly.py`).
4. **Independent verification:** `verify_zpoly.py` independently verifies (i) the $U_{7,8}$ regression $(28, 196, 490)$ and the truncating-`Nat` bug (`840`), (ii) Mingfei Guo's $G_{4,27}$ baseline, (iii) BCEL's $M_{97}$ lattice zeta-polynomial values at $t = 2, 3, 4$, (iv) brute-force hyperplane axioms and all seven flag numbers of $M_2(m)$ for $m = 0, \dots, 7$, (v) direct Elias–Proudfoot–Wakefield Kazhdan–Lusztig recursion on non-uniform asymmetric rank-7 matroids $T_7(M_2(1) \oplus B_4)$, $T_7(B_4 \oplus M_2(1))$, and $T_7(M_2(1) \oplus (U_{2,3} \oplus U_{2,4}))$, and (vi) exhaustive minimality scanning over $q \in \{23, 25, 27\}$.

## 4. The Box-Deletion Theorem ($|E| = 780{,}150$ and $|E| = 26{,}440$)

Let $q \ge 4$ be a prime power, pick any subset $A \subset \mathbb{F}_q$ of cardinality $|A| = q - 2$, and choose any subset $D_s \subseteq A^4 \subset \mathrm{AG}(4, q)$ of size $0 \le s \le (q-2)^4$. Consider the deletion matroid $M_q(\mathcal{S}_1, \dots, \mathcal{S}_m) \setminus D_s$ on $q^4 + m - s$ elements:

1. **Every affine line survives with $\ge 2$ points:** Any affine line $L(p, v) = \{p + t v : t \in \mathbb{F}_q\}$ has a nonzero direction $v = (v_1, v_2, v_3, v_4) \neq 0$. Choose an index $i$ with $v_i \neq 0$; as $t$ varies over $\mathbb{F}_q$, the $i$-th coordinate $p_i + t v_i$ takes every value in $\mathbb{F}_q$ exactly once, so it hits $\mathbb{F}_q \setminus A$ in exactly $2$ values of $t$. Thus $|L \setminus A^4| \ge 2$, and therefore $|L \setminus D_s| \ge 2$ for every affine line $L$.
2. **Every affine plane survives with full rank $3$ ($\ge 2q > 4$ points):** Any affine 2-plane $P$ contains $q$ parallel translates of an affine line $L$, each retaining at least $2$ points outside $A^4$, so $|P \setminus D_s| \ge 2q \ge 8 > 4$ and those points cannot be collinear (since every line has at most $q < 2q$ points).
3. **Exact linear flag shift:** Because no affine line collapses to rank $\le 1$ and no affine plane collapses to rank $\le 2$, the only flats lost by deleting $D_s$ are the $s$ deleted singletons, the $s m$ auxiliary pairs $\{x, p_i\}$ ($x \in D_s$), and the $s \binom{m}{2}$ auxiliary triples $\{x, p_i, p_j\}$ ($x \in D_s$). By linearity of expectation over the $s$ deleted points in $\mathrm{AG}(4, q)$ (each lying on $(q+1)(q^2+1)$ affine lines and $(q^2+1)(q^2+q+1)$ affine planes, and on $m(q^2+1)$ spread-absorbed planes), all seven flag Whitney numbers shift linearly in $s$:
   $$\begin{aligned}
   W_1(s) &= W_1(0) - s, \\
   W_2(s) &= W_2(0) - s m, \\
   W_3(s) &= W_3(0) - s \binom{m}{2}, \\
   \alpha_{1,2}(s) &= \alpha_{1,2}(0) - s\big((q+1)(q^2+1) + 2m\big), \\
   \alpha_{1,3}(s) &= \alpha_{1,3}(0) - s\big((q^2+1)(q^2+q+1) + 3\binom{m}{2}\big), \\
   \alpha_{2,3}(s) &= \alpha_{2,3}(0) - s\big(m(q^2+1) + 3\binom{m}{2}\big), \\
   \alpha_{1,2,3}(s) &= \alpha_{1,2,3}(0) - s\big((q+1)(q^2+1)(q^2+q+1) + 2m(q^2+1) + 6\binom{m}{2}\big).
   \end{aligned}$$

Stage F5 of `verify_zpoly.py` brute-forces $M_4(1) \setminus \{0,1\}^4$ at the maximal box size $s = 16 = (4-2)^4$ across all $5{,}440$ lines and $5{,}712$ planes, confirming zero flat collapses and bit-exact agreement on all seven flag numbers $(241, 5680, 5712, 20880, 85952, 118320, 436560)$, and `KLNonRealAndLC.lean` certifies the resulting counterexamples at $|E| = 780{,}150$ ($T_7((M_{25}(537) \setminus D_{1087})^2)$, non-log-concave $Z_M(t)$), $|E| = 26{,}440$ ($T_7((M_{11}(133) \setminus D_{1554})^2)$, non-real-rooted $Z_M(t)$), and $|E| = 664{,}034$ ($T_7(M_{23}(472) \oplus (M_{25}(562) \setminus D_{7466}))$, non-log-concave $P_M(t)$) with zero axioms.
