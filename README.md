# Sub-1M Counterexamples to Log-Concavity and Real-Rootedness of Matroid Z- and Kazhdan-Lusztig Polynomials

This repository verifies smaller rank-7 counterexamples to the log-concavity and real-rootedness of the matroid $Z$-polynomial $Z_M(t)$ (Proudfoot, Xu, and Young, 2018) and Kazhdan-Lusztig polynomial $P_M(t)$ (Elias, Proudfoot, and Wakefield, 2016) inside the affine packing family of Bérczi, Coron, Eur, and Li (BCEL, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135)) and its **Box-Deletion** subfamily $M_q(m) \setminus D_s$, building directly on Mingfei Guo's rank-7 truncation mechanism ([guoriyue/z123](https://github.com/guoriyue/z123), commit `0b23a1c9d4618df8af1f454e917ff4ac0b1e171f`, 26 November 2026).

1. **Pure-BCEL Affine Packing ($s = 0$):** Replacing the rank-4 Gabidulin building block $G_{4,27}$ ($14{,}920{,}471$ elements, $|E(T_7(G \oplus G))| = 29{,}840{,}942$) with BCEL's rank-4 affine packing matroids $M_q(\mathcal{S}_1,\dots,\mathcal{S}_m)$ ($q^4 + m$ elements) brings the non-log-concave $Z_M(t)$ ground-set size below one million elements (**$|E| = 782{,}270$**, a **38.15x reduction**), yields non-real-rooted $Z_M(t)$ at **$|E| = 29{,}472$** and non-real-rooted $P_M(t)$ at **$|E| = 43{,}435$**, and gives an infinite non-log-concave family for all prime powers $q \ge 27$.
2. **Box-Deletion Theorem ($D_s \subseteq A^4 \subseteq \mathrm{AG}(4, q)$, $|A| = q - 2$, $s \le (q-2)^4$):** Deleting $s$ points from an inner $(q-2)^4$ Cartesian box leaves at least $2$ points on every affine line and at least $2q > 4$ points (full rank $3$) on every affine plane, shifting all seven flag Whitney numbers linearly in $s$ with zero flat collapses. This reduces the non-log-concave $Z_M(t)$ record by a further $2{,}120$ elements to **$|E| = 780{,}150$** (**38.25x smaller** than Guo), non-real-rooted $Z_M(t)$ to **$|E| = 26{,}440$** (**1,128.6x smaller** than Guo), and non-log-concave $P_M(t)$ to **$|E| = 664{,}034$**.

## Verified Instances

All inequalities below are certified in exact arbitrary-precision signed integers in `verify_zpoly.py` and in pure-kernel Lean 4 (`ZPolyRecordSub1M.lean` and `KLNonRealAndLC.lean` using `decide`, zero `sorry`, zero `native_decide`, zero axioms on all finite witness theorems).

### 1. Non-Log-Concave Matroid $Z$-Polynomial ($z_2^2 < z_1 z_3$)

| Construction | Ground-set size $\|E\|$ | Reduction vs Guo | $z_2^2 / (z_1 z_3)$ | Notes |
|---|---:|---:|---:|---|
| Guo baseline $T_7(G_{4,27} \oplus G_{4,27})$ | `29,840,942` | `1.00x` | `0.89615107` | Reference (`guoriyue/z123` `0b23a1c`) |
| **$T_7(M^{\mathrm{pk}}_{27} \oplus M^{\mathrm{pk}}_{27})$** ($m=757$) | **`1,064,396`** | **`28.04x`** | **`0.91410865`** | Full Denniston packing; base of $q \ge 27$ infinite family |
| **$T_7(M^{\mathrm{pk}}_{25} \oplus M^{\mathrm{pk}}_{27})$** ($651, 757$) | **`923,474`** | **`32.31x`** | **`0.97560783`** | Asymmetric mixed-$q$ full Denniston packing |
| **$T_7(M_{25}(537) \oplus M_{25}(537))$** | **`782,324`** | **`38.14x`** | **`0.99669628`** | Deepest margin in the $q = 25$ window $m \in [510, 565]$ |
| **$T_7(M_{25}(510) \oplus M_{25}(510))$** | **`782,270`** | **`38.15x`** | **`0.99989083`** | **Exact minimum $\|E\|$ in the pure-BCEL ($s=0$) family** |
| **$T_7((M_{25}(537) \setminus D_{1087})^2)$** | **`780,150`** | **`38.25x`** | **`0.99999981`** | **Box-Deletion record ($-2{,}120$ vs pure-BCEL; $1087 \le 23^4$)** |

### 2. Non-Real-Rooted $Z_M(t)$, Non-Real-Rooted $P_M(t)$, and Non-Log-Concave $P_M(t)$ (`KLNonRealAndLC.lean`)

Because $Z_M(t)$ of a rank-7 matroid is palindromic of degree $7$, it factors identically over $\mathbb{Z}[t, t^{-1}]$ as $Z_M(t) = (1+t) t^3 R(t + t^{-1})$ for a depressed cubic $R(u) = u^3 + r_2 u^2 + r_1 u + r_0$ (`palindromic_cubic_factorization` in `KLNonRealAndLC.lean`). Whenever the cubic discriminant $\Delta(R) < 0$, $R(u)$ has two non-real complex conjugate roots $u \notin \mathbb{R}$, forcing non-real roots of $Z_M(t)$.

| Property Violated | Construction | Ground-set size $\|E\|$ | Reduction vs Guo | Exact Certificate / Ratio |
|---|---|---:|---:|---|
| **Non-real-rooted $Z_M(t)$ (Box-Deletion)** | **$T_7((M_{11}(133) \setminus D_{1554})^2)$** | **`26,440`** | **`1,128.63x`** | $\Delta(R) = -1.9370 \times 10^{65} < 0$ ($1554 \le 9^4$) |
| **Non-real-rooted $Z_M(t)$ (Pure-BCEL)** | **$T_7(M_{11}(95) \oplus M_{11}(95))$** | **`29,472`** | **`1,012.52x`** | $\Delta(R) < 0$ ($s = 0$, $95 \le 133$) |
| **Non-real-rooted $P_M(t)$ (Pure-BCEL)** | **$T_7(M_{11}(98) \oplus M_{13}(135))$** | **`43,435`** | **`687.03x`** | $\Delta(P) < 0$ ($s = 0$, $98 \le 133$, $135 \le 183$) |
| **Non-log-concave $P_M(t)$ (Box-Deletion)** | **$T_7(M_{23}(472) \oplus (M_{25}(562) \setminus D_{7466}))$** | **`664,034`** | **`44.94x`** | $p_2^2 / (p_1 p_3) = 0.99999917 < 1$ ($7466 \le 23^4$) |
| **Non-log-concave $P_M(t)$ (Pure-BCEL)** | **$T_7(M_{23}(428) \oplus M_{25}(502))$** | **`671,396`** | **`44.45x`** | $p_2^2 / (p_1 p_3) = 0.99998416 < 1$ ($s = 0$) |

### Scope of the Minimality Claims
Exhaustive exact-integer scanning establishes that $|E| = 782{,}270$ is the exact minimum ground-set size among pure-BCEL ($s=0$) rank-7 two-summand truncations $T_7(M_{q_1}(m_1) \oplus M_{q_2}(m_2))$ with $q_1, q_2 \in \{23, 25, 27\}$, and $|E| = 780{,}150$ is the smallest ground-set size in the searched Box-Deletion family $T_7((M_q(m) \setminus D_s)^2)$. Global minimality across all matroids outside the searched families remains open.

### Infinite Family for All Prime Powers $q \ge 27$
Setting $m = q^2 + q + 1$ (full Denniston packing) and substituting $q = 27 + k$, the scaled exact integer polynomial $1296 \cdot (z_1 z_3 - z_2^2)$ has degree $34$ in $k$ with **all 35 coefficients strictly positive** (leading term $324 k^{34}$). Consequently, $T_7(M^{\mathrm{pk}}_q \oplus M^{\mathrm{pk}}_q)$ on $2(q^4 + q^2 + q + 1)$ elements has a non-log-concave $Z$-polynomial for every prime power $q \ge 27$.

## Ten-Second Reproduction

Python (standard library only — runs all five verification stages F1–F5):

```bash
python3 verify_zpoly.py
```

Stages checked by `verify_zpoly.py`:
- **F1:** $U_{7,8} = T_7(B_4 \oplus B_4) \Rightarrow (28, 196, 490)$ regression test (explicitly reproducing the naive truncating-`Nat` bug that returns `840`), signed vs subtraction-free formula equivalence, Mingfei Guo `0b23a1c` baseline reproduction, and BCEL $M_{97}$ lattice zeta-polynomial 18-digit exact cross-check.
- **F2:** Explicit construction of all 35 lines, 56 spreads, and a 7-spread packing of $\mathrm{PG}(3, 2)$; brute-force hyperplane-axiom check and direct flag enumeration of all seven flag Whitney numbers for $M_2(m)$ across all $m = 0, 1, \dots, 7$.
- **F3:** Direct Elias–Proudfoot–Wakefield Kazhdan–Lusztig recursion on the flat posets of non-uniform asymmetric rank-7 matroids $T_7(M_2(1) \oplus B_4)$, $T_7(B_4 \oplus M_2(1))$, and $T_7(M_2(1) \oplus (U_{2,3} \oplus U_{2,4}))$, confirming bit-exact agreement on $(z_1, z_2, z_3)$ with zero reliance on the flag formula.
- **F4:** Exact verification of all four pure-BCEL published witnesses, exhaustive minimality scan for $q \in \{23, 25, 27\}$, and positivity of all 35 coefficients of $1296(z_1 z_3 - z_2^2)$ in $k = q - 27$.
- **F5:** Brute-force verification of the Box-Deletion theorem on $M_4(1) \setminus \{0,1\}^4$ ($s = 16 = (4-2)^4$) across all $5{,}440$ lines (min $2$ survivors) and $5{,}712$ planes (min $12$ survivors) matching all $7$ flag counts `(241, 5680, 5712, 20880, 85952, 118320, 436560)`, plus exact verification of all six Box-Deletion and pure-BCEL records in `KLNonRealAndLC.lean` (`|E| = 780,150`, `26,440`, `29,472`, `43,435`, `664,034`, `671,396`).

Lean 4 (pure stdlib `Init` kernel, zero external dependencies):

```bash
lean ZPolyRecordSub1M.lean
lean KLNonRealAndLC.lean
```

**Scope of the Lean 4 files:** `ZPolyRecordSub1M.lean` and `KLNonRealAndLC.lean` formally certify the signed-integer arithmetic from the seven flag Whitney numbers of $M_q(m)$ and $M_q(m) \setminus D_s$ to the exact non-log-concavity ($z_2^2 < z_1 z_3$, $p_2^2 < p_1 p_3$) and non-real-rootedness ($\Delta < 0$) inequalities via kernel `decide` (zero `native_decide`, zero `bv_decide`, zero `sorry`, and **zero axioms** on all 10 finite witness & regression theorems in `KLNonRealAndLC.lean`), plus the universal palindromic cubic factorization $Z(t) = (1+t)t^3 R(t+t^{-1})$ over $\mathbb{Z}$. The Denniston (1972) packing theorem in $\mathrm{PG}(3, q)$, the BCEL / Box-Deletion flat-lattice characterizations, and the EPW recurrence are documented in [`NOTE.md`](NOTE.md) and checked empirically in stages F2, F3, and F5 of `verify_zpoly.py`.

## References

- K. Bérczi, T. Coron, C. Eur, and S. Li, *Flag complexities of affine packing matroids*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).
- M. Guo, *Counterexample to the log-concavity of the Z-polynomial of a matroid*, [github.com/guoriyue/z123](https://github.com/guoriyue/z123), commit `0b23a1c9d4618df8af1f454e917ff4ac0b1e171f` (26 November 2026).
- R. H. F. Denniston, *Some packings of projective spaces*, Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Nat. (8) **52** (1972), 36–40; *Cyclic packings of the projective space of order 8*, Rend. Mat. (6) **6** (1973), 339–345.
- A. Beutelspacher, *On parallelisms in finite projective spaces*, Geom. Dedicata **3** (1974), 35–40.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan-Lusztig polynomial of a matroid*, Adv. Math. **299** (2016), 36–70.
- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25** (2018), P1.26.

## License

MIT License (see [LICENSE](LICENSE)).
