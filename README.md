# Sub-1M Counterexamples to Log-Concavity of Matroid Z-Polynomials

This repository verifies smaller rank-7 counterexamples to the log-concavity of the matroid $Z$-polynomial $Z_M(t)$ (Proudfoot, Xu, and Young, 2018) inside the affine packing family of Bérczi, Coron, Eur, and Li (BCEL, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135)), building directly on Mingfei Guo's rank-7 truncation mechanism ([guoriyue/z123](https://github.com/guoriyue/z123), commit `0b23a1c9d4618df8af1f454e917ff4ac0b1e171f`, 26 November 2026).

Replacing the rank-4 Gabidulin building block $G_{4,27}$ ($14{,}920{,}471$ elements, $|E(T_7(G \oplus G))| = 29{,}840{,}942$) with BCEL's rank-4 affine packing matroids $M_q(S_1,\dots,S_m)$ ($q^4 + m$ elements) brings the ground-set size below one million elements, with a **38.15× reduction** to **$|E| = 782{,}270$**, and yields an infinite family for all prime powers $q \ge 27$.

## Verified Instances

All inequalities below are certified in exact arbitrary-precision signed integers (both in `verify_zpoly.py` and in Lean 4 `ZPolyRecordSub1M.lean` using `decide`, zero `sorry`, zero `native_decide`).

| Construction | Ground-set size $\|E\|$ | Reduction vs Guo | $z_2^2 / (z_1 z_3)$ | Notes |
|---|---:|---:|---:|---|
| Guo baseline $T_7(G_{4,27} \oplus G_{4,27})$ | `29,840,942` | `1.00×` | `0.89615107` | Reference (`guoriyue/z123` `0b23a1c`) |
| **$T_7(M^{\mathrm{pk}}_{27} \oplus M^{\mathrm{pk}}_{27})$** ($m=757$) | **`1,064,396`** | **`28.04×`** | **`0.91410865`** | Full Denniston packing; base of $q \ge 27$ infinite family |
| **$T_7(M^{\mathrm{pk}}_{25} \oplus M^{\mathrm{pk}}_{27})$** ($651, 757$) | **`923,474`** | **`32.31×`** | **`0.97560783`** | Asymmetric mixed-$q$ full Denniston packing |
| **$T_7(M_{25}(537) \oplus M_{25}(537))$** | **`782,324`** | **`38.14×`** | **`0.99669628`** | Deepest margin in the $q = 25$ window $m \in [510, 565]$ |
| **$T_7(M_{25}(510) \oplus M_{25}(510))$** | **`782,270`** | **`38.15×`** | **`0.99989083`** | **Exact minimum $\|E\|$ in the searched BCEL affine family** |

### Scope of the Minimality Claim
Exhaustive exact-integer scanning in `verify_zpoly.py` establishes that **$|E| = 782{,}270$** is the exact minimum ground-set size among all rank-7 two-summand truncations $T_7(M_{q_1}(m_1) \oplus M_{q_2}(m_2))$ in the BCEL affine packing family with $q_1, q_2 \in \{23, 25, 27\}$ and all valid spread counts $0 \le m_i \le q_i^2 + q_i + 1$ (no violation occurs for $q_1 = 23$ paired with $q_2 \in \{23, 25, 27\}$, nor for $q_1 = q_2 = 25$ with $m_1 + m_2 < 1020$). We do not claim this is the global minimum across all matroids outside the searched family.

### Infinite Family for All Prime Powers $q \ge 27$
Setting $m = q^2 + q + 1$ (full Denniston packing) and substituting $q = 27 + k$, the scaled exact integer polynomial $1296 \cdot (z_1 z_3 - z_2^2)$ has degree $34$ in $k$ with **all 35 coefficients strictly positive** (leading term $324 k^{34}$). Consequently, $T_7(M^{\mathrm{pk}}_q \oplus M^{\mathrm{pk}}_q)$ on $2(q^4 + q^2 + q + 1)$ elements has a non-log-concave $Z$-polynomial for every prime power $q \ge 27$.

## Five-Second Reproduction

Python (standard library only — runs all four verification stages F1–F4):

```bash
python3 verify_zpoly.py
```

Stages checked by `verify_zpoly.py`:
- **F1:** $U_{7,8} = T_7(B_4 \oplus B_4) \Rightarrow (28, 196, 490)$ regression test (explicitly reproducing the naive truncating-`Nat` bug that returns `840`), signed vs subtraction-free formula equivalence, Mingfei Guo `0b23a1c` baseline reproduction, and BCEL $M_{97}$ lattice zeta-polynomial 18-digit exact cross-check.
- **F2:** Explicit construction of all 35 lines, 56 spreads, and a 7-spread packing of $\mathrm{PG}(3, 2)$; brute-force hyperplane-axiom check and direct flag enumeration of all seven flag Whitney numbers for $M_2(m)$ across all $m = 0, 1, \dots, 7$.
- **F3:** Direct Elias–Proudfoot–Wakefield Kazhdan–Lusztig recursion on the flat posets of non-uniform asymmetric rank-7 matroids $T_7(M_2(1) \oplus B_4)$, $T_7(B_4 \oplus M_2(1))$, and $T_7(M_2(1) \oplus (U_{2,3} \oplus U_{2,4}))$, confirming bit-exact agreement on $(z_1, z_2, z_3)$ with zero reliance on the flag formula.
- **F4:** Exact verification of all four published witnesses, exhaustive minimality scan for $q \in \{23, 25, 27\}$, and positivity of all 35 coefficients of $1296(z_1 z_3 - z_2^2)$ in $k = q - 27$.

Lean 4 (pure stdlib kernel, zero external dependencies):

```bash
lean ZPolyRecordSub1M.lean
```

**Scope of the Lean 4 file:** `ZPolyRecordSub1M.lean` formally certifies the signed-integer arithmetic from the seven flag Whitney numbers to `0 < z1 ∧ 0 < z2 ∧ 0 < z3 ∧ z2^2 < z1 * z3` via kernel `decide` (no `native_decide`, no `sorry`, no extra axioms). The existence of $\mathrm{PG}(3,q)$ packings (Denniston 1972, 1973; Beutelspacher 1974), the flat-lattice characterization (BCEL Prop. `prop:flats-Mq`), and the rank-7 Kazhdan–Lusztig flag formula are cited or verified separately in `NOTE.md` and `verify_zpoly.py`.

## Files
- [`verify_zpoly.py`](verify_zpoly.py): Self-contained Python 3 standard-library verifier (stages F1–F4).
- [`ZPolyRecordSub1M.lean`](ZPolyRecordSub1M.lean): Pure-kernel Lean 4 signed-integer arithmetic certificate.
- [`NOTE.md`](NOTE.md): Concise mathematical note with full citations and derivation.
- [`LICENSE`](LICENSE): MIT License.

## References
1. G. Bérczi, B. Coron, C. Eur, and S. Li, *Non-log-concavity of matroid invariants*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026), Proposition `prop:flats-Mq` and Corollary `cor:flag-Mq`.
2. M. Guo, *Rank-7 non-log-concave matroid $Z$-polynomial (`z123.py`)*, [github.com/guoriyue/z123](https://github.com/guoriyue/z123), commit `0b23a1c9d4618df8af1f454e917ff4ac0b1e171f` (26 November 2026).
3. R. H. F. Denniston, *Some packings of projective spaces*, Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Natur. (8) **52** (1972), 36–40; and *Packings of $\mathrm{PG}(3,q)$*, in *Finite Geometric Structures and their Applications (Bressanone, 1972)*, Edizioni Cremonese (1973), 193–199.
4. A. Beutelspacher, *On parallelisms in finite projective spaces*, Geometriae Dedicata **3** (1974), 35–40; see also J. W. P. Hirschfeld, *Finite Projective Spaces of Three Dimensions*, Oxford Mathematical Monographs (1985), Ch. 17.
5. N. Proudfoot, Y. Xu, and B. Young, *The $Z$-polynomial of a matroid*, Electron. J. Combin. **25** (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
