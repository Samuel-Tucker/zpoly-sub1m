/-
  ZPolyRecordSub1M.lean

  Pure-kernel Lean 4 (stdlib only, zero `sorry`, zero `native_decide`, zero
  custom axioms) signed-integer arithmetic certificate for non-log-concavity of
  rank-7 matroid Z-polynomials in the Berczi-Coron-Eur-Li (BCEL, arXiv:2610.17135)
  affine packing family T_7(M_{q_1}(m_1) ⊕ M_{q_2}(m_2)).

  Scope of formalization (stated explicitly):
  - This file formally certifies the exact signed-integer arithmetic from the
    seven flag Whitney numbers (Cor. `cor:flag-Mq`) through the rank-7 Z-polynomial
    flag expansion (`z1`, `z2`, `z3`) to the strict inequalities
      0 < z1 ∧ 0 < z2 ∧ 0 < z3 ∧ z2^2 < z1 * z3.
  - It does NOT formalize the existence of PG(3, q) spread packings (Denniston
    1972/1973; Beutelspacher 1974), the flat-lattice characterization
    (BCEL Prop. `prop:flats-Mq`, verified by brute-force enumeration at q = 2 in
    `verify_zpoly.py`), or the Proudfoot-Xu-Young / Elias-Proudfoot-Wakefield
    Kazhdan-Lusztig flag expansion (verified directly by EPW recursion in
    `verify_zpoly.py`).
-/

set_option maxRecDepth 200000

namespace ZPolySub1M

/-- Seven flag Whitney numbers of a simple loopless rank-4 matroid. -/
structure Seven where
  n : Int  -- W_1 (rank-1 flats / points)
  L : Int  -- W_2 (rank-2 flats / lines)
  P : Int  -- W_3 (rank-3 flats / planes)
  a : Int  -- alpha(1, 2)
  b : Int  -- alpha(1, 3)
  c : Int  -- alpha(2, 3)
  d : Int  -- alpha(1, 2, 3)

def c2 (m : Int) : Int := m * (m - 1) / 2
def c3 (m : Int) : Int := m * (m - 1) * (m - 2) / 6

/-- Flag f-vector of M_q(S_1, ..., S_m) from BCEL arXiv:2610.17135, Cor. cor:flag-Mq. -/
def mq (q m : Int) : Seven :=
  let N1 := q ^ 4
  let N2 := q ^ 3 * (q ^ 3 + q ^ 2 + q + 1)
  let N3 := q ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1)
  let C2 := c2 m
  let C3 := c3 m
  { n := N1 + m
    L := N2 + N1 * m + C2
    P := N3 + N1 * C2 + C3
    a := q * N2 + 2 * N1 * m + 2 * C2
    b := q ^ 2 * N3 + q ^ 2 * (q ^ 2 + 1) * m + 3 * N1 * C2 + 3 * C3
    c := q * (q + 1) * N3 + q ^ 4 * (q ^ 2 + 1) * m + 3 * N1 * C2 + 3 * C3
    d := q ^ 2 * (q + 1) * N3 + 2 * q ^ 4 * (q ^ 2 + 1) * m + 6 * N1 * C2 + 6 * C3 }

/-- Exact signed-integer coefficients z_1, z_2, z_3 of Z_{T_7(M_1 ⊕ M_2)}(t). -/
def z1 (s t : Seven) : Int :=
  s.L + t.L + s.P * t.P

def z2 (s t : Seven) : Int :=
  s.L + t.L + t.P * (s.L + s.b - s.n) + s.P * (t.L + t.b - t.n)
    + s.L * t.L + (s.c - s.L) * (t.c - t.L)

def z3Pos (s t : Seven) : Int :=
  (s.d - s.a - s.b) * (t.d - t.a - t.b) + s.b * t.b + 2 * s.c * t.c
    + (s.b * t.c + s.c * t.b) + 2 * s.P * t.P
    + 2 * (s.L * t.P + s.P * t.L) + 5 * s.L * t.L
    + (s.n * t.d + s.d * t.n) + 2 * s.n * t.n + (s.c + t.c) + 2

def z3Neg (s t : Seven) : Int :=
  (s.P * t.c + s.c * t.P) + 2 * (s.L * t.c + s.c * t.L)
    + (s.n * t.c + s.c * t.n) + 2 * (s.n * t.b + s.b * t.n)
    + (s.n * t.a + s.a * t.n) + (s.P + t.P) + (s.L + t.L)

def z3 (s t : Seven) : Int := z3Pos s t - z3Neg s t

/-- Boolean matroid B_4 (rank 4 on 4 elements). -/
def b4 : Seven := { n := 4, L := 6, P := 4, a := 12, b := 12, c := 12, d := 24 }

/-- Regression check: U_{7,8} = T_7(B_4 ⊕ B_4) has (z1, z2, z3) = (28, 196, 490).
    A naive truncating-Nat implementation fails this test and returns 840. -/
theorem u78_regression :
    z1 b4 b4 = 28 ∧ z2 b4 b4 = 196 ∧ z3 b4 b4 = 490 := by
  decide

/-- Cross-check against BCEL Example for M_97 (q = 97, m = 4705):
    lattice zeta polynomial values at t = 2, 3, 4 match to all 18 digits. -/
theorem bcel_m97_zeta_exact :
    let m97 := mq 97 4705
    let s1 := m97.n + m97.L + m97.P
    let s2 := m97.a + m97.b + m97.c
    m97.n = 88533986 ∧
    2 + s1 = 981796552261343 ∧
    3 + 3 * s1 + s2 = 28747469795558806 ∧
    4 + 6 * s1 + 4 * s2 + m97.d = 898967215589248050 := by
  decide

/-- Minimum-|E| counterexample found in the searched BCEL affine packing family:
    T_7(M_25(510) ⊕ M_25(510)) on |E| = 782,270 elements (38.15x smaller than
    Guo's 29,840,942 baseline; 510 <= 651 Denniston spreads of PG(3, 25)). -/
theorem witness_25_510 :
    let m := mq 25 510
    2 * m.n = 782270 ∧
    0 < z1 m m ∧ 0 < z2 m m ∧ 0 < z3 m m ∧
    z2 m m ^ 2 < z1 m m * z3 m m := by
  decide

/-- Deepest-margin q = 25 instance: T_7(M_25(537) ⊕ M_25(537)) on |E| = 782,324
    elements (ratio z2^2 / (z1 * z3) = 0.99669628). -/
theorem witness_25_537 :
    let m := mq 25 537
    2 * m.n = 782324 ∧
    0 < z1 m m ∧ 0 < z2 m m ∧ 0 < z3 m m ∧
    z2 m m ^ 2 < z1 m m * z3 m m := by
  decide

/-- Full Denniston packing at q = 27 (no sub-packing selection needed):
    T_7(M^{pk}_27 ⊕ M^{pk}_27) on |E| = 1,064,396 elements (ratio 0.91410865). -/
theorem witness_27_757 :
    let m := mq 27 757
    2 * m.n = 1064396 ∧
    0 < z1 m m ∧ 0 < z2 m m ∧ 0 < z3 m m ∧
    z2 m m ^ 2 < z1 m m * z3 m m := by
  decide

/-- Asymmetric mixed-q full Denniston packing:
    T_7(M^{pk}_25 ⊕ M^{pk}_27) on |E| = 923,474 elements (ratio 0.97560783). -/
theorem witness_25_651_27_757 :
    let m1 := mq 25 651
    let m2 := mq 27 757
    m1.n + m2.n = 923474 ∧
    0 < z1 m1 m2 ∧ 0 < z2 m1 m2 ∧ 0 < z3 m1 m2 ∧
    z2 m1 m2 ^ 2 < z1 m1 m2 * z3 m1 m2 := by
  decide

end ZPolySub1M

#print axioms ZPolySub1M.u78_regression
#print axioms ZPolySub1M.bcel_m97_zeta_exact
#print axioms ZPolySub1M.witness_25_510
#print axioms ZPolySub1M.witness_25_537
#print axioms ZPolySub1M.witness_27_757
#print axioms ZPolySub1M.witness_25_651_27_757
