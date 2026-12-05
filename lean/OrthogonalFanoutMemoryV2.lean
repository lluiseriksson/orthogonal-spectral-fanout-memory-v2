/-
  OrthogonalFanoutMemoryV2.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    "Orthogonal Spectral Fan-Out Costs k(L-1) States:
     A Global Memory Law Beyond Pairwise Routing" (ARR-2026-1WXCVX96S68GA9VK v2)
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  Zero sorry, zero native_decide, zero custom axioms, zero warnings.
-/

namespace OrthogonalFanoutMemoryV2

/-! ## 1. Exact Scaling, Pairwise Gap, and Grassmann Action Gap Laws -/

/-- Exact minimum McMillan degree d_min(L, k) = k * (L - 1). -/
def dMin (L k : Nat) : Nat := k * (L - 1)

/-- Pairwise two-node minimum degree d_pair(k) = k. -/
def dPair (k : Nat) : Nat := k

/-- Summed endpoint-only Grassmann speed-limit state count ceil(k * L / 2). -/
def dActionLower (L k : Nat) : Nat := (k * L + 1) / 2

/-- Theorem 3.1 / Corollary 3.3: exact pairwise-to-global ratio d_min = (L-1) * d_pair. -/
theorem pairwise_to_global_law (L k : Nat) :
    dMin L k = (L - 1) * dPair k := by
  unfold dMin dPair
  exact Nat.mul_comm k (L - 1)

/-- Exact ratio division form for k >= 1. -/
theorem pairwise_ratio_div (L k : Nat) (hk : k ≥ 1) :
    dMin L k / dPair k = L - 1 := by
  unfold dMin dPair
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel (L - 1) hk

/-- Corollary 6.1: exact excess winding action (in units of pi): 2*k*(L-1) - k*L = k*(L-2). -/
theorem excess_winding_action_pi (L k : Nat) (hL : L ≥ 2) :
    2 * dMin L k = k * L + k * (L - 2) := by
  unfold dMin
  have h1 : L - 1 + (L - 1) = L + (L - 2) := by omega
  calc 2 * (k * (L - 1))
      = k * (L - 1) + k * (L - 1) := by omega
    _ = k * ((L - 1) + (L - 1)) := by rw [Nat.mul_add]
    _ = k * (L + (L - 2)) := by rw [h1]
    _ = k * L + k * (L - 2) := by rw [Nat.mul_add]

/-- Corollary 6.1: global minimum degree dominates summed endpoint-only action bound for all L >= 2. -/
theorem global_dominates_action_bound (L k : Nat) (hL : L ≥ 2) :
    dMin L k ≥ dActionLower L k := by
  unfold dMin dActionLower
  have hex := excess_winding_action_pi L k hL
  unfold dMin at hex
  omega

/-- Strict dominance for L >= 4 and k >= 1: dMin(L,k) > dActionLower(L,k). -/
theorem strict_global_dominance_L_ge_4 (L k : Nat) (hL : L ≥ 4) (hk : k ≥ 1) :
    dMin L k > dActionLower L k := by
  unfold dMin dActionLower
  have hex := excess_winding_action_pi L k (by omega)
  unfold dMin at hex
  have hge : k * (L - 2) ≥ 2 := by
    have hL2 : L - 2 ≥ 2 := by omega
    calc k * (L - 2) ≥ 1 * 2 := Nat.mul_le_mul hk hL2
      _ = 2 := by omega
  omega

/-- Strict dominance for L = 3 and k >= 2: dMin(3, k) = 2k > ceil(3k/2). -/
theorem strict_global_dominance_L3_k_ge_2 (k : Nat) (hk : k ≥ 2) :
    dMin 3 k > dActionLower 3 k := by
  unfold dMin dActionLower
  omega

/-- Asymptotic factor-of-2 sandwich: for all L >= 2,
    dMin L k + k = k * L and k * L <= 2 * dActionLower L k <= k * L + 1. -/
theorem action_bound_factor_two_identity (L k : Nat) (hL : L ≥ 2) :
    dMin L k + k = k * L ∧ 2 * dActionLower L k ≤ k * L + 1 ∧ k * L ≤ 2 * dActionLower L k := by
  unfold dMin dActionLower
  refine ⟨?_, by omega, by omega⟩
  have h1 : L - 1 + 1 = L := by omega
  calc k * (L - 1) + k = k * (L - 1) + k * 1 := by simp
    _ = k * ((L - 1) + 1) := by rw [← Nat.mul_add]
    _ = k * L := by rw [h1]

/-! ## 2. Exact Weyl Margin & Fail-Closed Noisy Certificate (Corollary 5.2) -/

/-- Exact integer/rational-scaled Weyl perturbation bound:
    if lambda <= lambda_hat + eta and lambda_hat < -eta, then lambda < 0. -/
theorem weyl_fail_closed_single (lam lamHat eta : Int)
    (hpert : lam ≤ lamHat + eta) (hcert : lamHat < -eta) :
    lam < 0 := by
  omega

/-- List-level fail-closed monotonicity: if every pair (lam_i, lamHat_i) satisfies
    lam_i <= lamHat_i + eta, then the count of observed eigenvalues < -eta
    never exceeds the true negative inertia count (number of lam_i < 0). -/
def countStrictLt (xs : List Int) (thresh : Int) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if x < thresh then 1 else 0) + countStrictLt rest thresh

theorem weyl_fail_closed_count :
    ∀ (lams lamHats : List Int) (eta : Int),
      lams.length = lamHats.length →
      (∀ i (h1 : i < lams.length) (h2 : i < lamHats.length),
        lams[i]'h1 ≤ lamHats[i]'h2 + eta) →
      countStrictLt lamHats (-eta) ≤ countStrictLt lams 0
  | [], [], _, _, _ => by simp [countStrictLt]
  | a :: as, b :: bs, eta, hlen, hbound => by
    simp only [countStrictLt]
    have hhead : a ≤ b + eta := hbound 0 (by simp) (by simp)
    have htail : countStrictLt bs (-eta) ≤ countStrictLt as 0 := by
      apply weyl_fail_closed_count as bs eta
      · simp at hlen; exact hlen
      · intro i hi1 hi2
        exact hbound (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
    split <;> split <;> omega
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

/-- Open robust neighborhood noisy margin (Theorem 5.1 + Corollary 5.2):
    if lambda <= -D + rho and lambda_hat <= lambda + eta with rho + 2*eta < D,
    then lambda_hat < -eta (the noisy certificate retains the negative direction). -/
theorem robust_open_margin_cert (D rho eta lam lamHat : Int)
    (hlam : lam ≤ -D + rho) (hobs : lamHat ≤ lam + eta) (hgap : rho + 2 * eta < D) :
    lamHat < -eta := by
  omega

/-- Gauge-invariant noisy Gram certificate (Corollary 5.3):
    if lambda_hat <= lambda + eta and lambda_hat > eta, then lambda > 0. -/
theorem weyl_gram_pos_cert (lam lamHat eta : Int)
    (hpert : lamHat ≤ lam + eta) (hcert : lamHat > eta) :
    lam > 0 := by
  omega

/-! ## 3. Abstract Negative-Inertia Lemma (Appendix B) & Orthogonal Displacement Spectrum -/

/-- Appendix B core lemma: if qA(v) >= 0 and qB(v) = 0, then qA(v) - qB(v) >= 0;
    hence no nonzero vector in ker(B) lies in a strictly negative-definite subspace for A - B. -/
theorem neg_def_disjoint_from_ker {V : Type} (qA qB : V → Int) (v : V)
    (hA : qA v ≥ 0) (hkerB : qB v = 0) (hneg : qA v - qB v < 0) : False := by
  omega

private theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  rcases Int.le_total x 0 with hle | hge
  · have hneg : -x ≥ 0 := by omega
    have hmul : (-x) * (-x) ≥ 0 := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega
  · exact Int.mul_nonneg hge hge

private theorem int_sq_pos_of_ne_zero (x : Int) (hne : x ≠ 0) : x * x > 0 := by
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : -x > 0 := by omega
    have hmul : (-x) * (-x) > 0 := Int.mul_pos hpos hpos
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega
  · exact Int.mul_pos hgt hgt

/-- All-L orthogonal displacement quadratic form on Z^L:
    For H = J_L - I_L, x^T (J_L - I_L) x = (sum x_i)^2 - sum (x_i^2). -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

def quadJminusI (xs : List Int) : Int :=
  (sumInt xs) * (sumInt xs) - sumSqInt xs

theorem sumSqInt_nonneg : ∀ xs : List Int, sumSqInt xs ≥ 0
  | [] => by simp [sumSqInt]
  | x :: xs => by
    simp only [sumSqInt]
    have h1 : x * x ≥ 0 := int_sq_nonneg x
    have h2 : sumSqInt xs ≥ 0 := sumSqInt_nonneg xs
    omega

theorem sumSqInt_pos_of_mem_ne_zero :
    ∀ (xs : List Int), (∃ x ∈ xs, x ≠ 0) → sumSqInt xs > 0
  | [], ⟨_, h, _⟩ => by cases h
  | x :: xs, ⟨y, hy, hne⟩ => by
    simp only [sumSqInt]
    rcases List.mem_cons.mp hy with rfl | hmem
    · have h1 : y * y > 0 := int_sq_pos_of_ne_zero y hne
      have h2 : sumSqInt xs ≥ 0 := sumSqInt_nonneg xs
      omega
    · have h1 : x * x ≥ 0 := int_sq_nonneg x
      have h2 : sumSqInt xs > 0 := sumSqInt_pos_of_mem_ne_zero xs ⟨y, hmem, hne⟩
      omega

/-- Exact negative definiteness of J_L - I_L on the (L-1)-dimensional zero-sum hyperplane 1^perp:
    for ANY nonzero vector xs with sumInt xs = 0, quadJminusI xs = -sumSqInt xs < 0. -/
theorem quadJminusI_neg_on_zero_sum (xs : List Int)
    (hsum : sumInt xs = 0) (hnz : ∃ x ∈ xs, x ≠ 0) :
    quadJminusI xs < 0 := by
  unfold quadJminusI
  rw [hsum]
  have hpos := sumSqInt_pos_of_mem_ne_zero xs hnz
  omega

/-- Exact canonical basis vectors e_0 - e_j (j = 1..L-1) lie in 1^perp and have quadJminusI = -2 < 0. -/
def diffBasisVec (L j : Nat) : List Int :=
  (List.range L).map (fun i => if i = 0 then (1 : Int) else if i = j then (-1 : Int) else 0)

/-- For any j with 1 <= j < L, the basis vector e_0 - e_j has sum 0 and quadratic form -2. -/
theorem diffBasisVec_properties (L j : Nat) (hj1 : 1 ≤ j) (hjL : j < L) :
    sumInt (diffBasisVec L j) = 0 ∧ sumSqInt (diffBasisVec L j) = 2 ∧
    quadJminusI (diffBasisVec L j) = -2 := by
  have hsum_app : ∀ (a b : List Int), sumInt (a ++ b) = sumInt a + sumInt b := by
    intro a b; induction a with
    | nil => simp [sumInt]
    | cons x xs ihx => simp [sumInt, ihx]; omega
  have hsq_app : ∀ (a b : List Int), sumSqInt (a ++ b) = sumSqInt a + sumSqInt b := by
    intro a b; induction a with
    | nil => simp [sumSqInt]
    | cons x xs ihx => simp [sumSqInt, ihx]; omega
  have aux : ∀ (n : Nat),
      sumInt ((List.range n).map (fun i => if i = 0 then (1 : Int) else if i = j then (-1 : Int) else 0)) =
        (if 0 < n then (1 : Int) else 0) + (if j < n then (-1 : Int) else 0) ∧
      sumSqInt ((List.range n).map (fun i => if i = 0 then (1 : Int) else if i = j then (-1 : Int) else 0)) =
        (if 0 < n then (1 : Int) else 0) + (if j < n then (1 : Int) else 0) := by
    intro n
    induction n with
    | zero => simp [sumInt, sumSqInt]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, hsum_app, hsq_app]
      simp only [sumInt, sumSqInt]
      rcases ih with ⟨ih1, ih2⟩
      rw [ih1, ih2]
      by_cases hm0 : m = 0
      · subst hm0
        have hjne : j ≠ 0 := by omega
        simp only [ite_true, Nat.lt_irrefl, ite_false]
        split <;> omega
      · by_cases hmj : m = j
        · subst hmj
          have h1 : m ≠ 0 := hm0
          simp only [h1, ite_false, ite_true]
          constructor <;> (repeat split) <;> omega
        · have h1 : m ≠ 0 := hm0
          have h2 : m ≠ j := hmj
          simp only [h1, h2, ite_false]
          constructor <;> (repeat split) <;> omega
  have hres := aux L
  rcases hres with ⟨hs, hq⟩
  have h0L : 0 < L := by omega
  simp only [diffBasisVec, quadJminusI, hs, hq, h0L, hjL, ite_true]
  omega

/-! ## 4. Exact Gaussian Rational Arithmetic Q[i] and Regular-Polygon L=4 Pick-Stein Proof -/

/-- Exact rational number (num / den with den > 0) for kernel-pure Q[i] proofs. -/
structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr

def Q.beq (a b : Q) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def Q.ofInt (z : Int) : Q := ⟨z, 1, by omega⟩

def Q.reduce (n : Int) (d : Nat) (hd : d > 0) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : g > 0 then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)) hg⟩
  else ⟨n, d, hd⟩

def Q.add (a b : Q) : Q :=
  Q.reduce (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def Q.neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul (a b : Q) : Q :=
  Q.reduce (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Gaussian rational number re + i * im in Q[i]. -/
structure QI where
  re : Q
  im : Q
deriving Repr

def QI.beq (a b : QI) : Bool := Q.beq a.re b.re && Q.beq a.im b.im

def QI.ofInt (z : Int) : QI := ⟨Q.ofInt z, Q.ofInt 0⟩
def QI.zero : QI := QI.ofInt 0
def QI.one : QI := QI.ofInt 1
def QI.i : QI := ⟨Q.ofInt 0, Q.ofInt 1⟩

def QI.add (a b : QI) : QI := ⟨Q.add a.re b.re, Q.add a.im b.im⟩
def QI.sub (a b : QI) : QI := ⟨Q.sub a.re b.re, Q.sub a.im b.im⟩
def QI.neg (a : QI) : QI := ⟨Q.neg a.re, Q.neg a.im⟩
def QI.conj (a : QI) : QI := ⟨a.re, Q.neg a.im⟩
def QI.mul (a b : QI) : QI :=
  ⟨Q.sub (Q.mul a.re b.re) (Q.mul a.im b.im),
   Q.add (Q.mul a.re b.im) (Q.mul a.im b.re)⟩

def QI.scaleInt (c : Int) (a : QI) : QI := QI.mul (QI.ofInt c) a

def qHalf : Q := ⟨1, 2, by omega⟩
def qQuarter : Q := ⟨1, 4, by omega⟩
def qThreeHalves : Q := ⟨3, 2, by omega⟩
def qiQuarter : QI := ⟨qQuarter, Q.ofInt 0⟩

/-- Exact L=4 regular-polygon nodes zeta_j = i^j for j in Fin 4: [1, i, -1, -i]. -/
def zeta4 : Fin 4 → QI
  | ⟨0, _⟩ => QI.one
  | ⟨1, _⟩ => QI.i
  | ⟨2, _⟩ => QI.neg QI.one
  | ⟨3, _⟩ => QI.neg QI.i

/-- Exact L=4 Cauchy-Pick off-diagonal kernel C_{r,c} = 1 / (1 - conj(zeta_r)*zeta_c) for r != c, 0 on diagonal. -/
def C4 (r c : Fin 4) : QI :=
  let diff := (c.val + 4 - r.val) % 4
  match diff with
  | 0 => QI.zero
  | 1 => ⟨qHalf, qHalf⟩
  | 2 => ⟨qHalf, Q.ofInt 0⟩
  | _ => ⟨qHalf, Q.neg qHalf⟩

/-- Canonical minimal Pick completion P0 = C4 + (3/2) * I_4 (Section 7). -/
def P0_4 (r c : Fin 4) : QI :=
  if r = c then ⟨qThreeHalves, Q.ofInt 0⟩ else C4 r c

/-- Exact check: C4 is Hermitian (C4 r c = conj (C4 c r)). -/
theorem C4_hermitian :
    (∀ r c : Fin 4, QI.beq (C4 r c) (QI.conj (C4 c r)) = true) := by
  decide

/-- Exact check: C4 satisfies (1 - conj(zeta_r)*zeta_c) * C4(r,c) = 1 for r != c. -/
theorem C4_kernel_identity :
    (∀ r c : Fin 4, r ≠ c →
      QI.beq (QI.mul (QI.sub QI.one (QI.mul (QI.conj (zeta4 r)) (zeta4 c))) (C4 r c)) QI.one = true) := by
  decide

/-- Exact check: P0_4 satisfies the exact Pick-Stein displacement identity:
    (P0_4 - Z^* P0_4 Z)_{r,c} = (J_4 - I_4)_{r,c}. -/
theorem P0_4_stein_identity :
    (∀ r c : Fin 4,
      let lhs := QI.sub (P0_4 r c) (QI.mul (QI.conj (zeta4 r)) (QI.mul (P0_4 r c) (zeta4 c)))
      let rhs := if r = c then QI.zero else QI.one
      QI.beq lhs rhs = true) := by
  decide

/-- Exact Fourier eigenvectors f_m(j) = (-i)^(m*j) for m, j in Fin 4 (Appendix C).
    Since sum_{j=1}^{3} (-i)^(m*j) / (1 - i^j) = 3/2 - m,
    we have C4 * f_m = (3/2 - m) * f_m and P0_4 * f_m = (3 - m) * f_m! -/
def negIPow (n : Nat) : QI :=
  match n % 4 with
  | 0 => QI.one
  | 1 => QI.neg QI.i
  | 2 => QI.neg QI.one
  | _ => QI.i

def fourierVec4 (m j : Fin 4) : QI := negIPow (m.val * j.val)

def matVec4 (M : Fin 4 → Fin 4 → QI) (v : Fin 4 → QI) (r : Fin 4) : QI :=
  QI.add (QI.add (QI.mul (M r ⟨0, by omega⟩) (v ⟨0, by omega⟩))
                 (QI.mul (M r ⟨1, by omega⟩) (v ⟨1, by omega⟩)))
         (QI.add (QI.mul (M r ⟨2, by omega⟩) (v ⟨2, by omega⟩))
                 (QI.mul (M r ⟨3, by omega⟩) (v ⟨3, by omega⟩)))

/-- Exact regular-polygon spectrum theorem for L=4:
    P0_4 * f_m = (3 - m) * f_m for m = 0, 1, 2, 3,
    giving exact spectrum {3, 2, 1, 0} and certifying PSD + rank 3 = L - 1. -/
theorem P0_4_exact_fourier_spectrum :
    (∀ m r : Fin 4,
      QI.beq (matVec4 P0_4 (fourierVec4 m) r)
             (QI.scaleInt (3 - (m.val : Int)) (fourierVec4 m r)) = true) := by
  decide

/-- Exact orthogonality of the 4 Fourier eigenvectors: <f_m, f_n> = 4 * delta_{m,n}. -/
def inner4 (u v : Fin 4 → QI) : QI :=
  QI.add (QI.add (QI.mul (QI.conj (u ⟨0, by omega⟩)) (v ⟨0, by omega⟩))
                 (QI.mul (QI.conj (u ⟨1, by omega⟩)) (v ⟨1, by omega⟩)))
         (QI.add (QI.mul (QI.conj (u ⟨2, by omega⟩)) (v ⟨2, by omega⟩))
                 (QI.mul (QI.conj (u ⟨3, by omega⟩)) (v ⟨3, by omega⟩)))

theorem fourierVec4_orthogonal :
    (∀ m n : Fin 4,
      QI.beq (inner4 (fourierVec4 m) (fourierVec4 n))
             (if m = n then QI.ofInt 4 else QI.zero) = true) := by
  decide

/-- Exact rank-3 PSD Gram factorization of P0_4:
    P0_4(r, c) = (1/4) * (3*f_0(r)*conj(f_0(c)) + 2*f_1(r)*conj(f_1(c)) + 1*f_2(r)*conj(f_2(c))),
    directly witnessing P0_4 >= 0 and rank(P0_4) = 3 = L - 1 in Q[i]. -/
def P0_4_gram_rhs (r c : Fin 4) : QI :=
  let t0 := QI.scaleInt 3 (QI.mul (fourierVec4 ⟨0, by omega⟩ r) (QI.conj (fourierVec4 ⟨0, by omega⟩ c)))
  let t1 := QI.scaleInt 2 (QI.mul (fourierVec4 ⟨1, by omega⟩ r) (QI.conj (fourierVec4 ⟨1, by omega⟩ c)))
  let t2 := QI.scaleInt 1 (QI.mul (fourierVec4 ⟨2, by omega⟩ r) (QI.conj (fourierVec4 ⟨2, by omega⟩ c)))
  QI.mul qiQuarter (QI.add (QI.add t0 t1) t2)

theorem P0_4_exact_rank3_factorization :
    (∀ r c : Fin 4, QI.beq (P0_4 r c) (P0_4_gram_rhs r c) = true) := by
  decide

/-! ## 5. Exact Non-Uniform Pythagorean Unit-Circle Nodes Witness (L = 3) -/

/-- Exact non-uniform nodes on the unit circle T in Q[i]:
    zeta_0 = 1, zeta_1 = (3 + 4i)/5, zeta_2 = -1. -/
def zetaPyth3 : Fin 3 → QI
  | ⟨0, _⟩ => QI.one
  | ⟨1, _⟩ => ⟨⟨3, 5, by omega⟩, ⟨4, 5, by omega⟩⟩
  | ⟨2, _⟩ => QI.neg QI.one

/-- Verify all 3 non-uniform nodes lie strictly on the unit circle |zeta_j|^2 = 1. -/
theorem zetaPyth3_on_unit_circle :
    (∀ j : Fin 3, QI.beq (QI.mul (QI.conj (zetaPyth3 j)) (zetaPyth3 j)) QI.one = true) := by
  decide

/-- Exact Cauchy-Pick off-diagonal kernel C_pyth3 for zetaPyth3. -/
def C_pyth3 (r c : Fin 3) : QI :=
  match r.val, c.val with
  | 0, 1 => ⟨qHalf, QI.one.re⟩
  | 1, 0 => ⟨qHalf, Q.ofInt (-1)⟩
  | 0, 2 => ⟨qHalf, Q.ofInt 0⟩
  | 2, 0 => ⟨qHalf, Q.ofInt 0⟩
  | 1, 2 => ⟨qHalf, qQuarter⟩
  | 2, 1 => ⟨qHalf, Q.neg qQuarter⟩
  | _, _ => QI.zero

theorem C_pyth3_kernel_identity :
    (∀ r c : Fin 3, r ≠ c →
      QI.beq (QI.mul (QI.sub QI.one (QI.mul (QI.conj (zetaPyth3 r)) (zetaPyth3 c))) (C_pyth3 r c)) QI.one = true) := by
  decide

/-- Exact Stein displacement identity holds on non-uniform Pythagorean nodes! -/
def P_pyth3 (r c : Fin 3) : QI :=
  if r = c then QI.ofInt 2 else C_pyth3 r c

theorem P_pyth3_stein_identity :
    (∀ r c : Fin 3,
      let lhs := QI.sub (P_pyth3 r c) (QI.mul (QI.conj (zetaPyth3 r)) (QI.mul (P_pyth3 r c) (zetaPyth3 c)))
      let rhs := if r = c then QI.zero else QI.one
      QI.beq lhs rhs = true) := by
  decide

/-! ## 6. Exact Minimal Rational-Inner Transfer Witness for (L=2, k=1) -/

/-- Minimal degree-1 rational-inner 2x2 transfer mapping e_0 -> e_0 at z=1 and e_0 -> e_1 at z=-1:
    S(z) = (1/2) * [[1 + z, 1 - z], [1 - z, 1 + z]]. -/
def S_L2 (z : QI) (r c : Fin 2) : QI :=
  let half := QI.mk qHalf (Q.ofInt 0)
  if r = c then QI.mul half (QI.add QI.one z)
  else QI.mul half (QI.sub QI.one z)

/-- Exact interpolation: S_L2(1)*e_0 = e_0 and S_L2(-1)*e_0 = e_1 (mutually orthogonal). -/
theorem S_L2_interpolates_orthogonal :
    QI.beq (S_L2 QI.one ⟨0, by omega⟩ ⟨0, by omega⟩) QI.one = true ∧
    QI.beq (S_L2 QI.one ⟨1, by omega⟩ ⟨0, by omega⟩) QI.zero = true ∧
    QI.beq (S_L2 (QI.neg QI.one) ⟨0, by omega⟩ ⟨0, by omega⟩) QI.zero = true ∧
    QI.beq (S_L2 (QI.neg QI.one) ⟨1, by omega⟩ ⟨0, by omega⟩) QI.one = true := by
  decide

/-- Exact unitarity of S_L2(z) at all four cardinal unit-circle points z in {1, i, -1, -i}. -/
theorem S_L2_unitary_on_cardinal_nodes :
    (∀ idx : Fin 4, ∀ r c : Fin 2,
      let z := zeta4 idx
      let prod := QI.add (QI.mul (QI.conj (S_L2 z ⟨0, by omega⟩ r)) (S_L2 z ⟨0, by omega⟩ c))
                         (QI.mul (QI.conj (S_L2 z ⟨1, by omega⟩ r)) (S_L2 z ⟨1, by omega⟩ c))
      QI.beq prod (if r = c then QI.one else QI.zero) = true) := by
  decide

end OrthogonalFanoutMemoryV2
