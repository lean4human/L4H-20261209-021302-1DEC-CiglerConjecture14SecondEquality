import Target
import Mathlib

-- Part 1: Chebyshev polynomials of the second kind and Fibonacci factorization

private noncomputable def chebQ : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * chebQ (m + 1) - chebQ m

private lemma chebQ_natDegree_and_monic :
    ∀ m : ℕ, (chebQ m).natDegree = m ∧ (chebQ m).Monic := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp [chebQ]
    | 1 =>
      simp [chebQ, Polynomial.monic_X]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hmX : (Polynomial.X * chebQ (m + 1)).Monic :=
        (Polynomial.monic_X (R := ℤ)).mul h1.2
      have hdX : (Polynomial.X * chebQ (m + 1)).natDegree = m + 2 := by
        rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X) h1.2,
          Polynomial.natDegree_X, h1.1]
        omega
      have hlt : (chebQ m).degree < (Polynomial.X * chebQ (m + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree h0.2.ne_zero,
          Polynomial.degree_eq_natDegree hmX.ne_zero, h0.1, hdX]
        exact_mod_cast (show m < m + 2 by omega)
      refine ⟨?_, ?_⟩
      · change (Polynomial.X * chebQ (m + 1) - chebQ m).natDegree = m + 2
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h0.1, hdX]; omega), hdX]
      · change (Polynomial.X * chebQ (m + 1) - chebQ m).Monic
        exact hmX.sub_of_left hlt

private lemma chebQ_ne_zero (m : ℕ) : chebQ m ≠ 0 :=
  (chebQ_natDegree_and_monic m).2.ne_zero

private lemma lucas_mul_chebQ :
    ∀ r m : ℕ, r ≤ m → ciglerLucas r * chebQ m = chebQ (m + r) + chebQ (m - r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro m hrm
    match r with
    | 0 =>
      simp [ciglerLucas]
      ring
    | 1 =>
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hrm
      have hrec : chebQ (m' + 2) = Polynomial.X * chebQ (m' + 1) - chebQ m' := rfl
      have h1 : m' + 1 + 1 = m' + 2 := by omega
      have h2 : m' + 1 - 1 = m' := by omega
      rw [h1, h2]
      change Polynomial.X * chebQ (m' + 1) = chebQ (m' + 2) + chebQ m'
      rw [hrec]
      ring
    | r + 2 =>
      have ih1 := ih (r + 1) (by omega) m (by omega)
      have ih0 := ih r (by omega) m (by omega)
      have hrecL : ciglerLucas (r + 2) = Polynomial.X * ciglerLucas (r + 1) - ciglerLucas r := rfl
      rw [hrecL, sub_mul, mul_assoc, ih1, ih0]
      have hA : chebQ (m + (r + 2)) = Polynomial.X * chebQ (m + (r + 1)) - chebQ (m + r) := by
        have : m + (r + 2) = (m + r) + 2 := by omega
        have h' : m + (r + 1) = (m + r) + 1 := by omega
        rw [this, h']
        rfl
      have hB : chebQ (m - r) = Polynomial.X * chebQ (m - (r + 1)) - chebQ (m - (r + 2)) := by
        have h1 : m - r = (m - (r + 2)) + 2 := by omega
        have h2 : m - (r + 1) = (m - (r + 2)) + 1 := by omega
        rw [h1, h2]
        rfl
      rw [hA, hB]
      ring

private lemma lucas_succ_mul_chebQ (k : ℕ) :
    ciglerLucas (k + 1) * chebQ k = chebQ (2 * k + 1) := by
  cases k with
  | zero =>
    simp [ciglerLucas, chebQ]
  | succ k =>
    have hrecL : ciglerLucas (k + 2) = Polynomial.X * ciglerLucas (k + 1) - ciglerLucas k := rfl
    rw [hrecL, sub_mul, mul_assoc]
    rw [lucas_mul_chebQ (k + 1) (k + 1) (le_refl _)]
    rw [lucas_mul_chebQ k (k + 1) (by omega)]
    have h1 : k + 1 - (k + 1) = 0 := by omega
    have h2 : k + 1 - k = 1 := by omega
    have h3 : k + 1 + (k + 1) = 2 * k + 2 := by omega
    have h4 : k + 1 + k = 2 * k + 1 := by omega
    have h5 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, h2, h3, h4, h5]
    have hq : chebQ ((2 * k + 1) + 2) = Polynomial.X * chebQ (2 * k + 2) - chebQ (2 * k + 1) := rfl
    rw [hq]
    simp [chebQ]
    ring

private lemma chebQ_fib (k : ℕ) :
    ∀ n : ℕ, chebQ ((k + 1) * n + k) = chebQ k * ciglerFibonacci k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [ciglerFibonacci]
    | 1 =>
      have hidx : (k + 1) * 1 + k = 2 * k + 1 := by omega
      rw [hidx]
      change chebQ (2 * k + 1) = chebQ k * ciglerLucas (k + 1)
      rw [mul_comm (chebQ k), lucas_succ_mul_chebQ]
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hrecF : ciglerFibonacci k (n + 2) =
          ciglerLucas (k + 1) * ciglerFibonacci k (n + 1) - ciglerFibonacci k n := rfl
      rw [hrecF, mul_sub, ← mul_assoc, mul_comm (chebQ k) (ciglerLucas (k + 1)), mul_assoc,
        ← ih1, ← ih0]
      have hL := lucas_mul_chebQ (k + 1) ((k + 1) * (n + 1) + k) (by nlinarith)
      have hadd : (k + 1) * (n + 1) + k + (k + 1) = (k + 1) * (n + 2) + k := by ring
      have hsub : (k + 1) * (n + 1) + k - (k + 1) = (k + 1) * n + k := by
        have htmp : (k + 1) * (n + 1) + k = (k + 1) * n + k + (k + 1) := by ring
        omega
      rw [hadd, hsub] at hL
      rw [hL]
      ring

-- Part 2: Tridiagonal operators J, T, Q_k and factorization H = L * A * Lᵀ

private noncomputable def opJ (v : ℕ → Polynomial ℤ) (a : ℕ) : Polynomial ℤ :=
  (if a = 0 then 0 else v (a - 1)) + v (a + 1)

private noncomputable def opT (v : ℕ → Polynomial ℤ) (a : ℕ) : Polynomial ℤ :=
  (if a = 0 then 0 else v (a - 1)) + Polynomial.X * v a + v (a + 1)

private noncomputable def opQ : ℕ → (ℕ → Polynomial ℤ) → (ℕ → Polynomial ℤ)
  | 0, v => v
  | 1, v => opJ v
  | k + 2, v => fun a => opJ (opQ (k + 1) v) a - opQ k v a

private noncomputable def eBasis (b : ℕ) : ℕ → Polynomial ℤ :=
  fun a => if a = b then 1 else 0

private lemma opJ_zero : opJ (fun _ => 0) = fun _ => 0 := by
  funext a; simp [opJ]

private lemma opJ_add (u v : ℕ → Polynomial ℤ) :
    opJ (fun a => u a + v a) = fun a => opJ u a + opJ v a := by
  funext a; unfold opJ; split_ifs <;> ring

private lemma opJ_sub (u v : ℕ → Polynomial ℤ) :
    opJ (fun a => u a - v a) = fun a => opJ u a - opJ v a := by
  funext a; unfold opJ; split_ifs <;> ring

private lemma opJ_smul (c : Polynomial ℤ) (v : ℕ → Polynomial ℤ) :
    opJ (fun a => c * v a) = fun a => c * opJ v a := by
  funext a; unfold opJ; split_ifs <;> ring

private lemma opT_eq (v : ℕ → Polynomial ℤ) (a : ℕ) :
    opT v a = opJ v a + Polynomial.X * v a := by
  unfold opT opJ; ring

private lemma opT_zero : opT (fun _ => 0) = fun _ => 0 := by
  funext a; simp [opT]

private lemma opT_comm_opJ (v : ℕ → Polynomial ℤ) :
    opJ (opT v) = opT (opJ v) := by
  funext a
  have h1 : opT v = fun x => opJ v x + Polynomial.X * v x := funext (opT_eq v)
  rw [h1, opJ_add, opJ_smul, opT_eq]

private lemma opQ_zero (k : ℕ) : opQ k (fun _ => 0) = fun _ => 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact opJ_zero
    | k + 2 =>
      funext a
      change opJ (opQ (k + 1) (fun _ => 0)) a - opQ k (fun _ => 0) a = 0
      rw [ih (k + 1) (by omega), ih k (by omega), opJ_zero]
      simp

private lemma opQ_comm_opT (k : ℕ) (v : ℕ → Polynomial ℤ) :
    opQ k (opT v) = opT (opQ k v) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact opT_comm_opJ v
    | k + 2 =>
      funext a
      change opJ (opQ (k + 1) (opT v)) a - opQ k (opT v) a =
        opT (fun x => opJ (opQ (k + 1) v) x - opQ k v x) a
      rw [ih (k + 1) (by omega), ih k (by omega), opT_comm_opJ]
      unfold opT; split_ifs <;> ring

private lemma opQ_eBasis_zero : ∀ k : ℕ, opQ k (eBasis 0) = eBasis k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      funext a
      cases a with
      | zero => simp [opQ, opJ, eBasis]
      | succ a =>
        cases a with
        | zero => simp [opQ, opJ, eBasis]
        | succ a => simp [opQ, opJ, eBasis]
    | k + 2 =>
      funext a
      change opJ (opQ (k + 1) (eBasis 0)) a - opQ k (eBasis 0) a = eBasis (k + 2) a
      rw [ih (k + 1) (by omega), ih k (by omega)]
      unfold opJ eBasis
      by_cases h0 : a = 0
      · subst h0; simp [eq_comm]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : a = k + 2
        · subst h1; simp
        · by_cases h2 : a = k
          · subst h2; simp
          · have ha1 : a - 1 ≠ k + 1 := by omega
            simp [h1, h2, ha1]

private lemma opJ_support (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    ∀ a > M + 1, opJ v a = 0 := by
  intro a ha
  unfold opJ
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  rw [hv (a - 1) (by omega), hv (a + 1) (by omega), add_zero]

private lemma opJ_top (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    opJ v (M + 1) = v M := by
  unfold opJ
  simp [hv (M + 2) (by omega)]

private lemma opT_support (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    ∀ a > M + 1, opT v a = 0 := by
  intro a ha
  rw [opT_eq, opJ_support v M hv a ha, hv a (by omega)]
  ring

private lemma opT_top (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    opT v (M + 1) = v M := by
  rw [opT_eq, opJ_top v M hv, hv (M + 1) (by omega)]
  ring

private lemma opQ_support (k : ℕ) (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    ∀ a > M + k, opQ k v a = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact hv
    | 1 => exact opJ_support v M hv
    | k + 2 =>
      intro a ha
      change opJ (opQ (k + 1) v) a - opQ k v a = 0
      rw [opJ_support (opQ (k + 1) v) (M + (k + 1)) (ih (k + 1) (by omega)) a (by omega),
        ih k (by omega) a (by omega), sub_self]

private lemma opQ_top (k : ℕ) (v : ℕ → Polynomial ℤ) (M : ℕ) (hv : ∀ a > M, v a = 0) :
    opQ k v (M + k) = v M := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [opQ]
    | 1 => exact opJ_top v M hv
    | k + 2 =>
      change opJ (opQ (k + 1) v) (M + (k + 2)) - opQ k v (M + (k + 2)) = v M
      have h1 : M + (k + 2) = (M + (k + 1)) + 1 := by omega
      rw [h1, opJ_top (opQ (k + 1) v) (M + (k + 1)) (opQ_support (k + 1) v M hv),
        ih (k + 1) (by omega),
        opQ_support k v M hv ((M + (k + 1)) + 1) (by omega), sub_zero]

private lemma opJ_symm_sum (u v : ℕ → Polynomial ℤ) (B : ℕ) (hu : ∀ a ≥ B, u a = 0) :
    ∑ a ∈ Finset.range (B + 1), opJ u a * v a = ∑ a ∈ Finset.range B, u a * opJ v a := by
  have hL : ∑ a ∈ Finset.range (B + 1), opJ u a * v a =
      (∑ a ∈ Finset.range (B + 1), (if a = 0 then 0 else u (a - 1)) * v a) +
      (∑ a ∈ Finset.range (B + 1), u (a + 1) * v a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold opJ; ring
  have hR : ∑ a ∈ Finset.range B, u a * opJ v a =
      (∑ a ∈ Finset.range B, u a * (if a = 0 then 0 else v (a - 1))) +
      (∑ a ∈ Finset.range B, u a * v (a + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold opJ; ring
  rw [hL, hR]
  have hS1 : ∑ a ∈ Finset.range (B + 1), (if a = 0 then 0 else u (a - 1)) * v a =
      ∑ a ∈ Finset.range B, u a * v (a + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hS2 : ∑ a ∈ Finset.range (B + 1), u (a + 1) * v a =
      ∑ a ∈ Finset.range B, u a * (if a = 0 then 0 else v (a - 1)) := by
    cases B with
    | zero =>
      simp [hu 1 (by omega)]
    | succ B =>
      rw [Finset.sum_range_succ, hu (B + 2) (by omega), zero_mul, add_zero]
      rw [Finset.sum_range_succ, hu (B + 1) (by omega), zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      simp
  rw [hS1, hS2, add_comm]

private lemma opT_symm_sum (u v : ℕ → Polynomial ℤ) (B : ℕ) (hu : ∀ a ≥ B, u a = 0) :
    ∑ a ∈ Finset.range (B + 1), opT u a * v a = ∑ a ∈ Finset.range B, u a * opT v a := by
  have hL : ∑ a ∈ Finset.range (B + 1), opT u a * v a =
      (∑ a ∈ Finset.range (B + 1), opJ u a * v a) +
      (∑ a ∈ Finset.range (B + 1), Polynomial.X * u a * v a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [opT_eq]; ring
  have hR : ∑ a ∈ Finset.range B, u a * opT v a =
      (∑ a ∈ Finset.range B, u a * opJ v a) +
      (∑ a ∈ Finset.range B, Polynomial.X * u a * v a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [opT_eq]; ring
  rw [hL, hR, opJ_symm_sum u v B hu]
  congr 1
  rw [Finset.sum_range_succ, hu B (le_refl _), mul_zero, zero_mul, add_zero]

private lemma opQ_comm_opJ (r : ℕ) (v : ℕ → Polynomial ℤ) :
    opQ r (opJ v) = opJ (opQ r v) := by
  induction r using Nat.strong_induction_on with
  | h r ihr =>
    match r with
    | 0 => rfl
    | 1 => rfl
    | r + 2 =>
      funext x
      change opJ (opQ (r + 1) (opJ v)) x - opQ r (opJ v) x =
        opJ (fun y => opJ (opQ (r + 1) v) y - opQ r v y) x
      rw [ihr (r + 1) (by omega), ihr r (by omega), opJ_sub]

private lemma opQ_symm_sum (k : ℕ) :
    ∀ (u v : ℕ → Polynomial ℤ) (B : ℕ), (∀ a ≥ B, u a = 0) →
      ∑ a ∈ Finset.range (B + k), opQ k u a * v a = ∑ a ∈ Finset.range B, u a * opQ k v a := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v B hu
    match k with
    | 0 => simp [opQ]
    | 1 => exact opJ_symm_sum u v B hu
    | k + 2 =>
      have hsup1 : ∀ a ≥ B + (k + 1), opQ (k + 1) u a = 0 := by
        intro a ha
        cases B with
        | zero =>
          have h0 : u = fun _ => 0 := funext fun x => hu x (Nat.zero_le x)
          rw [h0, opQ_zero]
        | succ B =>
          exact opQ_support (k + 1) u B (fun x hx => hu x (by omega)) a (by omega)
      have hsup0 : ∀ a ≥ B + k, opQ k u a = 0 := by
        intro a ha
        cases B with
        | zero =>
          have h0 : u = fun _ => 0 := funext fun x => hu x (Nat.zero_le x)
          rw [h0, opQ_zero]
        | succ B =>
          exact opQ_support k u B (fun x hx => hu x (by omega)) a (by omega)
      have h1 : ∑ a ∈ Finset.range (B + (k + 2)), opQ (k + 2) u a * v a =
          (∑ a ∈ Finset.range ((B + (k + 1)) + 1), opJ (opQ (k + 1) u) a * v a) -
          (∑ a ∈ Finset.range (B + (k + 2)), opQ k u a * v a) := by
        have hidx : B + (k + 2) = (B + (k + 1)) + 1 := by omega
        rw [hidx, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (opJ (opQ (k + 1) u) a - opQ k u a) * v a = _
        ring
      rw [h1, opJ_symm_sum (opQ (k + 1) u) v (B + (k + 1)) hsup1,
        ih (k + 1) (by omega) u (opJ v) B hu]
      have htrim : ∑ a ∈ Finset.range (B + (k + 2)), opQ k u a * v a =
          ∑ a ∈ Finset.range (B + k), opQ k u a * v a := by
        rw [show B + (k + 2) = (B + k + 1) + 1 by omega, Finset.sum_range_succ,
          hsup0 (B + k + 1) (by omega), zero_mul, add_zero,
          Finset.sum_range_succ, hsup0 (B + k) (le_refl _), zero_mul, add_zero]
      rw [htrim, ih k (by omega) u v B hu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = u a * (opJ (opQ (k + 1) v) a - opQ k v a)
      rw [opQ_comm_opJ (k + 1) v]
      ring

private noncomputable def bandedA (k a b : ℕ) : Polynomial ℤ :=
  opQ k (opT (opT (eBasis b))) a

private lemma bandedA_eq_zero_of_gt (k a b : ℕ) (h : b + k + 2 < a) :
    bandedA k a b = 0 := by
  unfold bandedA
  have h0 : ∀ x > b, eBasis b x = 0 := fun x hx => ite_eq_right_iff.mpr (fun h' => by omega)
  have h1 := opT_support (eBasis b) b h0
  have h2 := opT_support (opT (eBasis b)) (b + 1) h1
  exact opQ_support k (opT (opT (eBasis b))) (b + 2) h2 a (by omega)

private lemma bandedA_diag (k b : ℕ) :
    bandedA k (b + k + 2) b = 1 := by
  unfold bandedA
  have h0 : ∀ x > b, eBasis b x = 0 := fun x hx => ite_eq_right_iff.mpr (fun h' => by omega)
  have h1 := opT_support (eBasis b) b h0
  have h2 := opT_support (opT (eBasis b)) (b + 1) h1
  have hidx : b + k + 2 = (b + 2) + k := by omega
  rw [hidx, opQ_top k _ (b + 2) h2, opT_top _ (b + 1) h1, opT_top _ b h0]
  simp [eBasis]

private lemma bandedA_symm (k a b : ℕ) : bandedA k a b = bandedA k b a := by
  unfold bandedA
  have hA : ∀ x ≥ a + 1, eBasis a x = 0 := fun x hx => ite_eq_right_iff.mpr (fun h' => by omega)
  have hstep1 : ∑ x ∈ Finset.range (a + 1), eBasis a x * opQ k (opT (opT (eBasis b))) x =
      opQ k (opT (opT (eBasis b))) a := by
    rw [Finset.sum_eq_single a]
    · simp [eBasis]
    · intro x _ hx; simp [eBasis, hx]
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  rw [← hstep1, ← opQ_symm_sum k (eBasis a) (opT (opT (eBasis b))) (a + 1) hA]
  have hsupQ : ∀ x ≥ a + 1 + k, opQ k (eBasis a) x = 0 := fun x hx =>
    opQ_support k (eBasis a) a (fun y hy => ite_eq_right_iff.mpr (fun h' => by omega)) x (by omega)
  rw [← opT_symm_sum (opQ k (eBasis a)) (opT (eBasis b)) (a + 1 + k) hsupQ]
  have hsupT1 : ∀ x ≥ a + 1 + k + 1, opT (opQ k (eBasis a)) x = 0 := fun x hx =>
    opT_support (opQ k (eBasis a)) (a + k) (fun y hy => hsupQ y (by omega)) x (by omega)
  rw [← opT_symm_sum (opT (opQ k (eBasis a))) (eBasis b) (a + 1 + k + 1) hsupT1]
  have hcomm : opT (opT (opQ k (eBasis a))) = opQ k (opT (opT (eBasis a))) := by
    rw [← opQ_comm_opT, ← opQ_comm_opT]
  rw [hcomm]
  by_cases hb : b < a + 1 + k + 1 + 1
  · rw [Finset.sum_eq_single b]
    · simp [eBasis]
    · intro x _ hx; simp [eBasis, hx]
    · intro h; exact absurd (Finset.mem_range.mpr hb) h
  · have hzero : ∑ x ∈ Finset.range (a + 1 + k + 1 + 1),
        opQ k (opT (opT (eBasis a))) x * eBasis b x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxb : x ≠ b := by
        have := Finset.mem_range.mp hx
        omega
      simp [eBasis, hxb]
    rw [hzero]
    symm
    exact bandedA_eq_zero_of_gt k b a (by omega)

private lemma bandedA_eq_zero_of_lt (k a b : ℕ) (h : a + k + 2 < b) :
    bandedA k a b = 0 := by
  rw [bandedA_symm]
  exact bandedA_eq_zero_of_gt k b a h

private lemma bandedA_upper_diag (k a : ℕ) :
    bandedA k a (a + k + 2) = 1 := by
  rw [bandedA_symm]
  exact bandedA_diag k a

private lemma bandedA_apply_sum (k a B : ℕ) (v : ℕ → Polynomial ℤ) (hB : a + k + 2 < B) :
    ∑ b ∈ Finset.range B, bandedA k a b * v b = opQ k (opT (opT v)) a := by
  have hsymm : ∑ b ∈ Finset.range B, bandedA k a b * v b =
      ∑ b ∈ Finset.range (a + 1 + k + 1 + 1), opQ k (opT (opT (eBasis a))) b * v b := by
    have hle : a + 1 + k + 1 + 1 ≤ B := by omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [bandedA_symm]; rfl
    · intro b _ hb
      have hgt : a + k + 2 < b := by
        simp only [Finset.mem_range] at hb
        omega
      rw [bandedA_eq_zero_of_lt k a b hgt, zero_mul]
  rw [hsymm]
  have hcomm : opQ k (opT (opT (eBasis a))) = opT (opT (opQ k (eBasis a))) := by
    rw [opQ_comm_opT, opQ_comm_opT]
  rw [hcomm]
  have hA : ∀ x ≥ a + 1, eBasis a x = 0 := fun x hx => ite_eq_right_iff.mpr (fun h' => by omega)
  have hsupQ : ∀ x ≥ a + 1 + k, opQ k (eBasis a) x = 0 := fun x hx =>
    opQ_support k (eBasis a) a (fun y hy => ite_eq_right_iff.mpr (fun h' => by omega)) x (by omega)
  have hsupT1 : ∀ x ≥ a + 1 + k + 1, opT (opQ k (eBasis a)) x = 0 := fun x hx =>
    opT_support (opQ k (eBasis a)) (a + k) (fun y hy => hsupQ y (by omega)) x (by omega)
  rw [opT_symm_sum _ v (a + 1 + k + 1) hsupT1,
    opT_symm_sum _ (opT v) (a + 1 + k) hsupQ,
    opQ_symm_sum k (eBasis a) (opT (opT v)) (a + 1) hA]
  rw [Finset.sum_eq_single a]
  · simp [eBasis]
  · intro x _ hx; simp [eBasis, hx]
  · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha

private lemma motzkin_succ (r : ℕ) :
    ciglerMotzkinMoment (r + 1) = opT (ciglerMotzkinMoment r) := rfl

private lemma motzkin_eq_zero_of_gt : ∀ r k : ℕ, r < k → ciglerMotzkinMoment r k = 0 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    simp [ciglerMotzkinMoment, Nat.ne_of_gt hk]
  | succ r ih =>
    intro k hk
    rw [motzkin_succ]
    exact opT_support (ciglerMotzkinMoment r) r (fun a ha => ih a ha) k hk

private lemma motzkin_diag : ∀ r : ℕ, ciglerMotzkinMoment r r = 1 := by
  intro r
  induction r with
  | zero => simp [ciglerMotzkinMoment]
  | succ r ih =>
    rw [motzkin_succ, opT_top (ciglerMotzkinMoment r) r (fun a ha => motzkin_eq_zero_of_gt r a ha), ih]

private lemma motzkin_opT_iter (r : ℕ) (v : ℕ → Polynomial ℤ) :
    ∑ a ∈ Finset.range (r + 1), ciglerMotzkinMoment r a * v a =
      (opT^[r] v) 0 := by
  induction r generalizing v with
  | zero =>
    simp [ciglerMotzkinMoment]
  | succ r ih =>
    rw [motzkin_succ]
    have hsup : ∀ a ≥ r + 1, ciglerMotzkinMoment r a = 0 :=
      fun a ha => motzkin_eq_zero_of_gt r a (by omega)
    rw [opT_symm_sum (ciglerMotzkinMoment r) v (r + 1) hsup]
    rw [ih (opT v), Function.iterate_succ_apply]

private lemma motzkin_iter_apply (r : ℕ) :
    ciglerMotzkinMoment r = (opT^[r] (eBasis 0)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [motzkin_succ, ih, Function.iterate_succ_apply']

private lemma hankel_eq_bandedA_det (k N : ℕ) :
    ciglerShiftTwoHankel k N =
      (Matrix.of fun i j : Fin N => bandedA k i.val j.val).det := by
  let L : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
    Matrix.of fun i j => ciglerMotzkinMoment i.val j.val
  let A : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
    Matrix.of fun i j => bandedA k i.val j.val
  let H : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
    Matrix.of fun i j => ciglerMotzkinMoment (2 + i.val + j.val) k
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact motzkin_eq_zero_of_gt i.val j.val hij
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => motzkin_diag i.val
  have hfact : H = L * A * L.transpose := by
    ext i j
    simp only [H, L, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hrearr :
        ∑ x : Fin N, (∑ y : Fin N, ciglerMotzkinMoment i.val y.val * bandedA k y.val x.val) *
          ciglerMotzkinMoment j.val x.val =
        ∑ y : Fin N, ciglerMotzkinMoment i.val y.val *
          (∑ x : Fin N, bandedA k y.val x.val * ciglerMotzkinMoment j.val x.val) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hrearr]
    have hinner : ∀ y : Fin N,
        ∑ x : Fin N, bandedA k y.val x.val * ciglerMotzkinMoment j.val x.val =
          opQ k (opT (opT (ciglerMotzkinMoment j.val))) y.val := by
      intro y
      have hB : y.val + k + 2 < max N (y.val + k + 3) := by omega
      have h1 := bandedA_apply_sum k y.val (max N (y.val + k + 3)) (ciglerMotzkinMoment j.val) hB
      have hfin : ∑ x : Fin N, bandedA k y.val x.val * ciglerMotzkinMoment j.val x.val =
          ∑ x ∈ Finset.range N, bandedA k y.val x * ciglerMotzkinMoment j.val x :=
        Fin.sum_univ_eq_sum_range (fun x => bandedA k y.val x * ciglerMotzkinMoment j.val x) N
      rw [hfin, ← h1]
      rw [Finset.sum_subset (Finset.range_mono (le_max_left N (y.val + k + 3)))]
      intro x _ hx
      have hxN : N ≤ x := by
        simp only [Finset.mem_range] at hx
        omega
      rw [motzkin_eq_zero_of_gt j.val x (by omega), mul_zero]
    simp_rw [hinner]
    have houter : ∑ y : Fin N, ciglerMotzkinMoment i.val y.val *
        opQ k (opT (opT (ciglerMotzkinMoment j.val))) y.val =
        ∑ y ∈ Finset.range (i.val + 1), ciglerMotzkinMoment i.val y *
          opQ k (opT (opT (ciglerMotzkinMoment j.val))) y := by
      have hfin : ∑ y : Fin N, ciglerMotzkinMoment i.val y.val *
            opQ k (opT (opT (ciglerMotzkinMoment j.val))) y.val =
          ∑ y ∈ Finset.range N, ciglerMotzkinMoment i.val y *
            opQ k (opT (opT (ciglerMotzkinMoment j.val))) y :=
        Fin.sum_univ_eq_sum_range
          (fun y => ciglerMotzkinMoment i.val y * opQ k (opT (opT (ciglerMotzkinMoment j.val))) y) N
      rw [hfin]
      symm
      rw [Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ N))]
      intro x _ hx
      have hxi : i.val < x := by
        simp only [Finset.mem_range] at hx
        omega
      rw [motzkin_eq_zero_of_gt i.val x hxi, zero_mul]
    rw [houter, motzkin_opT_iter i.val]
    have hcomm_iter : ∀ (r : ℕ) (v : ℕ → Polynomial ℤ),
        opT^[r] (opQ k v) = opQ k (opT^[r] v) := by
      intro r
      induction r with
      | zero => intro v; rfl
      | succ r ih =>
        intro v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opQ_comm_opT]
    rw [hcomm_iter]
    have hcombine : opT^[i.val] (opT (opT (ciglerMotzkinMoment j.val))) =
        ciglerMotzkinMoment (2 + i.val + j.val) := by
      rw [motzkin_iter_apply j.val, motzkin_iter_apply (2 + i.val + j.val)]
      rw [show opT (opT (opT^[j.val] (eBasis 0))) = opT^[2] (opT^[j.val] (eBasis 0)) by rfl]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      congr 1; omega
    rw [hcombine]
    have h0 : opQ k (ciglerMotzkinMoment (2 + i.val + j.val)) 0 =
        ∑ a ∈ Finset.range 1, eBasis 0 a * opQ k (ciglerMotzkinMoment (2 + i.val + j.val)) a := by
      simp [eBasis]
    rw [h0, ← opQ_symm_sum k (eBasis 0) (ciglerMotzkinMoment (2 + i.val + j.val)) 1
      (fun a ha => ite_eq_right_iff.mpr (fun h' => by omega)), opQ_eBasis_zero]
    rw [Finset.sum_eq_single k]
    · simp [eBasis]
    · intro x _ hx; simp [eBasis, hx]
    · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
  change H.det = A.det
  rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]

-- Part 3: General kernel-bordering determinant identity

private lemma sign_finRotate_pow_cast {R : Type*} [CommRing R] (N d : ℕ) :
    ((Equiv.Perm.sign ((finRotate (N + d)) ^ d) : ℤ) : R) = (-1 : R) ^ (N * d) := by
  rw [map_pow, sign_finRotate]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  rw [← pow_mul]
  have hpar : (N + d - 1) * d % 2 = (N * d) % 2 := by
    have h1 : (N + d - 1) * d + d = N * d + d * d := by
      cases d with
      | zero => simp
      | succ d =>
        have : N + (d + 1) - 1 = N + d := by omega
        rw [this]; ring
    have hdd : d * d % 2 = d % 2 := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
        omega
      · have : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
        omega
    omega
  have hev : Even ((N + d - 1) * d) ↔ Even (N * d) := by
    simp only [Nat.even_iff, hpar]
  rcases Nat.even_or_odd (N * d) with h | h
  · rw [h.neg_one_pow, (hev.mpr h).neg_one_pow]
  · rw [h.neg_one_pow]
    have h' : Odd ((N + d - 1) * d) := by
      rwa [← Nat.not_even_iff_odd, hev, Nat.not_even_iff_odd]
    rw [h'.neg_one_pow]

private lemma finRotate_pow_val (n r : ℕ) (y : Fin n) :
    (((finRotate n) ^ r) y).val = (y.val + r) % n := by
  induction r with
  | zero =>
    simp [Nat.mod_eq_of_lt y.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
    cases n with
    | zero => exact y.elim0
    | succ n =>
      rw [Fin.val_add, ih]
      simp only [Fin.val_one']
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma finRotate_pow_apply (N d : ℕ) (x : Fin (N + d)) :
    (((finRotate (N + d)) ^ d) x).val =
      if x.val < N then x.val + d else x.val - N := by
  rw [finRotate_pow_val]
  by_cases h : x.val < N
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    have h1 : x.val + d = (N + d) + (x.val - N) := by omega
    rw [h1, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma kernel_bordering {R : Type*} [CommRing R] (N d : ℕ)
    (M : Matrix (Fin N) (Fin (N + d)) R)
    (W : Matrix (Fin (N + d)) (Fin d) R)
    (hU_zero : ∀ (i j : Fin N), i.val < j.val → M i ⟨j.val + d, by omega⟩ = 0)
    (hU_diag : ∀ (i : Fin N), M i ⟨i.val + d, by omega⟩ = 1)
    (hker : M * W = 0) :
    (-1 : R) ^ (N * d) * (Matrix.of fun i j : Fin d => W ⟨N + i.val, by omega⟩ j).det =
      (Matrix.of fun i j : Fin N => M i ⟨j.val, by omega⟩).det *
        (Matrix.of fun i j : Fin d => W ⟨i.val, by omega⟩ j).det := by
  let e : Fin N ⊕ Fin d ≃ Fin (N + d) := finSumFinEquiv
  let e2 : Fin d ⊕ Fin N ≃ Fin (N + d) := finSumFinEquiv.trans (finCongr (Nat.add_comm d N))
  let H : Matrix (Fin N ⊕ Fin d) (Fin (N + d)) R := Matrix.of fun r c =>
    match r with
    | Sum.inl i => M i c
    | Sum.inr j => if c.val = j.val then 1 else 0
  let V : Matrix (Fin (N + d)) (Fin N ⊕ Fin d) R := Matrix.of fun r c =>
    match c with
    | Sum.inl j => if r.val = j.val then 1 else 0
    | Sum.inr j => W r j
  let Hsq : Matrix (Fin N ⊕ Fin d) (Fin N ⊕ Fin d) R := Matrix.submatrix H id e
  let Vsq : Matrix (Fin N ⊕ Fin d) (Fin N ⊕ Fin d) R := Matrix.submatrix V e id
  have hHV_mul : Hsq * Vsq = H * V := by
    ext r c
    simp only [Hsq, Vsq, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e (fun y => H r y * V y c)
  have hHV_blocks : H * V = Matrix.fromBlocks
      (Matrix.of fun i j : Fin N => M i ⟨j.val, by omega⟩)
      0
      (Matrix.of fun (j : Fin d) (i : Fin N) => if i.val = j.val then 1 else 0)
      (Matrix.of fun i j : Fin d => W ⟨i.val, by omega⟩ j) := by
    ext r c
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        simp only [H, V, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
        · simp
        · intro y _ hy
          have hne : y.val ≠ j.val := fun h => hy (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr j =>
        simp only [H, V, Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.of_apply]
        exact congrFun (congrFun hker i) j
    | inr i =>
      cases c with
      | inl j =>
        simp only [H, V, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
        · simp [eq_comm]
        · intro y _ hy
          have hne : y.val ≠ j.val := fun h => hy (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr j =>
        simp only [H, V, Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro y _ hy
          have hne : y.val ≠ i.val := fun h => hy (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hHV_det : (Hsq * Vsq).det =
      (Matrix.of fun i j : Fin N => M i ⟨j.val, by omega⟩).det *
        (Matrix.of fun i j : Fin d => W ⟨i.val, by omega⟩ j).det := by
    rw [hHV_mul, hHV_blocks, Matrix.det_fromBlocks_zero₁₂]
  have hV_blocks : Vsq = Matrix.fromBlocks
      (1 : Matrix (Fin N) (Fin N) R)
      (Matrix.of fun (i : Fin N) (j : Fin d) => W ⟨i.val, by omega⟩ j)
      0
      (Matrix.of fun i j : Fin d => W ⟨N + i.val, by omega⟩ j) := by
    ext r c
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        simp [Vsq, V, e, Matrix.one_apply, Fin.ext_iff]
      | inr j =>
        simp only [Vsq, V, e, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, finSumFinEquiv_apply_left]
        rfl
    | inr i =>
      cases c with
      | inl j =>
        simp only [Vsq, V, e, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, Matrix.of_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
        have hne : N + i.val ≠ j.val := by omega
        simp [hne]
      | inr j =>
        simp only [Vsq, V, e, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
        rfl
  have hV_det : Vsq.det = (Matrix.of fun i j : Fin d => W ⟨N + i.val, by omega⟩ j).det := by
    rw [hV_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let σ : Fin N ⊕ Fin d ≃ Fin d ⊕ Fin N := Equiv.sumComm (Fin N) (Fin d)
  let Hperm : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) R := Matrix.submatrix H σ.symm e2
  have hHperm_blocks : Hperm = Matrix.fromBlocks
      (1 : Matrix (Fin d) (Fin d) R)
      0
      (Matrix.of fun (i : Fin N) (j : Fin d) => M i ⟨j.val, by omega⟩)
      (Matrix.of fun (i j : Fin N) => M i ⟨j.val + d, by omega⟩) := by
    ext r c
    cases r with
    | inl j =>
      cases c with
      | inl c =>
        simp [Hperm, H, σ, e2, Matrix.one_apply, Fin.ext_iff, eq_comm]
      | inr c =>
        simp only [Hperm, H, σ, e2, Matrix.submatrix_apply, Equiv.sumComm_symm,
          Equiv.sumComm_apply, Sum.swap_inl, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.val_cast, Fin.val_natAdd, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, Matrix.of_apply]
        have hne : d + c.val ≠ j.val := by omega
        simp [hne]
    | inr i =>
      cases c with
      | inl c =>
        simp only [Hperm, H, σ, e2, Matrix.submatrix_apply, Equiv.sumComm_symm,
          Equiv.sumComm_apply, Sum.swap_inr, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        rfl
      | inr c =>
        simp only [Hperm, H, σ, e2, Matrix.submatrix_apply, Equiv.sumComm_symm,
          Equiv.sumComm_apply, Sum.swap_inr, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        congr 1; exact Fin.ext (by simp [Nat.add_comm])
  have hU_tri : (Matrix.of fun i j : Fin N => M i ⟨j.val + d, by omega⟩).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hU_zero i j hij
  have hU_det : (Matrix.of fun i j : Fin N => M i ⟨j.val + d, by omega⟩).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hU_tri]
    refine Finset.prod_eq_one fun i _ => hU_diag i
  have hHperm_det : Hperm.det = 1 := by
    rw [hHperm_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, hU_det, one_mul]
  let τ : Equiv.Perm (Fin (N + d)) := (finRotate (N + d)) ^ d
  have hτ_eq : ∀ x : Fin N ⊕ Fin d, e2 (σ x) = τ (e x) := by
    intro x
    apply Fin.ext
    rw [finRotate_pow_apply]
    cases x with
    | inl i =>
      simp only [σ, e2, e, Equiv.sumComm_apply, Sum.swap_inl, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, i.isLt, ↓reduceIte]
      omega
    | inr j =>
      simp only [σ, e2, e, Equiv.sumComm_apply, Sum.swap_inr, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      have hnot : ¬ (N + j.val < N) := by omega
      simp only [hnot, ↓reduceIte]
      omega
  have hHsq_eq : Matrix.reindex e e Hsq =
      Matrix.submatrix (Matrix.reindex e2 e2 Hperm) τ id := by
    ext r c
    simp only [Hsq, Hperm, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
    congr 1
    · have h1 : σ.symm (e2.symm (τ r)) = e.symm r := by
        apply σ.injective
        rw [Equiv.apply_symm_apply]
        apply e2.injective
        rw [Equiv.apply_symm_apply, hτ_eq, Equiv.apply_symm_apply]
      exact h1.symm
    · simp
  have hHsq_det : Hsq.det = (-1 : R) ^ (N * d) := by
    have h1 : (Matrix.reindex e e Hsq).det = Hsq.det := Matrix.det_reindex_self e Hsq
    have h2 : (Matrix.reindex e2 e2 Hperm).det = Hperm.det := Matrix.det_reindex_self e2 Hperm
    rw [← h1, hHsq_eq, Matrix.det_permute, h2, hHperm_det, mul_one]
    exact sign_finRotate_pow_cast N d
  rw [← hHsq_det, ← hV_det, ← Matrix.det_mul, hHV_det]

-- Part 4: The k + 2 explicit kernel vectors eVec, uVec, wVec

private noncomputable def eVecZ (k a : ℕ) (z : ℤ) : Polynomial ℤ :=
  if z % (2 * (k + 1 : ℤ)) = (a : ℤ) then 1
  else if z % (2 * (k + 1 : ℤ)) = (2 * k - a : ℤ) then -1
  else 0

private noncomputable def eVec (k a m : ℕ) : Polynomial ℤ :=
  eVecZ k a (m : ℤ)

private lemma eVecZ_neg_one (k a : ℕ) (ha : a < k) : eVecZ k a (-1) = 0 := by
  unfold eVecZ
  have hmod : (-1 : ℤ) % (2 * (k + 1 : ℤ)) = 2 * k + 1 := by
    have h1 : (-1 : ℤ) = (-1) * (2 * (k + 1 : ℤ)) + (2 * k + 1) := by ring
    rw [h1, Int.mul_add_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma eVecZ_odd (k a : ℕ) (ha : a < k) (z : ℤ) :
    eVecZ k a (-2 - z) = - eVecZ k a z := by
  unfold eVecZ
  set P : ℤ := 2 * (k + 1 : ℤ) with hP
  have hPpos : 0 < P := by omega
  set r : ℤ := z % P with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hrP : r < P := Int.emod_lt_of_pos z hPpos
  have hmod : (-2 - z) % P = if r = P - 1 then P - 1 else P - 2 - r := by
    have hz : z = P * (z / P) + r := (Int.mul_ediv_add_emod z P).symm
    have h1 : -2 - z = P * (-(z / P)) + (-2 - r) := by linarith
    rw [h1, Int.mul_add_emod_self_left]
    split_ifs with hr1
    · have h2 : -2 - r = P * (-2) + (P - 1) := by linarith
      rw [h2, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h2 : -2 - r = P * (-1) + (P - 2 - r) := by ring
      rw [h2, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  all_goals ring

private noncomputable def opJZ (f : ℤ → Polynomial ℤ) (z : ℤ) : Polynomial ℤ :=
  f (z - 1) + f (z + 1)

private noncomputable def opQZ : ℕ → (ℤ → Polynomial ℤ) → (ℤ → Polynomial ℤ)
  | 0, f => f
  | 1, f => opJZ f
  | r + 2, f => fun z => opJZ (opQZ (r + 1) f) z - opQZ r f z

private lemma opQZ_odd (r : ℕ) (f : ℤ → Polynomial ℤ)
    (hf : ∀ z : ℤ, f (-2 - z) = - f z) :
    ∀ z : ℤ, opQZ r f (-2 - z) = - opQZ r f z := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => exact hf
    | 1 =>
      intro z
      change f (-2 - z - 1) + f (-2 - z + 1) = -(f (z - 1) + f (z + 1))
      have h1 : -2 - z - 1 = -2 - (z + 1) := by ring
      have h2 : -2 - z + 1 = -2 - (z - 1) := by ring
      rw [h1, h2, hf (z + 1), hf (z - 1)]
      ring
    | r + 2 =>
      intro z
      change opJZ (opQZ (r + 1) f) (-2 - z) - opQZ r f (-2 - z) =
        -(opJZ (opQZ (r + 1) f) z - opQZ r f z)
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      unfold opJZ
      have h1 : -2 - z - 1 = -2 - (z + 1) := by ring
      have h2 : -2 - z + 1 = -2 - (z - 1) := by ring
      rw [h1, h2, ih1 (z + 1), ih1 (z - 1), ih0 z]
      ring

private lemma opQZ_eq_opQ (r : ℕ) (f : ℤ → Polynomial ℤ)
    (hf : ∀ z : ℤ, f (-2 - z) = - f z) (hf1 : f (-1) = 0) :
    ∀ m : ℕ, opQZ r f (m : ℤ) = opQ r (fun n => f (n : ℤ)) m := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => intro m; rfl
    | 1 =>
      intro m
      cases m with
      | zero =>
        change f (0 - 1) + f (0 + 1) = (if 0 = 0 then 0 else f ((0 - 1 : ℕ) : ℤ)) + f (1 : ℤ)
        simp [hf1]
      | succ m =>
        change f (((m + 1 : ℕ) : ℤ) - 1) + f (((m + 1 : ℕ) : ℤ) + 1) =
          (if m + 1 = 0 then 0 else f (m : ℤ)) + f ((m + 2 : ℕ) : ℤ)
        have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2]
        simp
    | r + 2 =>
      intro m
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hodd1 := opQZ_odd (r + 1) f hf
      have hf1' : opQZ (r + 1) f (-1) = 0 := by
        have h := hodd1 (-1)
        have h' : (-2 - (-1) : ℤ) = -1 := by norm_num
        rw [h'] at h
        have h2 : (2 : Polynomial ℤ) * opQZ (r + 1) f (-1) = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      change opJZ (opQZ (r + 1) f) (m : ℤ) - opQZ r f (m : ℤ) =
        opJ (opQ (r + 1) (fun n => f (n : ℤ))) m - opQ r (fun n => f (n : ℤ)) m
      rw [ih0 m]
      congr 1
      cases m with
      | zero =>
        unfold opJZ opJ
        have h1 : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
        have h2 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
        rw [h1, h2, hf1', ih1 1]
        simp
      | succ m =>
        unfold opJZ opJ
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2, ih1 m, ih1 (m + 2)]

private lemma opQZ_sum_formula (r : ℕ) (f : ℤ → Polynomial ℤ) :
    ∀ z : ℤ, opQZ r f z = ∑ j ∈ Finset.range (r + 1), f (z + (r : ℤ) - 2 * (j : ℤ)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro z
    match r with
    | 0 => simp [opQZ]
    | 1 =>
      simp only [opQZ, opJZ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [add_comm]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    | r + 2 =>
      change opJZ (opQZ (r + 1) f) z - opQZ r f z =
        ∑ j ∈ Finset.range (r + 3), f (z + ((r + 2 : ℕ) : ℤ) - 2 * (j : ℤ))
      unfold opJZ
      rw [ih (r + 1) (by omega) (z - 1), ih (r + 1) (by omega) (z + 1), ih r (by omega) z]
      have h1 : ∑ j ∈ Finset.range (r + 2), f (z + 1 + ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
          ∑ j ∈ Finset.range (r + 2), f (z + ((r + 2 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      have h2 : ∑ j ∈ Finset.range (r + 2), f (z - 1 + ((r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
          (∑ j ∈ Finset.range (r + 1), f (z + (r : ℤ) - 2 * (j : ℤ))) +
          f (z + ((r + 2 : ℕ) : ℤ) - 2 * ((r + 2 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [h1, h2]
      have h3 : ∑ j ∈ Finset.range (r + 3), f (z + ((r + 2 : ℕ) : ℤ) - 2 * (j : ℤ)) =
          (∑ j ∈ Finset.range (r + 2), f (z + ((r + 2 : ℕ) : ℤ) - 2 * (j : ℤ))) +
          f (z + ((r + 2 : ℕ) : ℤ) - 2 * ((r + 2 : ℕ) : ℤ)) := Finset.sum_range_succ _ (r + 2)
      rw [h3]
      ring

private lemma opQ_eVec_eq_zero (k a : ℕ) (ha : a < k) (m : ℕ) :
    opQ k (eVec k a) m = 0 := by
  have h1 := opQZ_eq_opQ k (eVecZ k a) (eVecZ_odd k a ha) (eVecZ_neg_one k a ha) m
  change opQ k (fun n => eVecZ k a (n : ℤ)) m = 0
  rw [← h1, opQZ_sum_formula]
  set P : ℤ := 2 * (k + 1 : ℤ) with hP
  have hPpos : 0 < P := by omega
  set S : ℤ := (m : ℤ) + (k : ℤ) with hS
  by_cases hpar : S % 2 = (a : ℤ) % 2
  · have hdiff1 : (S - (a : ℤ)) % P % 2 = 0 := by
      have h2div : (2 : ℤ) ∣ P := ⟨k + 1, by omega⟩
      have : (S - (a : ℤ)) % P % 2 = (S - (a : ℤ)) % 2 := Int.emod_emod_of_dvd _ h2div
      rw [this]; omega
    have hdiff2 : (S - (2 * (k : ℤ) - (a : ℤ))) % P % 2 = 0 := by
      have h2div : (2 : ℤ) ∣ P := ⟨k + 1, by omega⟩
      have : (S - (2 * (k : ℤ) - (a : ℤ))) % P % 2 = (S - (2 * (k : ℤ) - (a : ℤ))) % 2 :=
        Int.emod_emod_of_dvd _ h2div
      rw [this]; omega
    let j1 : ℕ := (((S - (a : ℤ)) % P) / 2).toNat
    let j2 : ℕ := (((S - (2 * (k : ℤ) - (a : ℤ))) % P) / 2).toNat
    have hj1_lt : j1 < k + 1 := by
      have hlt : (S - (a : ℤ)) % P < 2 * (k + 1 : ℤ) := Int.emod_lt_of_pos (S - (a : ℤ)) hPpos
      have hnn : 0 ≤ (S - (a : ℤ)) % P := Int.emod_nonneg (S - (a : ℤ)) hPpos.ne'
      have h1 : ((S - (a : ℤ)) % P) / 2 < (k + 1 : ℤ) := Int.ediv_lt_of_lt_mul (by norm_num) (by linarith)
      have h2 : 0 ≤ ((S - (a : ℤ)) % P) / 2 := Int.ediv_nonneg hnn (by norm_num)
      dsimp [j1]; omega
    have hj2_lt : j2 < k + 1 := by
      have hlt : (S - (2 * (k : ℤ) - (a : ℤ))) % P < 2 * (k + 1 : ℤ) :=
        Int.emod_lt_of_pos (S - (2 * (k : ℤ) - (a : ℤ))) hPpos
      have hnn : 0 ≤ (S - (2 * (k : ℤ) - (a : ℤ))) % P :=
        Int.emod_nonneg (S - (2 * (k : ℤ) - (a : ℤ))) hPpos.ne'
      have h1 : ((S - (2 * (k : ℤ) - (a : ℤ))) % P) / 2 < (k + 1 : ℤ) :=
        Int.ediv_lt_of_lt_mul (by norm_num) (by linarith)
      have h2 : 0 ≤ ((S - (2 * (k : ℤ) - (a : ℤ))) % P) / 2 := Int.ediv_nonneg hnn (by norm_num)
      dsimp [j2]; omega
    have hj1_mod : (S - 2 * (j1 : ℤ)) % P = (a : ℤ) := by
      have h2j1 : 2 * (j1 : ℤ) = (S - (a : ℤ)) % P := by
        have hnn := Int.emod_nonneg (S - (a : ℤ)) hPpos.ne'
        have hnn2 : 0 ≤ ((S - (a : ℤ)) % P) / 2 := Int.ediv_nonneg hnn (by norm_num)
        have hmul2 := Int.mul_ediv_add_emod ((S - (a : ℤ)) % P) 2
        rw [hdiff1, add_zero] at hmul2
        dsimp [j1]
        rw [Int.toNat_of_nonneg hnn2]
        exact hmul2
      have hdiv : P ∣ (S - 2 * (j1 : ℤ)) - (a : ℤ) := by
        rw [h2j1]
        have := Int.mul_ediv_add_emod (S - (a : ℤ)) P
        exact ⟨(S - (a : ℤ)) / P, by linarith⟩
      obtain ⟨q, hq⟩ := hdiv
      have heq : S - 2 * (j1 : ℤ) = P * q + (a : ℤ) := by linarith
      rw [heq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hj2_mod : (S - 2 * (j2 : ℤ)) % P = 2 * (k : ℤ) - (a : ℤ) := by
      have h2j2 : 2 * (j2 : ℤ) = (S - (2 * (k : ℤ) - (a : ℤ))) % P := by
        have hnn := Int.emod_nonneg (S - (2 * (k : ℤ) - (a : ℤ))) hPpos.ne'
        have hnn2 : 0 ≤ ((S - (2 * (k : ℤ) - (a : ℤ))) % P) / 2 := Int.ediv_nonneg hnn (by norm_num)
        have hmul2 := Int.mul_ediv_add_emod ((S - (2 * (k : ℤ) - (a : ℤ))) % P) 2
        rw [hdiff2, add_zero] at hmul2
        dsimp [j2]
        rw [Int.toNat_of_nonneg hnn2]
        exact hmul2
      have hdiv : P ∣ (S - 2 * (j2 : ℤ)) - (2 * (k : ℤ) - (a : ℤ)) := by
        rw [h2j2]
        have := Int.mul_ediv_add_emod (S - (2 * (k : ℤ) - (a : ℤ))) P
        exact ⟨(S - (2 * (k : ℤ) - (a : ℤ))) / P, by linarith⟩
      obtain ⟨q, hq⟩ := hdiv
      have heq : S - 2 * (j2 : ℤ) = P * q + (2 * (k : ℤ) - (a : ℤ)) := by linarith
      rw [heq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hj12 : j1 ≠ j2 := by
      intro heq
      rw [heq] at hj1_mod
      rw [hj1_mod] at hj2_mod
      omega
    have hother : ∀ j ∈ Finset.range (k + 1), j ≠ j1 → j ≠ j2 →
        eVecZ k a (S - 2 * (j : ℤ)) = 0 := by
      intro j hj hne1 hne2
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      unfold eVecZ
      have h1 : (S - 2 * (j : ℤ)) % P ≠ (a : ℤ) := by
        intro h
        have hdvd : P ∣ 2 * ((j : ℤ) - (j1 : ℤ)) := by
          have hsub : (S - 2 * (j1 : ℤ)) % P = (S - 2 * (j : ℤ)) % P := by rw [hj1_mod, h]
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hsub
          have : (S - 2 * (j1 : ℤ)) - (S - 2 * (j : ℤ)) = 2 * ((j : ℤ) - (j1 : ℤ)) := by ring
          rw [this] at hsub
          exact Int.dvd_of_emod_eq_zero hsub
        obtain ⟨q, hq⟩ := hdvd
        have hqeq : (k + 1 : ℤ) * q = (j : ℤ) - (j1 : ℤ) := by linarith
        have hq0 : q = 0 := by
          by_contra hqne
          have h1' : (k + 1 : ℤ) ≤ |(k + 1 : ℤ) * q| := by
            rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < k + 1)]
            have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
            nlinarith
          have h2' : |(j : ℤ) - (j1 : ℤ)| < (k + 1 : ℤ) := by
            rw [abs_lt]; omega
          rw [hqeq] at h1'; linarith
        rw [hq0, mul_zero] at hqeq; omega
      have h2 : (S - 2 * (j : ℤ)) % P ≠ 2 * (k : ℤ) - (a : ℤ) := by
        intro h
        have hdvd : P ∣ 2 * ((j : ℤ) - (j2 : ℤ)) := by
          have hsub : (S - 2 * (j2 : ℤ)) % P = (S - 2 * (j : ℤ)) % P := by rw [hj2_mod, h]
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hsub
          have : (S - 2 * (j2 : ℤ)) - (S - 2 * (j : ℤ)) = 2 * ((j : ℤ) - (j2 : ℤ)) := by ring
          rw [this] at hsub
          exact Int.dvd_of_emod_eq_zero hsub
        obtain ⟨q, hq⟩ := hdvd
        have hqeq : (k + 1 : ℤ) * q = (j : ℤ) - (j2 : ℤ) := by linarith
        have hq0 : q = 0 := by
          by_contra hqne
          have h1' : (k + 1 : ℤ) ≤ |(k + 1 : ℤ) * q| := by
            rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < k + 1)]
            have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
            nlinarith
          have h2' : |(j : ℤ) - (j2 : ℤ)| < (k + 1 : ℤ) := by
            rw [abs_lt]; omega
          rw [hqeq] at h1'; linarith
        rw [hq0, mul_zero] at hqeq; omega
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' h1),
        ite_eq_right_iff.mpr (fun h' => absurd h' h2)]
    have hsplit : ∑ j ∈ Finset.range (k + 1), eVecZ k a (S - 2 * (j : ℤ)) =
        eVecZ k a (S - 2 * (j1 : ℤ)) + eVecZ k a (S - 2 * (j2 : ℤ)) := by
      have hsub : ({j1, j2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hj12]
      · intro j hj hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother j hj hnot.1 hnot.2
    rw [hsplit]
    unfold eVecZ
    rw [hj1_mod, hj2_mod, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    ring
  · refine Finset.sum_eq_zero fun j _ => ?_
    unfold eVecZ
    have h2div : (2 : ℤ) ∣ P := ⟨k + 1, by omega⟩
    have hmod2 : (S - 2 * (j : ℤ)) % P % 2 = S % 2 := by
      rw [Int.emod_emod_of_dvd _ h2div]; omega
    have h1 : (S - 2 * (j : ℤ)) % P ≠ (a : ℤ) := by
      intro h; apply hpar; rw [← hmod2, h]
    have h2 : (S - 2 * (j : ℤ)) % P ≠ 2 * (k : ℤ) - (a : ℤ) := by
      intro h; apply hpar; rw [← hmod2, h]; omega
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h1),
      ite_eq_right_iff.mpr (fun h' => absurd h' h2)]

private noncomputable def uVec (m : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ m * chebQ m

private lemma opT_uVec_eq_zero (m : ℕ) : opT uVec m = 0 := by
  cases m with
  | zero =>
    unfold opT uVec
    simp [chebQ]
  | succ m =>
    unfold opT uVec
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hrec : chebQ (m + 2) = Polynomial.X * chebQ (m + 1) - chebQ m := rfl
    rw [hrec]
    ring

private noncomputable def wVec : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => -Polynomial.X * wVec (m + 1) - wVec m + uVec (m + 1)

private lemma opT_wVec_eq_uVec (m : ℕ) : opT wVec m = uVec m := by
  cases m with
  | zero =>
    unfold opT wVec uVec
    simp [chebQ]
  | succ m =>
    unfold opT
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hrec : wVec (m + 2) = -Polynomial.X * wVec (m + 1) - wVec m + uVec (m + 1) := rfl
    rw [hrec]
    ring

private lemma opQ_opT2_eVec (k a : ℕ) (ha : a < k) :
    opQ k (opT (opT (eVec k a))) = fun _ => 0 := by
  rw [opQ_comm_opT, opQ_comm_opT]
  have h0 : opQ k (eVec k a) = fun _ => 0 := funext (opQ_eVec_eq_zero k a ha)
  rw [h0, opT_zero, opT_zero]

private lemma opQ_opT2_uVec (k : ℕ) :
    opQ k (opT (opT uVec)) = fun _ => 0 := by
  have h0 : opT uVec = fun _ => 0 := funext opT_uVec_eq_zero
  rw [h0, opT_zero, opQ_zero]

private lemma opQ_opT2_wVec (k : ℕ) :
    opQ k (opT (opT wVec)) = fun _ => 0 := by
  have h1 : opT wVec = uVec := funext opT_wVec_eq_uVec
  have h2 : opT uVec = fun _ => 0 := funext opT_uVec_eq_zero
  rw [h1, h2, opQ_zero]

-- Part 5: Evaluating W_first.det and W_bot.det

private noncomputable def Wmat (k N : ℕ) : Matrix (Fin (N + (k + 2))) (Fin (k + 2)) (Polynomial ℤ) :=
  Matrix.of fun i j =>
    if j.val < k then eVec k j.val i.val
    else if j.val = k then uVec i.val
    else wVec i.val

private lemma M_mul_Wmat_eq_zero (k N : ℕ) :
    (Matrix.of fun (i : Fin N) (j : Fin (N + (k + 2))) => bandedA k i.val j.val) * Wmat k N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Wmat]
  have hB : i.val + k + 2 < N + (k + 2) := by omega
  by_cases hj1 : j.val < k
  · simp only [hj1, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun x => bandedA k i.val x * eVec k j.val x) (N + (k + 2))]
    rw [bandedA_apply_sum k i.val (N + (k + 2)) (eVec k j.val) hB, opQ_opT2_eVec k j.val hj1]
  · simp only [hj1, ↓reduceIte]
    by_cases hj2 : j.val = k
    · simp only [hj2, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun x => bandedA k i.val x * uVec x) (N + (k + 2))]
      rw [bandedA_apply_sum k i.val (N + (k + 2)) uVec hB, opQ_opT2_uVec k]
    · simp only [hj2, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun x => bandedA k i.val x * wVec x) (N + (k + 2))]
      rw [bandedA_apply_sum k i.val (N + (k + 2)) wVec hB, opQ_opT2_wVec k]

private lemma eVec_lt_k (k a m : ℕ) (ha : a < k) (hm : m < k) :
    eVec k a m = if m = a then 1 else 0 := by
  unfold eVec eVecZ
  have hmod : (m : ℤ) % (2 * (k + 1 : ℤ)) = (m : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  by_cases h : m = a
  · subst h; simp
  · have h1 : (m : ℤ) ≠ (a : ℤ) := by omega
    have h2 : (m : ℤ) ≠ 2 * (k : ℤ) - (a : ℤ) := by omega
    simp [h, h1, h2]

private lemma eVec_eq_k (k a : ℕ) (ha : a < k) : eVec k a k = 0 := by
  unfold eVec eVecZ
  have hmod : (k : ℤ) % (2 * (k + 1 : ℤ)) = (k : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma eVec_gt_k (k a m : ℕ) (ha : a < k) (hm1 : k < m) (hm2 : m ≤ 2 * k) :
    eVec k a m = if m = 2 * k - a then -1 else 0 := by
  unfold eVec eVecZ
  have hmod : (m : ℤ) % (2 * (k + 1 : ℤ)) = (m : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  have h1 : (m : ℤ) ≠ (a : ℤ) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
  by_cases h : m = 2 * k - a
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn)]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun hp => absurd hp h)]

private lemma eVec_shift (k a m : ℕ) (ha : a < k) :
    eVec k a (m + (k + 1)) = - eVec k (k - 1 - a) m := by
  unfold eVec eVecZ
  set P : ℤ := 2 * (k + 1 : ℤ) with hP
  have hPpos : 0 < P := by omega
  set r : ℤ := (m : ℤ) % P with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg (m : ℤ) (by omega)
  have hrP : r < P := Int.emod_lt_of_pos (m : ℤ) hPpos
  have hmod : ((m + (k + 1) : ℕ) : ℤ) % P =
      if r < (k + 1 : ℤ) then r + (k + 1 : ℤ) else r - (k + 1 : ℤ) := by
    have hm : (m : ℤ) = P * ((m : ℤ) / P) + r := (Int.mul_ediv_add_emod (m : ℤ) P).symm
    have hcast : ((m + (k + 1) : ℕ) : ℤ) = P * ((m : ℤ) / P) + (r + (k + 1 : ℤ)) := by
      push_cast; linarith
    rw [hcast, Int.mul_add_emod_self_left]
    split_ifs with hlt
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h2 : r + (k + 1 : ℤ) = P * 1 + (r - (k + 1 : ℤ)) := by omega
      rw [h2, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split_ifs <;> try omega
  all_goals ring

private lemma uVec_add_two (m : ℕ) :
    uVec m + uVec (m + 2) = -Polynomial.X * uVec (m + 1) := by
  have h := opT_uVec_eq_zero (m + 1)
  unfold opT at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
  linear_combination h

private lemma wVec_add_two (m : ℕ) :
    wVec m + wVec (m + 2) = uVec (m + 1) - Polynomial.X * wVec (m + 1) := by
  have h := opT_wVec_eq_uVec (m + 1)
  unfold opT at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
  linear_combination h

private lemma W_first_det (k N : ℕ) (hk : 0 < k) :
    (Matrix.of fun i j : Fin (k + 2) => Wmat k N ⟨i.val, by omega⟩ j).det = chebQ k ^ 2 := by
  let A0 : Matrix (Fin (k + 2)) (Fin (k + 2)) (Polynomial ℤ) :=
    Matrix.of fun i j => Wmat k N ⟨i.val, by omega⟩ j
  let rLast : Fin (k + 2) := ⟨k + 1, by omega⟩
  let rKm1 : Fin (k + 2) := ⟨k - 1, by omega⟩
  have hne : rLast ≠ rKm1 := by
    intro h; have := congrArg Fin.val h; dsimp [rLast, rKm1] at this; omega
  let A1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (Polynomial ℤ) :=
    A0.updateRow rLast (A0 rLast + (1 : Polynomial ℤ) • A0 rKm1)
  have hdet1 : A1.det = A0.det := Matrix.det_updateRow_add_smul_self A0 hne 1
  rw [← hdet1]
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  have hreidx : A1.det = (Matrix.reindex e.symm e.symm A1).det :=
    (Matrix.det_reindex_self e.symm A1).symm
  rw [hreidx]
  have hblocks : Matrix.reindex e.symm e.symm A1 = Matrix.fromBlocks
      (1 : Matrix (Fin k) (Fin k) (Polynomial ℤ))
      (Matrix.of fun (i : Fin k) (j : Fin 2) => if j.val = 0 then uVec i.val else wVec i.val)
      0
      (Matrix.of fun (i j : Fin 2) =>
        if i.val = 0 then (if j.val = 0 then uVec k else wVec k)
        else (if j.val = 0 then uVec (k + 1) + uVec (k - 1) else wVec (k + 1) + wVec (k - 1))) := by
    apply Matrix.ext; intro r c
    simp only [Matrix.reindex_apply, Equiv.symm_symm]
    cases r with
    | inl i =>
      have hi_ne : e (Sum.inl i) ≠ rLast := by
        intro h; have := congrArg Fin.val h; dsimp [e, rLast] at this; omega
      cases c with
      | inl j =>
        rw [Matrix.submatrix_apply, show A1 (e (Sum.inl i)) (e (Sum.inl j)) = A0 (e (Sum.inl i)) (e (Sum.inl j)) by
          dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
        simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_left, Fin.val_castAdd,
          j.isLt, ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.ext_iff]
        exact eVec_lt_k k j.val i.val j.isLt i.isLt
      | inr j =>
        rw [Matrix.submatrix_apply, show A1 (e (Sum.inl i)) (e (Sum.inr j)) = A0 (e (Sum.inl i)) (e (Sum.inr j)) by
          dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
        simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.val_castAdd, Fin.val_natAdd, Matrix.fromBlocks_apply₁₂]
        have hnotlt : ¬ k + j.val < k := by omega
        simp only [hnotlt, ↓reduceIte]
        fin_cases j <;> simp
    | inr i =>
      fin_cases i
      · have hi_ne : e (Sum.inr 0) ≠ rLast := by
          intro h; have := congrArg Fin.val h; dsimp [e, rLast] at this; omega
        cases c with
        | inl j =>
          change A1 (e (Sum.inr 0)) (e (Sum.inl j)) = 0
          rw [show A1 (e (Sum.inr 0)) (e (Sum.inl j)) = A0 (e (Sum.inr 0)) (e (Sum.inl j)) by
            dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
          simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
            Fin.val_natAdd, Fin.val_castAdd, j.isLt, ↓reduceIte, Fin.val_zero, add_zero]
          exact eVec_eq_k k j.val j.isLt
        | inr j =>
          change A1 (e (Sum.inr 0)) (e (Sum.inr j)) = if j.val = 0 then uVec k else wVec k
          rw [show A1 (e (Sum.inr 0)) (e (Sum.inr j)) = A0 (e (Sum.inr 0)) (e (Sum.inr j)) by
            dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
          simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_right, Fin.val_natAdd,
            Fin.val_zero, add_zero]
          have hnotlt : ¬ k + j.val < k := by omega
          simp only [hnotlt, ↓reduceIte]
          fin_cases j <;> simp
      · have hi_eq : e (Sum.inr 1) = rLast := Fin.ext (by simp [e, rLast])
        cases c with
        | inl j =>
          change A1 (e (Sum.inr 1)) (e (Sum.inl j)) = 0
          rw [hi_eq, show A1 rLast (e (Sum.inl j)) = A0 rLast (e (Sum.inl j)) + A0 rKm1 (e (Sum.inl j)) by
            dsimp only [A1]; rw [Matrix.updateRow_self]; simp]
          simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_left, Fin.val_castAdd,
            j.isLt, ↓reduceIte, rLast, rKm1]
          rw [eVec_gt_k k j.val (k + 1) j.isLt (by omega) (by omega),
            eVec_lt_k k j.val (k - 1) j.isLt (by omega)]
          by_cases hj : j.val = k - 1
          · rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
              ite_eq_left_iff.mpr (fun hn => absurd hj.symm hn)]; ring
          · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
        | inr j =>
          change A1 (e (Sum.inr 1)) (e (Sum.inr j)) =
            if j.val = 0 then uVec (k + 1) + uVec (k - 1) else wVec (k + 1) + wVec (k - 1)
          rw [hi_eq, show A1 rLast (e (Sum.inr j)) = A0 rLast (e (Sum.inr j)) + A0 rKm1 (e (Sum.inr j)) by
            dsimp only [A1]; rw [Matrix.updateRow_self]; simp]
          simp only [A0, Wmat, Matrix.of_apply, e, finSumFinEquiv_apply_right, Fin.val_natAdd,
            rLast, rKm1]
          have hnotlt : ¬ k + j.val < k := by omega
          simp only [hnotlt, ↓reduceIte]
          fin_cases j <;> simp
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  have hu : uVec (k + 1) + uVec (k - 1) = -Polynomial.X * uVec k := by
    have h := uVec_add_two (k - 1)
    have h1 : k - 1 + 2 = k + 1 := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at h; linear_combination h
  have hw : wVec (k + 1) + wVec (k - 1) = uVec k - Polynomial.X * wVec k := by
    have h := wVec_add_two (k - 1)
    have h1 : k - 1 + 2 = k + 1 := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at h; linear_combination h
  rw [hu, hw]
  have hsq : uVec k * (uVec k - Polynomial.X * wVec k) - wVec k * (-Polynomial.X * uVec k) =
      uVec k ^ 2 := by ring
  rw [hsq]
  unfold uVec
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

private lemma sign_revPerm (k : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := k)) = (-1 : Units ℤ) ^ (k.choose 2) := by
  induction k with
  | zero =>
    have h1 : Fin.revPerm (n := 0) = 1 := Subsingleton.elim _ _
    rw [h1, map_one]; rfl
  | succ k ih =>
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let p_sum : Equiv.Perm (Fin k ⊕ Fin 1) := Equiv.Perm.sumCongr (Fin.revPerm (n := k)) 1
    let p_ext : Equiv.Perm (Fin (k + 1)) := e.permCongr p_sum
    have hrev : Fin.revPerm (n := k + 1) = finRotate (k + 1) * p_ext := by
      ext x
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      have hrot : (finRotate (k + 1) (p_ext x)).val = ((p_ext x).val + 1) % (k + 1) := by
        have h1 := finRotate_pow_val (k + 1) 1 (p_ext x)
        simpa using h1
      rw [hrot]
      have hx_eq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      rcases h : e.symm x with i | j
      · have hval : x.val = i.val := by
          have := congrArg Fin.val hx_eq
          rw [h] at this
          simpa [e] using this
        have hp : (p_ext x).val = k - (i.val + 1) := by
          simp [p_ext, p_sum, Equiv.permCongr_apply, h, e, Fin.revPerm_apply, Fin.val_rev]
        rw [hp, Nat.mod_eq_of_lt (by omega), hval]
        omega
      · fin_cases j
        have hval : x.val = k := by
          have := congrArg Fin.val hx_eq
          rw [h] at this
          simpa [e] using this
        have hp : (p_ext x).val = k := by
          simp [p_ext, p_sum, Equiv.permCongr_apply, h, e]
        rw [hp, Nat.mod_self, hval]
        omega
    rw [hrev, map_mul, sign_finRotate, Nat.add_sub_cancel]
    have hp_sign : Equiv.Perm.sign p_ext = Equiv.Perm.sign (Fin.revPerm (n := k)) := by
      dsimp [p_ext, p_sum]
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
    rw [hp_sign, ih, ← pow_add]
    have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hchoose]

private lemma sign_revPerm_cast {R : Type*} [CommRing R] (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : R) = (-1 : R) ^ (k.choose 2) := by
  rw [sign_revPerm]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  rfl

private noncomputable def WbotShifted (k N s : ℕ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) (Polynomial ℤ) :=
  Matrix.of fun i j =>
    if j.val < k then eVec k j.val (k - 1 + (k + 1) * s + i.val)
    else if j.val = k then uVec (N + i.val)
    else wVec (N + i.val)

private lemma WbotShifted_step (k N s : ℕ) :
    (WbotShifted k N (s + 1)).det =
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2) * (WbotShifted k N s).det := by
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  let p : Equiv.Perm (Fin k ⊕ Fin 2) := Equiv.Perm.sumCongr (Fin.revPerm (n := k)) 1
  let D : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) (Polynomial ℤ) :=
    Matrix.diagonal fun c => match c with | Sum.inl _ => (-1 : Polynomial ℤ) | Sum.inr _ => 1
  have hrel : Matrix.reindex e.symm e.symm (WbotShifted k N (s + 1)) =
      (Matrix.submatrix (Matrix.reindex e.symm e.symm (WbotShifted k N s)) id p) * D := by
    apply Matrix.ext; intro r c
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.mul_diagonal,
      D, id_eq]
    cases c with
    | inl j =>
      simp only [p, Equiv.Perm.sumCongr_apply, Sum.map_inl, WbotShifted, Matrix.of_apply,
        e, finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, ↓reduceIte, Fin.is_lt]
      have hidx : k - 1 + (k + 1) * (s + 1) + (e r).val =
          (k - 1 + (k + 1) * s + (e r).val) + (k + 1) := by ring
      rw [hidx, eVec_shift k j.val _ j.isLt]
      have hrev : (Fin.revPerm j).val = k - 1 - j.val := by
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [hrev]
      ring
    | inr j =>
      simp only [p, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply, WbotShifted,
        Matrix.of_apply, e, finSumFinEquiv_apply_right, Fin.val_natAdd, mul_one]
      have hnotlt : ¬ k + j.val < k := by omega
      simp [hnotlt]
  rw [← Matrix.det_reindex_self e.symm (WbotShifted k N (s + 1)), hrel, Matrix.det_mul,
    Matrix.det_diagonal]
  have hD : (∏ c : Fin k ⊕ Fin 2, match c with | Sum.inl _ => (-1 : Polynomial ℤ) | Sum.inr _ => 1) =
      (-1 : Polynomial ℤ) ^ k := by
    rw [Fintype.prod_sum_type]
    simp
  rw [hD, Matrix.det_permute', Matrix.det_reindex_self e.symm]
  have hp_sign : ((Equiv.Perm.sign p : ℤ) : Polynomial ℤ) = (-1 : Polynomial ℤ) ^ (k.choose 2) := by
    have hp1 : Equiv.Perm.sign p = Equiv.Perm.sign (Fin.revPerm (n := k)) := by
      dsimp [p]; rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]
    rw [hp1]
    exact sign_revPerm_cast k
  rw [hp_sign]
  have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
    have h2 : Nat.succ 1 = 2 := rfl
    rw [Nat.choose_succ_succ k 1, h2, Nat.choose_one_right, add_comm]
  rw [hchoose, pow_add]
  ring

private lemma WbotShifted_zero_det (k N : ℕ) (hk : 0 < k) :
    (WbotShifted k N 0).det =
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 + 1) * chebQ (N + 1) ^ 2 := by
  let A0 := WbotShifted k N 0
  let r0 : Fin (k + 2) := ⟨0, by omega⟩
  let r2 : Fin (k + 2) := ⟨2, by omega⟩
  have hne : r0 ≠ r2 := by
    intro h; have := congrArg Fin.val h; dsimp [r0, r2] at this; omega
  let A1 := A0.updateRow r0 (A0 r0 + (1 : Polynomial ℤ) • A0 r2)
  have hdet1 : A1.det = A0.det := Matrix.det_updateRow_add_smul_self A0 hne 1
  rw [← hdet1]
  let er : Fin 2 ⊕ Fin k ≃ Fin (k + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 k))
  let ec : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  let σ : Fin k ⊕ Fin 2 ≃ Fin 2 ⊕ Fin k := Equiv.sumComm (Fin k) (Fin 2)
  let B : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) (Polynomial ℤ) :=
    Matrix.submatrix A1 (er ∘ σ) ec
  have hB_det : B.det = A1.det := by
    let τ2 : Equiv.Perm (Fin (k + 2)) := (finRotate (k + 2)) ^ 2
    have hτ_eq : ∀ x : Fin k ⊕ Fin 2, er (σ x) = τ2 (ec x) := by
      intro x
      apply Fin.ext
      dsimp [τ2]
      rw [finRotate_pow_apply k 2 (ec x)]
      cases x with
      | inl i =>
        simp only [σ, er, ec, Equiv.sumComm_apply, Sum.swap_inl, Equiv.trans_apply,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, i.isLt, ↓reduceIte]
        omega
      | inr j =>
        simp only [σ, er, ec, Equiv.sumComm_apply, Sum.swap_inr, Equiv.trans_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
        have hnot : ¬ (k + j.val < k) := by omega
        simp only [hnot, ↓reduceIte]
        omega
    have hsub : Matrix.reindex ec ec B = Matrix.submatrix A1 τ2 id := by
      ext r c
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq,
        hτ_eq, Equiv.apply_symm_apply]
    rw [← Matrix.det_reindex_self ec B, hsub, Matrix.det_permute]
    dsimp [τ2]
    rw [sign_finRotate_pow_cast k 2]
    have hev : Even (k * 2) := ⟨k, by ring⟩
    rw [hev.neg_one_pow, one_mul]
  rw [← hB_det]
  let C : Matrix (Fin k) (Fin k) (Polynomial ℤ) :=
    Matrix.of fun i j => if i.val + j.val = k - 1 then (-1 : Polynomial ℤ) else 0
  let D2 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    Matrix.of fun i j =>
      if i.val = 0 then (if j.val = 0 then uVec N + uVec (N + 2) else wVec N + wVec (N + 2))
      else (if j.val = 0 then uVec (N + 1) else wVec (N + 1))
  have hB_blocks : B = Matrix.fromBlocks C
      (Matrix.of fun (i : Fin k) (j : Fin 2) => if j.val = 0 then uVec (N + 2 + i.val) else wVec (N + 2 + i.val))
      0 D2 := by
    apply Matrix.ext; intro r c
    cases r with
    | inl i =>
      have hi_ne : er (σ (Sum.inl i)) ≠ r0 := by
        intro h; have := congrArg Fin.val h
        simp only [er, σ, r0, Equiv.sumComm_apply, Sum.swap_inl, Equiv.trans_apply,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at this
        omega
      cases c with
      | inl j =>
        change A1 (er (σ (Sum.inl i))) (ec (Sum.inl j)) = C i j
        rw [show A1 (er (σ (Sum.inl i))) (ec (Sum.inl j)) = A0 (er (σ (Sum.inl i))) (ec (Sum.inl j)) by
          dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
        simp only [A0, WbotShifted, Matrix.of_apply, er, σ, ec, Equiv.sumComm_apply, Sum.swap_inl,
          Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, mul_zero, add_zero, j.isLt, ↓reduceIte, C]
        have hidx : k - 1 + (2 + i.val) = k + 1 + i.val := by omega
        rw [hidx, eVec_gt_k k j.val (k + 1 + i.val) j.isLt (by omega) (by omega)]
        by_cases hij : i.val + j.val = k - 1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
            ite_eq_left_iff.mpr (fun hn => absurd hij hn)]
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun hp => absurd hp hij)]
      | inr j =>
        change A1 (er (σ (Sum.inl i))) (ec (Sum.inr j)) =
          if j.val = 0 then uVec (N + 2 + i.val) else wVec (N + 2 + i.val)
        rw [show A1 (er (σ (Sum.inl i))) (ec (Sum.inr j)) = A0 (er (σ (Sum.inl i))) (ec (Sum.inr j)) by
          dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
        simp only [A0, WbotShifted, Matrix.of_apply, er, σ, ec, Equiv.sumComm_apply, Sum.swap_inl,
          Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        have hnotlt : ¬ k + j.val < k := by omega
        simp only [hnotlt, ↓reduceIte]
        have hadd : N + (2 + i.val) = N + 2 + i.val := by omega
        fin_cases j <;> simp [hadd]
    | inr i =>
      fin_cases i
      · have hi_eq : er (σ (Sum.inr 0)) = r0 := Fin.ext (by simp [er, σ, r0])
        cases c with
        | inl j =>
          change A1 (er (σ (Sum.inr 0))) (ec (Sum.inl j)) = 0
          rw [hi_eq, show A1 r0 (ec (Sum.inl j)) = A0 r0 (ec (Sum.inl j)) + A0 r2 (ec (Sum.inl j)) by
            simp [A1, Matrix.updateRow_self]]
          simp only [A0, WbotShifted, Matrix.of_apply, ec, finSumFinEquiv_apply_left, Fin.val_castAdd,
            mul_zero, add_zero, j.isLt, ↓reduceIte, r0, r2]
          rw [eVec_lt_k k j.val (k - 1) j.isLt (by omega),
            eVec_gt_k k j.val (k - 1 + 2) j.isLt (by omega) (by omega)]
          by_cases hj : j.val = k - 1
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hj.symm hn),
              ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]; ring
          · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
        | inr j =>
          change A1 (er (σ (Sum.inr 0))) (ec (Sum.inr j)) = D2 0 j
          rw [hi_eq, show A1 r0 (ec (Sum.inr j)) = A0 r0 (ec (Sum.inr j)) + A0 r2 (ec (Sum.inr j)) by
            simp [A1, Matrix.updateRow_self]]
          simp only [A0, WbotShifted, Matrix.of_apply, ec, finSumFinEquiv_apply_right, Fin.val_natAdd,
            D2, r0, r2]
          have hnotlt : ¬ k + j.val < k := by omega
          simp only [hnotlt, ↓reduceIte]
          fin_cases j <;> simp
      · have hi_ne : er (σ (Sum.inr 1)) ≠ r0 := by
          intro h; have := congrArg Fin.val h
          simp only [er, σ, r0, Equiv.sumComm_apply, Sum.swap_inr, Equiv.trans_apply,
            finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_one] at this
          omega
        cases c with
        | inl j =>
          change A1 (er (σ (Sum.inr 1))) (ec (Sum.inl j)) = 0
          rw [show A1 (er (σ (Sum.inr 1))) (ec (Sum.inl j)) = A0 (er (σ (Sum.inr 1))) (ec (Sum.inl j)) by
            dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
          simp only [A0, WbotShifted, Matrix.of_apply, er, σ, ec, Equiv.sumComm_apply, Sum.swap_inr,
            Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
            Fin.val_castAdd, mul_zero, add_zero, j.isLt, ↓reduceIte, Fin.val_one]
          have hidx : k - 1 + 1 = k := by omega
          rw [hidx]
          exact eVec_eq_k k j.val j.isLt
        | inr j =>
          change A1 (er (σ (Sum.inr 1))) (ec (Sum.inr j)) = D2 1 j
          rw [show A1 (er (σ (Sum.inr 1))) (ec (Sum.inr j)) = A0 (er (σ (Sum.inr 1))) (ec (Sum.inr j)) by
            dsimp only [A1]; rw [Matrix.updateRow_ne hi_ne]]
          simp only [A0, WbotShifted, Matrix.of_apply, er, σ, ec, Equiv.sumComm_apply, Sum.swap_inr,
            Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, D2, Fin.val_one]
          have hnotlt : ¬ k + j.val < k := by omega
          simp only [hnotlt, ↓reduceIte]
          fin_cases j <;> simp
  rw [hB_blocks, Matrix.det_fromBlocks_zero₂₁]
  have hC_det : C.det = (-1 : Polynomial ℤ) ^ ((k + 1).choose 2) := by
    have hC_eq : C = Matrix.submatrix (Matrix.diagonal fun _ : Fin k => (-1 : Polynomial ℤ)) Fin.revPerm id := by
      apply Matrix.ext; intro i j
      simp only [C, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply,
        Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
      by_cases h : i.val + j.val = k - 1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
          ite_eq_right_iff.mpr (by omega)]
    rw [hC_eq, Matrix.det_permute, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, sign_revPerm_cast k]
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      have h2 : Nat.succ 1 = 2 := rfl
      rw [Nat.choose_succ_succ k 1, h2, Nat.choose_one_right, add_comm]
    rw [hchoose, pow_add]
  have hD2_det : D2.det = -(chebQ (N + 1) ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [D2, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rw [uVec_add_two N, wVec_add_two N]
    have hsq : (-Polynomial.X * uVec (N + 1)) * wVec (N + 1) -
        (uVec (N + 1) - Polynomial.X * wVec (N + 1)) * uVec (N + 1) = -(uVec (N + 1) ^ 2) := by ring
    rw [hsq]
    unfold uVec
    rw [mul_pow, ← pow_mul, mul_comm (N + 1) 2, pow_mul]
    norm_num
  rw [hC_det, hD2_det, pow_succ]
  ring

private lemma W_bot_det (k n : ℕ) (hk : 0 < k) :
    let N := (k + 1) * n + k - 1
    (Matrix.of fun i j : Fin (k + 2) => Wmat k N ⟨N + i.val, by omega⟩ j).det =
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k + 1).choose 2 + 1) *
        chebQ ((k + 1) * n + k) ^ 2 := by
  intro N
  have hEq : (Matrix.of fun i j : Fin (k + 2) => Wmat k N ⟨N + i.val, by omega⟩ j) =
      WbotShifted k N n := by
    apply Matrix.ext; intro i j
    simp only [Wmat, WbotShifted, Matrix.of_apply]
    split_ifs
    · have hidx : N + i.val = k - 1 + (k + 1) * n + i.val := by dsimp [N]; omega
      rw [hidx]
    · rfl
    · rfl
  rw [hEq]
  have hind : ∀ s : ℕ, (WbotShifted k N s).det =
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * s) * (WbotShifted k N 0).det := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [WbotShifted_step, ih]
      have : (k + 1).choose 2 * (s + 1) = (k + 1).choose 2 + (k + 1).choose 2 * s := by ring
      rw [this, pow_add]; ring
  rw [hind n, WbotShifted_zero_det k N hk]
  have hN1 : N + 1 = (k + 1) * n + k := by dsimp [N]; omega
  rw [hN1, ← mul_assoc, ← pow_add]
  have hexp : (k + 1).choose 2 * n + ((k + 1).choose 2 + 1) =
      (k + 1).choose 2 * n + (k + 1).choose 2 + 1 := by ring
  rw [hexp]

-- Part 6: Combine and prove wishpool_solution

theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk
  set N : ℕ := (k + 1) * n + k - 1 with hN
  rw [hankel_eq_bandedA_det k N]
  have hkb := kernel_bordering N (k + 2)
    (Matrix.of fun (i : Fin N) (j : Fin (N + (k + 2))) => bandedA k i.val j.val)
    (Wmat k N)
    (fun i j hij => bandedA_eq_zero_of_lt k i.val (j.val + (k + 2)) (by omega))
    (fun i => by
      have : i.val + (k + 2) = i.val + k + 2 := by omega
      simp only [Matrix.of_apply, this]
      exact bandedA_upper_diag k i.val)
    (M_mul_Wmat_eq_zero k N)
  have hAeq : (Matrix.of fun i j : Fin N =>
      (Matrix.of fun (i : Fin N) (j : Fin (N + (k + 2))) => bandedA k i.val j.val) i ⟨j.val, by omega⟩) =
      Matrix.of fun i j : Fin N => bandedA k i.val j.val := by
    ext i j; rfl
  rw [hAeq, W_first_det k N hk, W_bot_det k n hk] at hkb
  rw [chebQ_fib k n, mul_pow] at hkb
  have hpar : (N * (k + 2) + ((k + 1).choose 2 * n + (k + 1).choose 2 + 1)) % 2 =
      ((k + 1).choose 2 * n + (k - 1).choose 2) % 2 := by
    have hNk2 : Even (N * (k + 2)) := by
      have hN' : N = (k + 1) * n + (k - 1) := by omega
      rw [hN', add_mul]
      apply Even.add
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * n * (m + 1), by ring⟩
        · exact ⟨(m + 1) * n * (2 * m + 3), by ring⟩
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine ⟨(m + m - 1) * (m + 1), ?_⟩
          have : m + m + 2 = 2 * (m + 1) := by ring
          rw [this]; ring
        · refine ⟨m * (2 * m + 3), ?_⟩
          have : 2 * m + 1 - 1 = 2 * m := by omega
          rw [this]; ring
    have hch : (k + 1).choose 2 = (k - 1).choose 2 + (2 * k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have h2 : Nat.succ 1 = 2 := rfl
        rw [Nat.choose_succ_succ (k' + 1) 1, Nat.choose_succ_succ k' 1, h2,
          Nat.choose_one_right (k' + 1), Nat.choose_one_right k']
        omega
    have hNk2_mod : N * (k + 2) % 2 = 0 := Nat.even_iff.mp hNk2
    omega
  have hsgn : (-1 : Polynomial ℤ) ^ (N * (k + 2)) *
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k + 1).choose 2 + 1) =
      (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) := by
    rw [← pow_add]
    rcases Nat.even_or_odd ((k + 1).choose 2 * n + (k - 1).choose 2) with h | h
    · have h' : Even (N * (k + 2) + ((k + 1).choose 2 * n + (k + 1).choose 2 + 1)) := by
        rw [Nat.even_iff, hpar, ← Nat.even_iff]; exact h
      rw [h.neg_one_pow, h'.neg_one_pow]
    · have h' : Odd (N * (k + 2) + ((k + 1).choose 2 * n + (k + 1).choose 2 + 1)) := by
        rw [Nat.odd_iff] at h ⊢; omega
      rw [h.neg_one_pow, h'.neg_one_pow]
  have hmul : ((-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
      (Matrix.of fun i j : Fin N => bandedA k i.val j.val).det) * chebQ k ^ 2 =
      ciglerFibonacci k n ^ 2 * chebQ k ^ 2 := by
    have hkb' : (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
        (chebQ k ^ 2 * ciglerFibonacci k n ^ 2) =
        (Matrix.of fun i j : Fin N => bandedA k i.val j.val).det * chebQ k ^ 2 := by
      rw [← hsgn, mul_assoc]; exact hkb
    have h1 : ((-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      ((-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
          (Matrix.of fun i j : Fin N => bandedA k i.val j.val).det) * chebQ k ^ 2
        = (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
            ((Matrix.of fun i j : Fin N => bandedA k i.val j.val).det * chebQ k ^ 2) := by ring
      _ = (-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
            ((-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
              (chebQ k ^ 2 * ciglerFibonacci k n ^ 2)) := by rw [← hkb']
      _ = ((-1 : Polynomial ℤ) ^ ((k + 1).choose 2 * n + (k - 1).choose 2)) ^ 2 *
            (ciglerFibonacci k n ^ 2 * chebQ k ^ 2) := by ring
      _ = ciglerFibonacci k n ^ 2 * chebQ k ^ 2 := by rw [h1, one_mul]
  exact mul_right_cancel₀ (pow_ne_zero 2 (chebQ_ne_zero k)) hmul
