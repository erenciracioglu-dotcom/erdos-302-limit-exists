module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Mertens' second theorem with a bounded error

`∑ p ≤ n, 1 / p = log log n + O(1)`, with the coefficient `1` of `log log n` on both sides.
The proof goes through Mertens' first theorem (from Legendre's formula for `n !` and Chebyshev's
bound `θ n ≤ n log 4`) and Abel summation against the weights `1 / log k`, done by induction.
-/

/-! ## Abel summation against `1 / log k` -/

private theorem one_sub_div_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [inv_div, Real.log_div hb.ne' ha.ne'] at h
  exact h

private theorem log_cast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

private theorem abel_upper_aux (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 2 n, a k ≤ Real.log n + C) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log n
      ≤ C * (1 / Real.log 2 - 1 / Real.log n) + Real.log (Real.log n)
        - Real.log (Real.log 2) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
    have hL' : 0 < Real.log ((n + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hLL' : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hd : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hL hLL')
    have hSd := mul_le_mul_of_nonneg_right (hS n hn) hd
    have hcancel : Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = 1 := mul_one_div_cancel hL.ne'
    have e1 : (Real.log (n : ℝ) + C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc (Real.log (n : ℝ) + C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          = Real.log (n : ℝ) * (1 / Real.log (n : ℝ))
            - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)
            + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    have key := one_sub_div_le_log_sub hL hL'
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega),
      Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega)]
    have e2 : ∑ k ∈ Icc 2 n, a k / Real.log k + a (n + 1) / Real.log ((n + 1 : ℕ) : ℝ)
          - (∑ k ∈ Icc 2 n, a k + a (n + 1)) / Real.log ((n + 1 : ℕ) : ℝ)
        = (∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log (n : ℝ))
          + (∑ k ∈ Icc 2 n, a k)
            * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e2]
    have e3 : C * (1 / Real.log 2 - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = C * (1 / Real.log 2 - 1 / Real.log (n : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e3]
    rw [e1] at hSd
    linarith

private theorem abel_lower_aux (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → Real.log n - C ≤ ∑ k ∈ Icc 2 n, a k) (n : ℕ) (hn : 2 ≤ n) :
    -(C * (1 / Real.log 2 - 1 / Real.log n)) + Real.log (Real.log ((n + 1 : ℕ) : ℝ))
        - Real.log (Real.log 3)
      ≤ ∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
    have hL' : 0 < Real.log ((n + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hL'' : 0 < Real.log ((n + 1 + 1 : ℕ) : ℝ) := log_cast_pos (by omega)
    have hLL' : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hd : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hL hLL')
    have hSd := mul_le_mul_of_nonneg_right (hS n hn) hd
    have hcancel : Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = 1 := mul_one_div_cancel hL.ne'
    have e1 : (Real.log (n : ℝ) - C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
          - C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc (Real.log (n : ℝ) - C) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          = Real.log (n : ℝ) * (1 / Real.log (n : ℝ))
            - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)
            - C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    -- concavity of the logarithm: `log (n+2) - log (n+1) ≤ log (n+1) - log n`
    have hconc : Real.log ((n + 1 + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)
        ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      have hmul : (n : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
        push_cast
        nlinarith
      have h1 := Real.log_le_log (mul_pos hn0 hn2) hmul
      rw [Real.log_mul hn0.ne' hn2.ne', Real.log_pow] at h1
      push_cast at h1 ⊢
      linarith
    -- `1 - L / L' ≥ log L'' - log L'`
    have key : Real.log (Real.log ((n + 1 + 1 : ℕ) : ℝ)) - Real.log (Real.log ((n + 1 : ℕ) : ℝ))
        ≤ 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL'' hL')
      rw [Real.log_div hL''.ne' hL'.ne'] at h1
      have h2 : Real.log ((n + 1 + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 1
          ≤ 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
        have h3 := div_le_div_of_nonneg_right hconc hL'.le
        rw [sub_div, sub_div, div_self hL'.ne'] at h3
        linarith
      linarith
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega),
      Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega)]
    have e2 : ∑ k ∈ Icc 2 n, a k / Real.log k + a (n + 1) / Real.log ((n + 1 : ℕ) : ℝ)
          - (∑ k ∈ Icc 2 n, a k + a (n + 1)) / Real.log ((n + 1 : ℕ) : ℝ)
        = (∑ k ∈ Icc 2 n, a k / Real.log k - (∑ k ∈ Icc 2 n, a k) / Real.log (n : ℝ))
          + (∑ k ∈ Icc 2 n, a k)
            * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e2]
    have e3 : C * (1 / Real.log 2 - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        = C * (1 / Real.log 2 - 1 / Real.log (n : ℝ))
          + C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    rw [e3]
    rw [e1] at hSd
    linarith

/-- Abel summation against `1 / log k`: an upper bound for the partial sums gives an upper bound
with the main term `log log n`. -/
theorem abel_log_upper (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 2 n, a k ≤ Real.log n + C) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, a k / Real.log k
      ≤ Real.log (Real.log n) + (1 + C / Real.log 2 - Real.log (Real.log 2)) := by
  have h := abel_upper_aux a C hS n hn
  have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
  have h1 : (∑ k ∈ Icc 2 n, a k) / Real.log n ≤ 1 + C / Real.log n := by
    have := div_le_div_of_nonneg_right (hS n hn) hL.le
    rwa [add_div, div_self hL.ne'] at this
  have e : C * (1 / Real.log 2 - 1 / Real.log n) = C / Real.log 2 - C / Real.log n := by ring
  rw [e] at h
  linarith

/-- Abel summation against `1 / log k`: a lower bound for the partial sums gives a lower bound
with the main term `log log n`. -/
theorem abel_log_lower (a : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n : ℕ, 2 ≤ n → Real.log n - C ≤ ∑ k ∈ Icc 2 n, a k) (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Real.log n) + (1 - C / Real.log 2 - Real.log (Real.log 3))
      ≤ ∑ k ∈ Icc 2 n, a k / Real.log k := by
  have h := abel_lower_aux a C hS n hn
  have hL : 0 < Real.log (n : ℝ) := log_cast_pos hn
  have h1 : 1 - C / Real.log n ≤ (∑ k ∈ Icc 2 n, a k) / Real.log n := by
    have := div_le_div_of_nonneg_right (hS n hn) hL.le
    rwa [sub_div, div_self hL.ne'] at this
  have hmono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hL (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
  have e : C * (1 / Real.log 2 - 1 / Real.log n) = C / Real.log 2 - C / Real.log n := by ring
  rw [e] at h
  linarith

/-! ## Mertens' first theorem -/

private theorem log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ)
      = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(hpp.dvd_factorial).mp hdvd, hpp⟩
  · intro p _
    simp

private theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
  by_cases h : p ≤ n
  · have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n).succ := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hp.one_lt h)⟩
    calc n / p = n / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n).succ, n / p ^ i :=
          Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  · rw [Nat.div_eq_of_lt (not_le.mp h)]
    exact Nat.zero_le _

/-- Mertens' first theorem, upper bound: `∑ p ≤ n, log p / p ≤ log n + log 4`. -/
theorem mertens_one_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlog
    have h2 : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hpp n
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h3 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have h4 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hpp.pos
    have h5 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp0]
      have e : (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + p := by ring
      rw [e]
      linarith
    linarith
  have h5 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) hle
      _ = n * Real.log n := Real.log_pow n n
  have h6 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have h7 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h8 : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by
    rw [h7] at h1
    linarith
  exact le_of_mul_le_mul_left h8 hn0

/-- Mertens' first theorem, lower bound: `log n - 1 ≤ ∑ p ≤ n, log p / (p - 1)`. -/
theorem mertens_one_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1 ≤ ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ)
      ≤ ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p := by
    rw [log_factorial_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlog
    have h2 : n.factorial.factorization p ≤ n / (p - 1) :=
      Nat.factorization_factorial_le_div_pred hpp n
    calc (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  have h2 : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    rw [← Real.sum_log_eq_log_factorial]
    exact Real.le_sum_log_nat n
  have h3 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h4 : (n : ℝ) * (Real.log n - 1)
      ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
    rw [h3] at h1
    linarith
  exact le_of_mul_le_mul_left h4 hn0

/-! ## Mertens' second theorem -/

private theorem sum_Icc_prime (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 2 n, (if k.Prime then f k else 0) = ∑ p ∈ Nat.primesLE n, f p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨h3.two_le, h2⟩, h3⟩

private theorem tele (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (a := 2) (b := n) (by omega), ih]
    push_cast
    ring

/-- `∑ p ≤ n, (1 / (p - 1) - 1 / p) ≤ 1`. -/
theorem sum_primesLE_inv_pred_sub_inv_le_one (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
  rw [← sum_Icc_prime n (fun k => (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))]
  calc ∑ k ∈ Icc 2 n, (if k.Prime then (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) else 0)
      ≤ ∑ k ∈ Icc 2 n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hnn : 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
        by_cases hp : k.Prime
        · simp only [hp, ↓reduceIte, le_refl]
        · simp only [hp, ↓reduceIte]
          exact hnn
    _ = 1 - 1 / (n : ℝ) := tele n hn
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith

/-- Mertens' second theorem, upper bound. -/
theorem mertens_upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p ≤ Real.log (Real.log n) + C := by
  refine ⟨1 + Real.log 4 / Real.log 2 - Real.log (Real.log 2), fun n hn => ?_⟩
  have hS : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Icc 2 m, (if k.Prime then Real.log k / k else 0) ≤ Real.log m + Real.log 4 := by
    intro m hm
    rw [sum_Icc_prime m (fun k => Real.log k / k)]
    exact mertens_one_upper m (by omega)
  have h := abel_log_upper (fun k => if k.Prime then Real.log k / k else 0) (Real.log 4) hS n hn
  have e : ∑ k ∈ Icc 2 n, (if k.Prime then Real.log k / k else 0) / Real.log k
      = ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
    rw [← sum_Icc_prime n (fun k => (1 : ℝ) / k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte]
      rw [div_right_comm, div_self hlk]
    · simp only [hp, ↓reduceIte, zero_div]
  rw [← e]
  exact h

/-- Mertens' second theorem, lower bound. -/
theorem mertens_lower : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    Real.log (Real.log n) - C ≤ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
  refine ⟨1 / Real.log 2 + Real.log (Real.log 3), fun n hn => ?_⟩
  have hS : ∀ m : ℕ, 2 ≤ m → Real.log m - 1
      ≤ ∑ k ∈ Icc 2 m, (if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) := by
    intro m hm
    rw [sum_Icc_prime m (fun k => Real.log k / ((k : ℝ) - 1))]
    exact mertens_one_lower m (by omega)
  have h := abel_log_lower (fun k => if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) 1 hS n hn
  have e : ∑ k ∈ Icc 2 n, (if k.Prime then Real.log k / ((k : ℝ) - 1) else 0) / Real.log k
      = ∑ p ∈ Nat.primesLE n, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [← sum_Icc_prime n (fun k => (1 : ℝ) / ((k : ℝ) - 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte]
      rw [div_right_comm, div_self hlk]
    · simp only [hp, ↓reduceIte, zero_div]
  rw [e] at h
  -- `∑ 1 / (p - 1) ≤ ∑ 1 / p + 1`
  have hdiff : ∑ p ∈ Nat.primesLE n, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + 1 := by
    have h1 := sum_primesLE_inv_pred_sub_inv_le_one n hn
    rw [Finset.sum_sub_distrib] at h1
    linarith
  linarith

end S302
