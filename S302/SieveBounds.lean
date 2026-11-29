module

public import Mathlib
public import S302.Sieve1
public import S302.Sieve2

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Sieve bounds at a scale

At scale `s` the sieve uses the primes up to `ZZ s = 2 ^ ii s` and the truncation level
`nn s = 2 (⌊log₂ s⌋ + 1)² + 1`, where `ii s = ⌊s / (4 nn s)⌋`. Then `(ZZ s) ^ (nn s) ≤ 2 ^ (s / 4)`,
so all error terms of the sieve are negligible in boxes of side `≥ 2 ^ s`, while
`log (ZZ s) ≥ s / (48 (log₂ s + 1)²)` keeps almost the full saving `s ^ (-κ w)`.
-/

/-! ## Products and sums over primes for a density `ν p = κ / p + O(1 / p²)` -/

theorem prod_sum_bounds (ν : ℕ → ℝ) (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hν0 : ∀ p : ℕ, p.Prime → 0 ≤ ν p) (hν1 : ∀ p : ℕ, p.Prime → ν p ≤ 1)
    (hup : ∀ p : ℕ, p.Prime → ν p ≤ κ / p)
    (hlo : ∀ p : ℕ, p.Prime → κ / p - c * (1 / ((p : ℝ) - 1) - 1 / p) ≤ ν p) :
    ∃ C₁ : ℝ, ∀ Z : ℕ, 2 ≤ Z → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
          ≤ Real.exp (-(w * κ) * Real.log (Real.log Z) + C₁) ∧
        ∑ p ∈ Nat.primesLE Z, w * ν p ≤ κ * Real.log (Real.log Z) + C₁ := by
  obtain ⟨Cu, hCu⟩ := mertens_upper
  obtain ⟨Cl, hCl⟩ := mertens_lower
  refine ⟨κ * (|Cu| + |Cl|) + c, ?_⟩
  intro Z hZ w hw0 hw1
  have hpr : ∀ p ∈ Nat.primesLE Z, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hsum_up : ∑ p ∈ Nat.primesLE Z, ν p ≤ κ * (Real.log (Real.log Z) + Cu) := by
    calc ∑ p ∈ Nat.primesLE Z, ν p ≤ ∑ p ∈ Nat.primesLE Z, κ * ((1 : ℝ) / p) := by
          apply Finset.sum_le_sum
          intro p hp
          have h := hup p (hpr p hp)
          rw [mul_one_div]
          exact h
      _ = κ * ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / p := (Finset.mul_sum _ _ _).symm
      _ ≤ κ * (Real.log (Real.log Z) + Cu) := mul_le_mul_of_nonneg_left (hCu Z hZ) hκ
  have hsum_lo : κ * (Real.log (Real.log Z) - Cl) - c ≤ ∑ p ∈ Nat.primesLE Z, ν p := by
    have h1 := sum_primesLE_inv_pred_sub_inv_le_one Z hZ
    calc κ * (Real.log (Real.log Z) - Cl) - c
        ≤ κ * ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / p
            - c * ∑ p ∈ Nat.primesLE Z, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_left (hCl Z hZ) hκ
          have h3 := mul_le_mul_of_nonneg_left h1 hc
          linarith
      _ = ∑ p ∈ Nat.primesLE Z,
            (κ * ((1 : ℝ) / p) - c * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ Nat.primesLE Z, ν p := by
          apply Finset.sum_le_sum
          intro p hp
          have h := hlo p (hpr p hp)
          rw [mul_one_div]
          exact h
  have hν0s : 0 ≤ ∑ p ∈ Nat.primesLE Z, ν p :=
    Finset.sum_nonneg (fun p hp => hν0 p (hpr p hp))
  have habsu := le_abs_self Cu
  have habsl := le_abs_self Cl
  have habsu0 := abs_nonneg Cu
  have habsl0 := abs_nonneg Cl
  constructor
  · have hprod : ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
        ≤ Real.exp (-(w * ∑ p ∈ Nat.primesLE Z, ν p)) := by
      calc ∏ p ∈ Nat.primesLE Z, (1 - w * ν p)
          ≤ ∏ p ∈ Nat.primesLE Z, Real.exp (-(w * ν p)) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
            · have h1 := hν1 p (hpr p hp)
              have h0 := hν0 p (hpr p hp)
              have h2 : w * ν p ≤ 1 * 1 := mul_le_mul hw1 h1 h0 zero_le_one
              linarith
            · have h := Real.add_one_le_exp (-(w * ν p))
              linarith
        _ = Real.exp (∑ p ∈ Nat.primesLE Z, -(w * ν p)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(w * ∑ p ∈ Nat.primesLE Z, ν p)) := by
            rw [Finset.sum_neg_distrib, Finset.mul_sum]
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have h1 : w * (κ * (Real.log (Real.log Z) - Cl) - c) ≤ w * ∑ p ∈ Nat.primesLE Z, ν p :=
      mul_le_mul_of_nonneg_left hsum_lo hw0
    have h2 : w * (κ * Cl + c) ≤ κ * |Cl| + c := by
      have h3 : κ * Cl + c ≤ κ * |Cl| + c := by
        have h := mul_le_mul_of_nonneg_left habsl hκ
        linarith
      have h4 : 0 ≤ κ * |Cl| + c := by positivity
      calc w * (κ * Cl + c) ≤ w * (κ * |Cl| + c) := mul_le_mul_of_nonneg_left h3 hw0
        _ ≤ 1 * (κ * |Cl| + c) := mul_le_mul_of_nonneg_right hw1 h4
        _ = κ * |Cl| + c := one_mul _
    have h5 : 0 ≤ κ * |Cu| := mul_nonneg hκ habsu0
    nlinarith [h1, h2, h5]
  · calc ∑ p ∈ Nat.primesLE Z, w * ν p = w * ∑ p ∈ Nat.primesLE Z, ν p :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 1 * ∑ p ∈ Nat.primesLE Z, ν p := mul_le_mul_of_nonneg_right hw1 hν0s
      _ = ∑ p ∈ Nat.primesLE Z, ν p := one_mul _
      _ ≤ κ * (Real.log (Real.log Z) + Cu) := hsum_up
      _ ≤ κ * Real.log (Real.log Z) + (κ * (|Cu| + |Cl|) + c) := by
          have h1 := mul_le_mul_of_nonneg_left habsu hκ
          have h2 : 0 ≤ κ * |Cl| := mul_nonneg hκ habsl0
          nlinarith [h1, h2]

/-! ## The parameters at scale `s` -/

/-- `Lg s = ⌊log₂ s⌋ + 1`, so that `2 ^ (Lg s - 1) ≤ s < 2 ^ Lg s` for `s ≥ 1`. -/
def Lg (s : ℕ) : ℕ := Nat.log 2 s + 1

/-- The (odd) truncation level of the sieve at scale `s`. -/
def nn (s : ℕ) : ℕ := 2 * Lg s ^ 2 + 1

/-- The exponent of the sieving limit at scale `s`. -/
def ii (s : ℕ) : ℕ := s / (4 * nn s)

/-- The sieving limit at scale `s`. -/
def ZZ (s : ℕ) : ℕ := 2 ^ ii s

theorem nn_odd (s : ℕ) : Odd (nn s) := ⟨Lg s ^ 2, rfl⟩

theorem one_le_Lg (s : ℕ) : 1 ≤ Lg s := by
  unfold Lg
  omega

theorem one_le_ZZ (s : ℕ) : 1 ≤ ZZ s := by
  unfold ZZ
  exact Nat.one_le_two_pow

theorem ii_le (s : ℕ) : ii s ≤ s := Nat.div_le_self _ _

theorem ZZ_le (s : ℕ) : ZZ s ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (ii_le s)

theorem two_le_ZZ {s : ℕ} (hi : 1 ≤ ii s) : 2 ≤ ZZ s := by
  unfold ZZ
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ ii s := Nat.pow_le_pow_right (by norm_num) hi

theorem ZZ_pow_nn_le (s : ℕ) : ZZ s ^ nn s ≤ 2 ^ (s / 4) := by
  unfold ZZ
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold ii
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self _ _

theorem lt_two_pow_Lg (s : ℕ) : s < 2 ^ Lg s := Nat.lt_pow_succ_log_self (by norm_num) s

theorem two_pow_Lg_le {s : ℕ} (hs : 1 ≤ s) : 2 ^ (Lg s - 1) ≤ s := by
  unfold Lg
  rw [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by omega)

theorem pos_of_one_le_ii {s : ℕ} (hi : 1 ≤ ii s) : 1 ≤ s := by
  by_contra h
  have h0 : s = 0 := by omega
  rw [h0] at hi
  simp [ii] at hi

theorem eight_mul_sq_le_two_pow (m : ℕ) (hm : 10 ≤ m) : 8 * (m + 1) ^ 2 + 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    have h3 : 10 * 10 ≤ m * m := Nat.mul_le_mul hm hm
    rw [h2]
    nlinarith [ih, hm, h3]

theorem one_le_ii {s : ℕ} (hL : 10 ≤ Nat.log 2 s) : 1 ≤ ii s := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hL
  have h1 : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 hs
  have h2 := eight_mul_sq_le_two_pow (Nat.log 2 s) hL
  have h3 : 4 * nn s ≤ s := by
    unfold nn Lg
    linarith
  have h4 : 0 < 4 * nn s := by
    unfold nn
    positivity
  unfold ii
  exact (Nat.le_div_iff_mul_le h4).mpr (by omega)

/-! ## Real estimates for the parameters -/

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 := Real.exp_pos 1
  rw [h2]
  nlinarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  linarith

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

theorem log_le_Lg {s : ℕ} (hs : 1 ≤ s) : Real.log s ≤ Lg s := by
  have h1 : (s : ℝ) ≤ (2 : ℝ) ^ Lg s := by exact_mod_cast (lt_two_pow_Lg s).le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : Real.log s ≤ Real.log ((2 : ℝ) ^ Lg s) := Real.log_le_log hs0 h1
  rw [Real.log_pow] at h2
  have h4 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left log_two_le_one h4
  linarith

theorem Lg_le {s : ℕ} (hs : 1 ≤ s) : (Lg s : ℝ) ≤ 2 * Real.log s + 1 := by
  have h1 : ((2 : ℝ) ^ (Lg s - 1)) ≤ (s : ℝ) := by exact_mod_cast two_pow_Lg_le hs
  have h2 : Real.log ((2 : ℝ) ^ (Lg s - 1)) ≤ Real.log s := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h4 : ((Lg s - 1 : ℕ) : ℝ) = (Lg s : ℝ) - 1 := Nat.cast_pred (one_le_Lg s)
  rw [h4] at h2
  have h5 : (0 : ℝ) ≤ (Lg s : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
    linarith
  have h6 := mul_le_mul_of_nonneg_left half_le_log_two h5
  linarith

theorem Lg_le_rpow (ε : ℝ) (hε : 0 < ε) (s : ℕ) (hs : 1 ≤ s) :
    (Lg s : ℝ) ≤ (2 / ε + 1) * (s : ℝ) ^ ε := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 := Lg_le hs
  have h2 : Real.log s ≤ (s : ℝ) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h3 : (1 : ℝ) ≤ (s : ℝ) ^ ε := Real.one_le_rpow hs1 hε.le
  have h4 : (2 / ε + 1) * (s : ℝ) ^ ε = 2 * ((s : ℝ) ^ ε / ε) + (s : ℝ) ^ ε := by ring
  rw [h4]
  linarith

theorem Lg_pow_le (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s → (48 * (Lg s : ℝ) ^ 2) ^ 3 ≤ c * (s : ℝ) ^ γ := by
  have hε : 0 < γ / 6 := by positivity
  refine ⟨48 ^ 3 * (2 / (γ / 6) + 1) ^ 6, by positivity, ?_⟩
  intro s hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := Lg_le_rpow (γ / 6) hε s hs
  have hL0 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have h2 : (Lg s : ℝ) ^ 6 ≤ ((2 / (γ / 6) + 1) * (s : ℝ) ^ (γ / 6)) ^ 6 :=
    pow_le_pow_left₀ hL0 h1 6
  have h3 : ((s : ℝ) ^ (γ / 6)) ^ 6 = (s : ℝ) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  calc (48 * (Lg s : ℝ) ^ 2) ^ 3 = 48 ^ 3 * (Lg s : ℝ) ^ 6 := by ring
    _ ≤ 48 ^ 3 * ((2 / (γ / 6) + 1) * (s : ℝ) ^ (γ / 6)) ^ 6 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 48 ^ 3 * (2 / (γ / 6) + 1) ^ 6 * ((s : ℝ) ^ (γ / 6)) ^ 6 := by ring
    _ = 48 ^ 3 * (2 / (γ / 6) + 1) ^ 6 * (s : ℝ) ^ γ := by rw [h3]

theorem log_ZZ_eq (s : ℕ) : Real.log (ZZ s) = (ii s : ℝ) * Real.log 2 := by
  unfold ZZ
  push_cast
  rw [Real.log_pow]

/-- `log (ZZ s) ≥ s / (48 (Lg s)²)` once `ii s ≥ 1`. -/
theorem log_ZZ_ge {s : ℕ} (hi : 1 ≤ ii s) :
    (s : ℝ) / (48 * (Lg s : ℝ) ^ 2) ≤ Real.log (ZZ s) := by
  have hLR : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
  have hL2 : (1 : ℝ) ≤ (Lg s : ℝ) ^ 2 := one_le_pow₀ hLR
  have hn0 : 0 < 4 * nn s := by
    unfold nn
    positivity
  have h1 : s < 4 * nn s * (ii s + 1) := Nat.lt_mul_div_succ s hn0
  have h2 : (s : ℝ) < 4 * (2 * (Lg s : ℝ) ^ 2 + 1) * ((ii s : ℝ) + 1) := by
    have h : (s : ℝ) < ((4 * nn s * (ii s + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    unfold nn at h
    push_cast at h
    exact h
  have hiR : (1 : ℝ) ≤ ii s := by exact_mod_cast hi
  have hA : 2 * (Lg s : ℝ) ^ 2 + 1 ≤ 3 * (Lg s : ℝ) ^ 2 := by linarith
  have hB : (ii s : ℝ) + 1 ≤ 2 * (ii s : ℝ) := by linarith
  have hC : 4 * (2 * (Lg s : ℝ) ^ 2 + 1) * ((ii s : ℝ) + 1)
      ≤ 4 * (3 * (Lg s : ℝ) ^ 2) * (2 * (ii s : ℝ)) := by gcongr
  have h4 : (s : ℝ) ≤ 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
    have h : 4 * (3 * (Lg s : ℝ) ^ 2) * (2 * (ii s : ℝ)) = 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
      ring
    linarith
  have h6 : (ii s : ℝ) * (1 / 2) * (48 * (Lg s : ℝ) ^ 2)
      ≤ (ii s : ℝ) * Real.log 2 * (48 * (Lg s : ℝ) ^ 2) := by
    have h := half_le_log_two
    gcongr
  have hpos : (0 : ℝ) < 48 * (Lg s : ℝ) ^ 2 := by linarith
  rw [log_ZZ_eq, div_le_iff₀ hpos]
  have h7 : (ii s : ℝ) * (1 / 2) * (48 * (Lg s : ℝ) ^ 2) = 24 * (Lg s : ℝ) ^ 2 * (ii s : ℝ) := by
    ring
  linarith

/-- The main term at scale `s`. -/
theorem exp_neg_loglog_le {s : ℕ} (hi : 1 ≤ ii s) (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    Real.exp (-a * Real.log (Real.log (ZZ s))) ≤ (48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-a) := by
  have hs : 1 ≤ s := pos_of_one_le_ii hi
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hLR : (1 : ℝ) ≤ Lg s := by exact_mod_cast one_le_Lg s
  have hL2 : (1 : ℝ) ≤ (Lg s : ℝ) ^ 2 := one_le_pow₀ hLR
  have hB1 : (1 : ℝ) ≤ 48 * (Lg s : ℝ) ^ 2 := by linarith
  have hB0 : (0 : ℝ) < 48 * (Lg s : ℝ) ^ 2 := by linarith
  have hx := log_ZZ_ge hi
  have hx0 : 0 < (s : ℝ) / (48 * (Lg s : ℝ) ^ 2) := div_pos hs0 hB0
  have h1 : Real.log ((s : ℝ) / (48 * (Lg s : ℝ) ^ 2)) ≤ Real.log (Real.log (ZZ s)) :=
    Real.log_le_log hx0 hx
  rw [Real.log_div hs0.ne' hB0.ne'] at h1
  have hlogB : 0 ≤ Real.log (48 * (Lg s : ℝ) ^ 2) := Real.log_nonneg hB1
  have h2 : -a * Real.log (Real.log (ZZ s))
      ≤ Real.log s * (-a) + ((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left h1 ha0
    have h4 := mul_le_mul_of_nonneg_right ha3 hlogB
    push_cast
    linarith
  calc Real.exp (-a * Real.log (Real.log (ZZ s)))
      ≤ Real.exp (Real.log s * (-a) + ((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr h2
    _ = Real.exp (Real.log s * (-a))
          * Real.exp (((3 : ℕ) : ℝ) * Real.log (48 * (Lg s : ℝ) ^ 2)) := Real.exp_add _ _
    _ = (s : ℝ) ^ (-a) * (48 * (Lg s : ℝ) ^ 2) ^ 3 := by
        rw [← Real.rpow_def_of_pos hs0, Real.exp_nat_mul, Real.exp_log hB0]
    _ = (48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-a) := mul_comm _ _

/-- The tail term at scale `s`. -/
theorem exp_neg_nn_le {s : ℕ} (hs : 1 ≤ s) : Real.exp (-(nn s : ℝ)) ≤ 1 / (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (s : ℝ) ≤ Real.exp (Lg s) := by
    have h2 : (s : ℝ) ≤ (2 : ℝ) ^ Lg s := by exact_mod_cast (lt_two_pow_Lg s).le
    have h3 : (2 : ℝ) ^ Lg s ≤ Real.exp 1 ^ Lg s := by
      apply pow_le_pow_left₀ (by norm_num)
      have h := Real.exp_one_gt_d9
      linarith
    have h4 : Real.exp 1 ^ Lg s = Real.exp (Lg s) := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have h5 : (s : ℝ) ^ 2 ≤ Real.exp (nn s) := by
    calc (s : ℝ) ^ 2 ≤ Real.exp (Lg s) ^ 2 := pow_le_pow_left₀ hs0.le h1 2
      _ = Real.exp (2 * (Lg s : ℝ)) := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (nn s) := by
          apply Real.exp_le_exp.mpr
          have h : 2 * Lg s ≤ nn s := by
            have h' := Nat.le_self_pow (two_ne_zero) (Lg s)
            unfold nn
            omega
          exact_mod_cast h
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hs0 2) h5

theorem one_div_sq_le_rpow {s : ℕ} (hs : 1 ≤ s) (a : ℝ) (ha2 : a ≤ 2) :
    1 / (s : ℝ) ^ 2 ≤ (s : ℝ) ^ (-a) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h1 : (s : ℝ) ^ (-(2 : ℝ)) ≤ (s : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have h2 : (s : ℝ) ^ (-(2 : ℝ)) = 1 / (s : ℝ) ^ 2 := by
    rw [Real.rpow_neg hs0, Real.rpow_two, one_div]
  rw [← h2]
  exact h1

/-- The truncation level is large enough for the tail bound of the sieve. -/
theorem exp_two_mul_le_nn {s : ℕ} (hi : 1 ≤ ii s) (κ C₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ3 : κ ≤ 3)
    (hL : 12 + 4 * |C₁| ≤ (Lg s : ℝ)) :
    Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ nn s := by
  have hs : 1 ≤ s := pos_of_one_le_ii hi
  have hiR : (1 : ℝ) ≤ ii s := by exact_mod_cast hi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZpos : 0 < Real.log (ZZ s) := by
    rw [log_ZZ_eq]
    positivity
  have hZle : Real.log (ZZ s) ≤ s := by
    rw [log_ZZ_eq]
    have h1 : (ii s : ℝ) ≤ s := by exact_mod_cast ii_le s
    have h2 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (ii s) : (0 : ℝ) ≤ ii s)
    linarith
  have hx : Real.log (Real.log (ZZ s)) ≤ Lg s :=
    (Real.log_le_log hZpos hZle).trans (log_le_Lg hs)
  have hL0 : (0 : ℝ) ≤ Lg s := Nat.cast_nonneg _
  have hκx : κ * Real.log (Real.log (ZZ s)) ≤ 3 * (Lg s : ℝ) := by
    rcases le_total 0 (Real.log (Real.log (ZZ s))) with h | h
    · have h1 := mul_le_mul_of_nonneg_right hκ3 h
      linarith
    · have h1 := mul_nonneg hκ0 (neg_nonneg.mpr h)
      linarith
  have habs := le_abs_self C₁
  have habs0 := abs_nonneg C₁
  have hn : (nn s : ℝ) = 2 * (Lg s : ℝ) ^ 2 + 1 := by
    unfold nn
    push_cast
    ring
  have h8 := exp_two_le
  have hpos := Real.exp_pos 2
  rw [hn]
  rcases le_total (κ * Real.log (Real.log (ZZ s)) + C₁) 0 with hneg | hneg
  · have h : Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
    have h' := sq_nonneg (Lg s : ℝ)
    linarith
  · have h1 : Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁)
        ≤ 8 * (3 * (Lg s : ℝ) + |C₁|) := by
      calc Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁)
          ≤ 8 * (κ * Real.log (Real.log (ZZ s)) + C₁) := mul_le_mul_of_nonneg_right h8 hneg
        _ ≤ 8 * (3 * (Lg s : ℝ) + |C₁|) := by linarith
    have h2 : (12 + 4 * |C₁|) * (Lg s : ℝ) ≤ (Lg s : ℝ) * (Lg s : ℝ) :=
      mul_le_mul_of_nonneg_right hL hL0
    have h3 : (1 : ℝ) ≤ Lg s := by linarith
    have h4 : 4 * |C₁| * 1 ≤ 4 * |C₁| * (Lg s : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [h1, h2, h4]

/-- All requirements at scale `s`, for `s` large. -/
theorem scale_bound (κ w γ C₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ3 : κ ≤ 3) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hγ : 0 < γ) (ha2 : κ * w - γ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      1 ≤ ii s ∧
      Real.exp 2 * (κ * Real.log (Real.log (ZZ s)) + C₁) ≤ nn s ∧
      Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁) + Real.exp (-(nn s : ℝ))
          + 48 / (s : ℝ) ^ 2 ≤ C * (s : ℝ) ^ (-(κ * w - γ)) := by
  obtain ⟨c, hc0, hc⟩ := Lg_pow_le γ hγ
  refine ⟨Real.exp C₁ * c + 49, by positivity, 2 ^ (max 10 ⌈12 + 4 * |C₁|⌉₊),
    Nat.one_le_two_pow, ?_⟩
  intro s hs
  have hlog : max 10 ⌈12 + 4 * |C₁|⌉₊ ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs
  have h10 : 10 ≤ Nat.log 2 s := le_trans (le_max_left _ _) hlog
  have hi : 1 ≤ ii s := one_le_ii h10
  have hs1 : 1 ≤ s := pos_of_one_le_ii hi
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hLg : 12 + 4 * |C₁| ≤ (Lg s : ℝ) := by
    have h1 : 12 + 4 * |C₁| ≤ (⌈12 + 4 * |C₁|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈12 + 4 * |C₁|⌉₊ ≤ Lg s := by
      have h := le_trans (le_max_right 10 ⌈12 + 4 * |C₁|⌉₊) hlog
      unfold Lg
      omega
    have h3 : (⌈12 + 4 * |C₁|⌉₊ : ℝ) ≤ (Lg s : ℝ) := by exact_mod_cast h2
    linarith
  refine ⟨hi, exp_two_mul_le_nn hi κ C₁ hκ0 hκ3 hLg, ?_⟩
  have ha : 0 ≤ w * κ := mul_nonneg hw0 hκ0
  have ha3 : w * κ ≤ 3 := by
    have h := mul_le_mul hw1 hκ3 hκ0 zero_le_one
    linarith
  have hmain : Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁)
      ≤ Real.exp C₁ * c * (s : ℝ) ^ (-(κ * w - γ)) := by
    have h1 := exp_neg_loglog_le hi (w * κ) ha ha3
    have h2 := hc s hs1
    have hpow : (s : ℝ) ^ γ * (s : ℝ) ^ (-(w * κ)) = (s : ℝ) ^ (-(κ * w - γ)) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    have hrp : 0 ≤ (s : ℝ) ^ (-(w * κ)) := (Real.rpow_pos_of_pos hs0 _).le
    calc Real.exp (-(w * κ) * Real.log (Real.log (ZZ s)) + C₁)
        = Real.exp C₁ * Real.exp (-(w * κ) * Real.log (Real.log (ZZ s))) := by
          rw [← Real.exp_add, add_comm C₁]
      _ ≤ Real.exp C₁ * ((48 * (Lg s : ℝ) ^ 2) ^ 3 * (s : ℝ) ^ (-(w * κ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp C₁ * (c * (s : ℝ) ^ γ * (s : ℝ) ^ (-(w * κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hrp) (Real.exp_pos _).le
      _ = Real.exp C₁ * c * (s : ℝ) ^ (-(κ * w - γ)) := by
          rw [← hpow]
          ring
  have htail := exp_neg_nn_le hs1
  have hsq := one_div_sq_le_rpow hs1 (κ * w - γ) ha2
  have h48 : 48 / (s : ℝ) ^ 2 = 48 * (1 / (s : ℝ) ^ 2) := by ring
  rw [h48]
  nlinarith [hmain, htail, hsq]

/-! ## Error terms -/

theorem W_ge_one (s : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ (s / 4) := one_le_pow₀ (by norm_num)

theorem le_four_mul_W (s : ℕ) : (s : ℝ) ≤ 4 * (2 : ℝ) ^ (s / 4) := by
  have h1 : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h2 : s < 4 * 2 ^ (s / 4) := by
    have h := h1 (s / 4)
    omega
  exact_mod_cast h2.le

theorem W_pow_four_le (s : ℕ) : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (2 : ℝ) ^ s := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Error term of the one-dimensional sieve. -/
theorem err1_le (D W T s : ℝ) (hs : 0 < s) (hW1 : 1 ≤ W) (hsW : s ≤ 4 * W) (hWD : W ^ 4 ≤ D)
    (hT : T ≤ W) : T ≤ D * (48 / s ^ 2) := by
  have hW0 : 0 < W := by linarith
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have h3 : s ^ 2 ≤ 16 * W ^ 2 := by
    have h := pow_le_pow_left₀ hs.le hsW 2
    nlinarith [h]
  have h4 : W * s ^ 2 ≤ 48 * D := by
    have h5 : W * s ^ 2 ≤ W * (16 * W ^ 2) := mul_le_mul_of_nonneg_left h3 hW0.le
    have h6 : W ^ 3 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
    have h7 : 0 ≤ W ^ 4 := pow_nonneg hW0.le 4
    nlinarith [h5, h6, h7, hWD]
  rw [show D * (48 / s ^ 2) = 48 * D / s ^ 2 by ring, le_div_iff₀ hs2]
  calc T * s ^ 2 ≤ W * s ^ 2 := mul_le_mul_of_nonneg_right hT hs2.le
    _ ≤ 48 * D := h4

/-- Error term of the two-dimensional sieve. -/
theorem err2_le (Y W Q T s : ℝ) (hs : 0 < s) (hW1 : 1 ≤ W) (hsW : s ≤ 4 * W) (hWY : W ^ 4 ≤ Y)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ W) (hT0 : 0 ≤ T) (hT : T ≤ W) :
    (2 * Y * Q + Q ^ 2) * T ≤ Y ^ 2 * (48 / s ^ 2) := by
  have hW0 : 0 < W := by linarith
  have hY0 : 0 ≤ Y := le_trans (pow_nonneg hW0.le 4) hWY
  have hWleY : W ≤ Y := le_trans (le_self_pow₀ hW1 (by norm_num)) hWY
  have h1 : (2 * Y * Q + Q ^ 2) * T ≤ (2 * Y * W + W ^ 2) * W := by
    have hA : 2 * Y * Q + Q ^ 2 ≤ 2 * Y * W + W ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * Y)
      have h' := pow_le_pow_left₀ hQ0 hQ 2
      linarith
    exact mul_le_mul hA hT hT0 (by positivity)
  have h2 : (2 * Y * W + W ^ 2) * W ≤ 3 * Y * W ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hWleY (sq_nonneg W)
    nlinarith [h]
  have h3 : s ^ 2 ≤ 16 * W ^ 2 := by
    have h := pow_le_pow_left₀ hs.le hsW 2
    nlinarith [h]
  have h4 : 3 * Y * W ^ 2 * s ^ 2 ≤ 48 * Y ^ 2 := by
    have h5 : 3 * Y * W ^ 2 * s ^ 2 ≤ 3 * Y * W ^ 2 * (16 * W ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : Y * W ^ 4 ≤ Y * Y := mul_le_mul_of_nonneg_left hWY hY0
    nlinarith [h5, h6]
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  rw [show Y ^ 2 * (48 / s ^ 2) = 48 * Y ^ 2 / s ^ 2 by ring, le_div_iff₀ hs2]
  calc (2 * Y * Q + Q ^ 2) * T * s ^ 2 ≤ 3 * Y * W ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hs2.le
    _ ≤ 48 * Y ^ 2 := h4

/-! ## The density of the two-dimensional sieve -/

theorem inv_sq_le (x : ℝ) (hx : 2 ≤ x) : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  rw [div_sub_div _ _ hx1.ne' hx0.ne', div_le_div_iff₀ (pow_pos hx0 2) (mul_pos hx1 hx0)]
  nlinarith [hx0]

theorem nu3_eq {p : ℕ} (hp : 0 < (p : ℝ)) : nu3 p = 3 / (p : ℝ) - 2 / (p : ℝ) ^ 2 := by
  unfold nu3
  rw [sub_div]
  congr 1
  rw [pow_two, mul_div_mul_right _ _ hp.ne']

theorem nu3_le_div {p : ℕ} (hp : p.Prime) : nu3 p ≤ 3 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [nu3_eq hp0]
  have h : 0 ≤ 2 / (p : ℝ) ^ 2 := by positivity
  linarith

theorem nu3_ge {p : ℕ} (hp : p.Prime) :
    3 / (p : ℝ) - 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ nu3 p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [nu3_eq hp0]
  have h := inv_sq_le (p : ℝ) hp2
  have h2 : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
  rw [h2]
  linarith

/-! ## The packaged bounds -/

/-- One-dimensional sieve at scale `s`: a saving `s ^ (-(w - γ))`. -/
theorem sieve1_scale (w γ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hγ : 0 < γ) (ha0 : 0 ≤ w - γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ D : ℕ, 2 ^ s ≤ D →
      ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ C * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
  obtain ⟨C₁, hC₁⟩ := prod_sum_bounds (fun p => 1 / (p : ℝ)) 1 0 (by norm_num) (by norm_num)
    (fun p _ => one_div_nonneg.mpr (Nat.cast_nonneg p))
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      show 1 / (p : ℝ) ≤ 1
      rw [div_le_one (by linarith)]
      exact h1)
    (fun p _ => le_refl _)
    (fun p _ => by
      show 1 / (p : ℝ) - 0 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 / (p : ℝ)
      rw [zero_mul, sub_zero])
  obtain ⟨C, hC0, s₀, hs₀, hsc⟩ :=
    scale_bound 1 w γ C₁ (by norm_num) (by norm_num) hw0 hw1 hγ (by linarith)
  have hs₀R : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
  have hpow0 : 0 ≤ (s₀ : ℝ) ^ (w - γ) := Real.rpow_nonneg (by linarith) _
  refine ⟨C + (s₀ : ℝ) ^ (w - γ), by linarith, ?_⟩
  intro s hs D hD
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hrp : 0 < (s : ℝ) ^ (-(w - γ)) := Real.rpow_pos_of_pos hs0 _
  rcases le_total s₀ s with hss | hss
  · obtain ⟨hi, hb, hc⟩ := hsc s hss
    have e : (1 : ℝ) * w - γ = w - γ := by ring
    rw [e] at hc
    have hZ2 : 2 ≤ ZZ s := two_le_ZZ hi
    obtain ⟨hP, hΛ⟩ := hC₁ (ZZ s) hZ2 w hw0 hw1
    have hsieve := sieve1 (ZZ s) D (nn s) (nn_odd s) w hw0 hw1
    have hy0 : ∀ p ∈ Nat.primesLE (ZZ s), 0 ≤ w * (1 / (p : ℝ)) :=
      fun p _ => mul_nonneg hw0 (one_div_nonneg.mpr (Nat.cast_nonneg p))
    have htail : esum (Nat.primesLE (ZZ s)) (fun p => w * (1 / (p : ℝ))) (nn s)
        ≤ Real.exp (-(nn s : ℝ)) := by
      refine (esum_le_pow_div_factorial _ _ hy0 (nn s)).trans ?_
      apply pow_div_factorial_le_exp_neg (Finset.sum_nonneg hy0)
      calc Real.exp 2 * ∑ p ∈ Nat.primesLE (ZZ s), w * (1 / (p : ℝ))
          ≤ Real.exp 2 * (1 * Real.log (Real.log (ZZ s)) + C₁) :=
            mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 2).le
        _ ≤ nn s := hb
    have hT := sum_card_powersetCard_le (ZZ s) (nn s) hZ2
    have hZW : ((ZZ s : ℕ) : ℝ) ^ nn s ≤ (2 : ℝ) ^ (s / 4) := by
      exact_mod_cast ZZ_pow_nn_le s
    have hWD : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (D : ℝ) := by
      have h1 := W_pow_four_le s
      have h2 : (2 : ℝ) ^ s ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have herr := err1_le (D : ℝ) ((2 : ℝ) ^ (s / 4))
      (∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ)) (s : ℝ)
      hs0 (W_ge_one s) (le_four_mul_W s) hWD (hT.trans hZW)
    calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d
        ≤ (D : ℝ) * (∏ p ∈ Nat.primesLE (ZZ s), (1 - w * (1 / (p : ℝ)))
              + esum (Nat.primesLE (ZZ s)) (fun p => w * (1 / (p : ℝ))) (nn s))
            + ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) := hsieve
      _ ≤ (D : ℝ) * (Real.exp (-(w * 1) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ))) + (D : ℝ) * (48 / (s : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hP htail) hD0
          linarith
      _ = (D : ℝ) * (Real.exp (-(w * 1) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ)) + 48 / (s : ℝ) ^ 2) := by ring
      _ ≤ (D : ℝ) * (C * (s : ℝ) ^ (-(w - γ))) := mul_le_mul_of_nonneg_left hc hD0
      _ ≤ (C + (s₀ : ℝ) ^ (w - γ)) * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
          have h2 : 0 ≤ (s₀ : ℝ) ^ (w - γ) * ((D : ℝ) * (s : ℝ) ^ (-(w - γ))) :=
            mul_nonneg hpow0 (mul_nonneg hD0 hrp.le)
          nlinarith [h2]
  · have htriv : ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ (D : ℝ) := by
      calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ ∑ d ∈ Icc 1 D, (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => pow_le_one₀ (by linarith) (by linarith))
        _ = (D : ℝ) := by simp
    have hone : 1 ≤ (s₀ : ℝ) ^ (w - γ) * (s : ℝ) ^ (-(w - γ)) := by
      have hsle : (s : ℝ) ≤ s₀ := by exact_mod_cast hss
      have h1 : (s : ℝ) ^ (w - γ) ≤ (s₀ : ℝ) ^ (w - γ) := Real.rpow_le_rpow hs0.le hsle ha0
      have h2 : 0 < (s : ℝ) ^ (w - γ) := Real.rpow_pos_of_pos hs0 _
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
      linarith
    calc ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe (ZZ s) d ≤ (D : ℝ) := htriv
      _ ≤ (C + (s₀ : ℝ) ^ (w - γ)) * (D : ℝ) * (s : ℝ) ^ (-(w - γ)) := by
          have h3 := mul_le_mul_of_nonneg_left hone hD0
          have h4 : 0 ≤ C * ((D : ℝ) * (s : ℝ) ^ (-(w - γ))) :=
            mul_nonneg hC0.le (mul_nonneg hD0 hrp.le)
          nlinarith [h3, h4]

/-- Two-dimensional sieve at scale `s`: a saving `s ^ (-(3 w - γ))`. -/
theorem sieve2_scale (w γ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hγ : 0 < γ)
    (ha0 : 0 ≤ 3 * w - γ) (ha2 : 3 * w - γ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ Y : ℕ, 2 ^ s ≤ Y →
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ C * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
  obtain ⟨C₁, hC₁⟩ := prod_sum_bounds nu3 3 2 (by norm_num) (by norm_num)
    (fun p hp => nu3_nonneg hp) (fun p hp => nu3_le_one hp)
    (fun p hp => nu3_le_div hp) (fun p hp => nu3_ge hp)
  obtain ⟨C, hC0, s₀, hs₀, hsc⟩ :=
    scale_bound 3 w γ C₁ (by norm_num) (by norm_num) hw0 hw1 hγ ha2
  have hs₀R : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
  have hpow0 : 0 ≤ (s₀ : ℝ) ^ (3 * w - γ) := Real.rpow_nonneg (by linarith) _
  refine ⟨C + (s₀ : ℝ) ^ (3 * w - γ), by linarith, ?_⟩
  intro s hs Y hY
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hY2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
  have hrp : 0 < (s : ℝ) ^ (-(3 * w - γ)) := Real.rpow_pos_of_pos hs0 _
  rcases le_total s₀ s with hss | hss
  · obtain ⟨hi, hb, hc⟩ := hsc s hss
    have hZ2 : 2 ≤ ZZ s := two_le_ZZ hi
    obtain ⟨hP, hΛ⟩ := hC₁ (ZZ s) hZ2 w hw0 hw1
    have hsieve := sieve2 (ZZ s) Y (nn s) (one_le_ZZ s) (nn_odd s) w hw0 hw1
    have hy0 : ∀ p ∈ Nat.primesLE (ZZ s), 0 ≤ w * nu3 p :=
      fun p hp => mul_nonneg hw0 (nu3_nonneg (Nat.prime_of_mem_primesLE hp))
    have htail : esum (Nat.primesLE (ZZ s)) (fun p => w * nu3 p) (nn s)
        ≤ Real.exp (-(nn s : ℝ)) := by
      refine (esum_le_pow_div_factorial _ _ hy0 (nn s)).trans ?_
      apply pow_div_factorial_le_exp_neg (Finset.sum_nonneg hy0)
      calc Real.exp 2 * ∑ p ∈ Nat.primesLE (ZZ s), w * nu3 p
          ≤ Real.exp 2 * (3 * Real.log (Real.log (ZZ s)) + C₁) :=
            mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 2).le
        _ ≤ nn s := hb
    have hT := sum_card_powersetCard_le (ZZ s) (nn s) hZ2
    have hT0 : (0 : ℝ) ≤ ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) :=
      Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
    have hZR : (1 : ℝ) ≤ ZZ s := by exact_mod_cast one_le_ZZ s
    have hZW : ((ZZ s : ℕ) : ℝ) ^ nn s ≤ (2 : ℝ) ^ (s / 4) := by
      exact_mod_cast ZZ_pow_nn_le s
    have hQ : ((ZZ s : ℕ) : ℝ) ^ (nn s - 1) ≤ (2 : ℝ) ^ (s / 4) :=
      (pow_le_pow_right₀ hZR (Nat.sub_le _ _)).trans hZW
    have hQ0 : (0 : ℝ) ≤ ((ZZ s : ℕ) : ℝ) ^ (nn s - 1) := by positivity
    have hWY : ((2 : ℝ) ^ (s / 4)) ^ 4 ≤ (Y : ℝ) := by
      have h1 := W_pow_four_le s
      have h2 : (2 : ℝ) ^ s ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have herr := err2_le (Y : ℝ) ((2 : ℝ) ^ (s / 4)) (((ZZ s : ℕ) : ℝ) ^ (nn s - 1))
      (∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ)) (s : ℝ)
      hs0 (W_ge_one s) (le_four_mul_W s) hWY hQ0 hQ hT0 (hT.trans hZW)
    calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 * (∏ p ∈ Nat.primesLE (ZZ s), (1 - w * nu3 p)
              + esum (Nat.primesLE (ZZ s)) (fun p => w * nu3 p) (nn s))
            + (2 * (Y : ℝ) * ((ZZ s : ℕ) : ℝ) ^ (nn s - 1)
                + (((ZZ s : ℕ) : ℝ) ^ (nn s - 1)) ^ 2)
              * ∑ k ∈ range (nn s), (((Nat.primesLE (ZZ s)).powersetCard k).card : ℝ) :=
          hsieve
      _ ≤ (Y : ℝ) ^ 2 * (Real.exp (-(w * 3) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ))) + (Y : ℝ) ^ 2 * (48 / (s : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hP htail) hY2
          linarith
      _ = (Y : ℝ) ^ 2 * (Real.exp (-(w * 3) * Real.log (Real.log (ZZ s)) + C₁)
              + Real.exp (-(nn s : ℝ)) + 48 / (s : ℝ) ^ 2) := by ring
      _ ≤ (Y : ℝ) ^ 2 * (C * (s : ℝ) ^ (-(3 * w - γ))) := mul_le_mul_of_nonneg_left hc hY2
      _ ≤ (C + (s₀ : ℝ) ^ (3 * w - γ)) * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
          have h2 : 0 ≤ (s₀ : ℝ) ^ (3 * w - γ) * ((Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ))) :=
            mul_nonneg hpow0 (mul_nonneg hY2 hrp.le)
          nlinarith [h2]
  · have h1Y : ∑ v ∈ Icc 1 Y, (1 : ℝ) = (Y : ℝ) := by simp
    have htriv : ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 := by
      calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
          ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 : ℝ) :=
            Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
              pow_le_one₀ (by linarith) (by linarith)))
        _ = ∑ u ∈ Icc 1 Y, (Y : ℝ) := Finset.sum_congr rfl (fun u _ => h1Y)
        _ = (Y : ℝ) * (Y : ℝ) := by simp
        _ = (Y : ℝ) ^ 2 := by ring
    have hone : 1 ≤ (s₀ : ℝ) ^ (3 * w - γ) * (s : ℝ) ^ (-(3 * w - γ)) := by
      have hsle : (s : ℝ) ≤ s₀ := by exact_mod_cast hss
      have h1 : (s : ℝ) ^ (3 * w - γ) ≤ (s₀ : ℝ) ^ (3 * w - γ) :=
        Real.rpow_le_rpow hs0.le hsle ha0
      have h2 : 0 < (s : ℝ) ^ (3 * w - γ) := Real.rpow_pos_of_pos hs0 _
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
      linarith
    calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ (Y : ℝ) ^ 2 := htriv
      _ ≤ (C + (s₀ : ℝ) ^ (3 * w - γ)) * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ)) := by
          have h3 := mul_le_mul_of_nonneg_left hone hY2
          have h4 : 0 ≤ C * ((Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * w - γ))) :=
            mul_nonneg hC0.le (mul_nonneg hY2 hrp.le)
          nlinarith [h3, h4]

end S302
