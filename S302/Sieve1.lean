module

public import Mathlib
public import S302.Sieve
public import S302.Omega

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# The one-dimensional sieve, and counting the sets of primes

`sieve1` is the abstract sieve for the divisors of `d ∈ [1, D]`: the number of `d` divisible by
all primes of `T` is `⌊D / ∏ T⌋`, so the local densities are `1 / p` and the error is `1`.
-/

theorem card_primesLE_le (Z : ℕ) : (Nat.primesLE Z).card ≤ Z := by
  have hsub : Nat.primesLE Z ⊆ Icc 1 Z := by
    intro p hp
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨h2.one_le, h1⟩
  calc (Nat.primesLE Z).card ≤ (Icc 1 Z).card := Finset.card_le_card hsub
    _ = Z := by simp

/-- The number of sets of fewer than `n` primes `≤ Z` is at most `Z ^ n`. -/
theorem sum_card_powersetCard_le (Z n : ℕ) (hZ : 2 ≤ Z) :
    ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) ≤ (Z : ℝ) ^ n := by
  have h1 : ∀ k ∈ range n, ((Nat.primesLE Z).powersetCard k).card ≤ Z ^ k := by
    intro k _
    rw [Finset.card_powersetCard]
    calc (Nat.primesLE Z).card.choose k ≤ (Nat.primesLE Z).card ^ k := Nat.choose_le_pow _ _
      _ ≤ Z ^ k := Nat.pow_le_pow_left (card_primesLE_le Z) k
  have h2 : ∑ k ∈ range n, Z ^ k ≤ Z ^ n := by
    rw [Nat.geomSum_eq hZ n]
    calc (Z ^ n - 1) / (Z - 1) ≤ Z ^ n - 1 := Nat.div_le_self _ _
      _ ≤ Z ^ n := Nat.sub_le _ _
  have h3 : ∑ k ∈ range n, ((Nat.primesLE Z).powersetCard k).card ≤ Z ^ n :=
    (Finset.sum_le_sum h1).trans h2
  exact_mod_cast h3

theorem abs_cast_div_sub_le_one (D q : ℕ) (hq : 0 < q) :
    |((D / q : ℕ) : ℝ) - (D : ℝ) * (1 / (q : ℝ))| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) / q := Nat.cast_div_le
  have h2 : (D : ℝ) / q < ((D / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR]
    have h := Nat.lt_mul_div_succ D hq
    have h3 : (D : ℝ) < ((q * (D / q + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h3
    linarith
  rw [mul_one_div, abs_le]
  constructor <;> linarith

/-- The number of `d ∈ [1, D]` divisible by all primes of `T`. -/
theorem card_filter_forall_dvd (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (D : ℕ) :
    ((Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)).card = D / ∏ x ∈ T, x := by
  have hfilter : (Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)
      = (Ioc 0 D).filter (fun d => (∏ x ∈ T, x) ∣ d) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨by omega, h2⟩, Finset.prod_primes_dvd d (fun p hp => (hT p hp).prime) h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨by omega, h2⟩, fun p hp => (Finset.dvd_prod_of_mem (fun x => x) hp).trans h⟩
  rw [hfilter, Nat.Ioc_filter_dvd_card_eq_div]

/-- The one-dimensional sieve bound. -/
theorem sieve1 (Z D n : ℕ) (hn : Odd n) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ d ∈ Icc 1 D, (1 - w) ^ omegaLe Z d ≤
      (D : ℝ) * (∏ p ∈ Nat.primesLE Z, (1 - w * (1 / (p : ℝ)))
          + esum (Nat.primesLE Z) (fun p => w * (1 / (p : ℝ))) n)
        + ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) := by
  have hcount : ∀ T ⊆ Nat.primesLE Z, T.card < n →
      |(((Icc 1 D).filter (fun d => ∀ p ∈ T, p ∣ d)).card : ℝ)
        - (D : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))| ≤ 1 := by
    intro T hT _
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hT hp)
    have hq0 : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hTp x hx).pos)
    have hprod : ∏ p ∈ T, (1 / (p : ℝ)) = 1 / ((∏ x ∈ T, x : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [card_filter_forall_dvd T hTp D, hprod]
    exact abs_cast_div_sub_le_one D _ hq0
  have h := abstract_sieve (Icc 1 D) (Nat.primesLE Z) (fun p d => p ∣ d) w hw0 hw1
    (fun p => 1 / (p : ℝ))
    (fun p _ => one_div_nonneg.mpr (Nat.cast_nonneg p))
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      show 1 / (p : ℝ) ≤ 1
      rw [div_le_one (by linarith)]
      exact h1)
    (D : ℝ) 1 (Nat.cast_nonneg D) n hn hcount
  rw [one_mul] at h
  exact h

end S302
