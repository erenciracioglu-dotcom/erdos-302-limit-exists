module

public import Mathlib
public import S302.Bonferroni

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Brun's pure sieve in an abstract form

`Ω` is a finite "box", `D p ω` says that the prime `p` divides the value at `ω`. If the number
of `ω` with `D p ω` for all `p ∈ T` is `V * ∏ p ∈ T, ν p` up to an error `R`, for all sets `T`
of fewer than `n` primes, then the sum of the weights `(1 - w) ^ #{p ∈ Ps : D p ω}` is at most
`V * (∏ p ∈ Ps, (1 - w ν p) + e_n(w ν))` plus `R` times the number of sets `T`.
-/

theorem abstract_sieve {α : Type*} (Ω : Finset α) (Ps : Finset ℕ) (D : ℕ → α → Prop)
    [∀ p, DecidablePred (D p)]
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ν : ℕ → ℝ)
    (hν0 : ∀ p ∈ Ps, 0 ≤ ν p) (hν1 : ∀ p ∈ Ps, ν p ≤ 1)
    (V R : ℝ) (hV : 0 ≤ V) (n : ℕ) (hn : Odd n)
    (hcount : ∀ T ⊆ Ps, T.card < n →
      |((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p| ≤ R) :
    ∑ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card ≤
      V * (∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n)
        + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
  classical
  -- pointwise Bonferroni
  have hpt : ∀ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card
      ≤ altsum Ps (fun p => if D p ω then w else 0) n := by
    intro ω _
    have e : (1 - w) ^ (Ps.filter (fun p => D p ω)).card
        = ∏ p ∈ Ps, (1 - (if D p ω then w else 0)) := by
      have h1 : ∀ p ∈ Ps, (1 - (if D p ω then w else 0) : ℝ)
          = if D p ω then (1 - w) else 1 := by
        intro p _
        by_cases h : D p ω <;> simp [h]
      rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
        mul_one]
    rw [e]
    refine prod_le_altsum_of_odd (fun p _ => ?_) (fun p _ => ?_) hn
    · by_cases h : D p ω <;> simp [h, hw0]
    · by_cases h : D p ω <;> simp [h, hw1]
  -- the elementary symmetric sums of the indicator weights
  have hes : ∀ ω, ∀ k, esum Ps (fun p => if D p ω then w else 0) k
      = ∑ T ∈ Ps.powersetCard k, if (∀ p ∈ T, D p ω) then w ^ k else 0 := by
    intro ω k
    unfold esum
    refine Finset.sum_congr rfl fun T hT => ?_
    show (∏ p ∈ T, if D p ω then w else 0) = _
    rw [Finset.prod_ite_zero, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
  -- summing over the box
  have hk : ∀ k, ∑ ω ∈ Ω, (-1 : ℝ) ^ k * esum Ps (fun p => if D p ω then w else 0) k
      = ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
    intro k
    calc ∑ ω ∈ Ω, (-1 : ℝ) ^ k * esum Ps (fun p => if D p ω then w else 0) k
        = (-1 : ℝ) ^ k * ∑ ω ∈ Ω, ∑ T ∈ Ps.powersetCard k,
            (if (∀ p ∈ T, D p ω) then w ^ k else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by rw [hes]
      _ = (-1 : ℝ) ^ k * ∑ T ∈ Ps.powersetCard k, ∑ ω ∈ Ω,
            (if (∀ p ∈ T, D p ω) then w ^ k else 0) := by
          rw [Finset.sum_comm]
      _ = (-1 : ℝ) ^ k * ∑ T ∈ Ps.powersetCard k,
            w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ T ∈ Ps.powersetCard k,
            (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
  have hsum : ∑ ω ∈ Ω, altsum Ps (fun p => if D p ω then w else 0) n
      = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := by
    unfold altsum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hk k
  -- the main term
  have hV' : V * altsum Ps (fun p => w * ν p) n
      = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) := by
    unfold altsum esum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
    ring
  -- comparison term by term
  have hterm : ∀ k ∈ range n, ∀ T ∈ Ps.powersetCard k,
      (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ)
        ≤ (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) + R := by
    intro k hk' T hT
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hc := hcount T hTsub (by rw [hTcard]; exact Finset.mem_range.mp hk')
    have habs : |(-1 : ℝ) ^ k * w ^ k| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hw0 k)]
      exact pow_le_one₀ hw0 hw1
    have h1 : (-1 : ℝ) ^ k * w ^ k *
        (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p) ≤ R := by
      calc (-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)
          ≤ |(-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)| :=
            le_abs_self _
        _ = |(-1 : ℝ) ^ k * w ^ k| *
            |((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p| :=
            abs_mul _ _
        _ ≤ 1 * R := mul_le_mul habs hc (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have h2 : (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ)
        = (-1 : ℝ) ^ k * w ^ k *
            (((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) - V * ∏ p ∈ T, ν p)
          + (-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) := by ring
    rw [h2]
    linarith
  have hb : altsum Ps (fun p => w * ν p) n
      ≤ ∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n :=
    altsum_le_of_odd (s := Ps) (x := fun p => w * ν p)
      (fun p hp => mul_nonneg hw0 (hν0 p hp))
      (fun p hp => by
        calc w * ν p ≤ 1 * 1 := mul_le_mul hw1 (hν1 p hp) (hν0 p hp) zero_le_one
          _ = 1 := one_mul 1) hn
  calc ∑ ω ∈ Ω, (1 - w) ^ (Ps.filter (fun p => D p ω)).card
      ≤ ∑ ω ∈ Ω, altsum Ps (fun p => if D p ω then w else 0) n := Finset.sum_le_sum hpt
    _ = ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          (-1 : ℝ) ^ k * w ^ k * ((Ω.filter (fun ω => ∀ p ∈ T, D p ω)).card : ℝ) := hsum
    _ ≤ ∑ k ∈ range n, ∑ T ∈ Ps.powersetCard k,
          ((-1 : ℝ) ^ k * w ^ k * (V * ∏ p ∈ T, ν p) + R) :=
        Finset.sum_le_sum fun k hk' => Finset.sum_le_sum fun T hT => hterm k hk' T hT
    _ = V * altsum Ps (fun p => w * ν p) n
          + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
        rw [hV', Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ V * (∏ p ∈ Ps, (1 - w * ν p) + esum Ps (fun p => w * ν p) n)
          + R * ∑ k ∈ range n, ((Ps.powersetCard k).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb hV
        linarith

end S302
