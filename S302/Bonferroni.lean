module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Bonferroni's inequalities with weights and an abstract form of Brun's pure sieve
-/

section Bonferroni

variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th elementary symmetric sum of the numbers `x i`, `i ∈ s`. -/
noncomputable def esum (s : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard k, ∏ i ∈ T, x i

/-- The alternating sum of the first `n` elementary symmetric sums. -/
noncomputable def altsum (s : Finset ι) (x : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * esum s x k

omit [DecidableEq ι] in
theorem esum_zero (s : Finset ι) (x : ι → ℝ) : esum s x 0 = 1 := by
  simp [esum]

omit [DecidableEq ι] in
theorem esum_empty_succ (x : ι → ℝ) (k : ℕ) : esum (∅ : Finset ι) x (k + 1) = 0 := by
  have h : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [esum, h, Finset.sum_empty]

omit [DecidableEq ι] in
theorem esum_nonneg {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) :
    0 ≤ esum s x k := by
  unfold esum
  exact Finset.sum_nonneg fun T hT =>
    Finset.prod_nonneg fun i hi => h0 i ((Finset.mem_powersetCard.mp hT).1 hi)

theorem esum_insert_succ {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → ℝ) (k : ℕ) :
    esum (insert a s) x (k + 1) = esum s x (k + 1) + x a * esum s x k := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨T₀, -, rfl⟩ := Finset.mem_image.mp hT'
    exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a T₀))
  have hinj : ∀ T₁ ∈ s.powersetCard k, ∀ T₂ ∈ s.powersetCard k,
      insert a T₁ = insert a T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ h
    have h1 : a ∉ T₁ := fun h' => ha ((Finset.mem_powersetCard.mp hT₁).1 h')
    have h2 : a ∉ T₂ := fun h' => ha ((Finset.mem_powersetCard.mp hT₂).1 h')
    have h3 := congrArg (fun T => T.erase a) h
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
  unfold esum
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
  rw [Finset.prod_insert haT]

omit [DecidableEq ι] in
theorem altsum_zero (s : Finset ι) (x : ι → ℝ) : altsum s x 0 = 0 := by
  simp [altsum]

theorem altsum_insert_succ {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → ℝ) (n : ℕ) :
    altsum (insert a s) x (n + 1) = altsum s x (n + 1) - x a * altsum s x n := by
  unfold altsum
  rw [Finset.sum_range_succ' (fun k => (-1 : ℝ) ^ k * esum (insert a s) x k) n,
    Finset.sum_range_succ' (fun k => (-1 : ℝ) ^ k * esum s x k) n]
  simp only [esum_zero, pow_zero, mul_one]
  have hterm : ∀ k ∈ range n, (-1 : ℝ) ^ (k + 1) * esum (insert a s) x (k + 1)
      = (-1 : ℝ) ^ (k + 1) * esum s x (k + 1) - x a * ((-1 : ℝ) ^ k * esum s x k) := by
    intro k _
    rw [esum_insert_succ ha, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Bonferroni's inequalities with weights, in a form without a case distinction on the parity
of `n`: the truncation error has the sign `(-1) ^ (n + 1)` and is at most the first omitted
term. -/
theorem bonferroni (s : Finset ι) (x : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, x i ≤ 1) → ∀ n : ℕ,
      0 ≤ (-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i)) ∧
        (-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i)) ≤ esum s x n := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ n
    cases n with
    | zero => norm_num [altsum_zero, esum_zero]
    | succ n =>
      have hA : altsum (∅ : Finset ι) x (n + 1) = 1 := by
        unfold altsum
        rw [Finset.sum_range_succ']
        simp [esum_zero, esum_empty_succ]
      rw [hA, esum_empty_succ]
      simp
  | insert a s ha ih =>
    intro h0 h1 n
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hxa0 : 0 ≤ x a := h0 a (Finset.mem_insert_self a s)
    have hxa1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith [h1' i hi]
    have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [h1' i hi])
        (fun i hi => by linarith [h0' i hi])
    rw [Finset.prod_insert ha]
    cases n with
    | zero =>
      have hQ0 : 0 ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := mul_nonneg (by linarith) hP0
      have hQ1 : (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ 1 := by
        calc (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ 1 * 1 :=
              mul_le_mul (by linarith) hP1 hP0 (by norm_num)
          _ = 1 := by norm_num
      simp only [altsum_zero, esum_zero, zero_add, pow_one]
      constructor <;> linarith
    | succ n =>
      obtain ⟨-, ih2⟩ := ih h0' h1' (n + 1)
      obtain ⟨ih1', -⟩ := ih h0' h1' (n + 1)
      obtain ⟨ih3, ih4⟩ := ih h0' h1' n
      rw [altsum_insert_succ ha, esum_insert_succ ha]
      have key : (-1 : ℝ) ^ (n + 1 + 1) *
          (altsum s x (n + 1) - x a * altsum s x n - (1 - x a) * ∏ i ∈ s, (1 - x i))
          = (-1 : ℝ) ^ (n + 1 + 1) * (altsum s x (n + 1) - ∏ i ∈ s, (1 - x i))
            + x a * ((-1 : ℝ) ^ (n + 1) * (altsum s x n - ∏ i ∈ s, (1 - x i))) := by
        ring
      rw [key]
      have m1 := mul_nonneg hxa0 ih3
      have m2 := mul_le_mul_of_nonneg_left ih4 hxa0
      constructor <;> linarith

theorem prod_le_altsum_of_odd {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) {n : ℕ} (hn : Odd n) :
    ∏ i ∈ s, (1 - x i) ≤ altsum s x n := by
  have h := (bonferroni s x h0 h1 n).1
  rw [Even.neg_one_pow hn.add_one, one_mul] at h
  linarith

theorem altsum_le_of_odd {s : Finset ι} {x : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) {n : ℕ} (hn : Odd n) :
    altsum s x n ≤ ∏ i ∈ s, (1 - x i) + esum s x n := by
  have h := (bonferroni s x h0 h1 n).2
  rw [Even.neg_one_pow hn.add_one, one_mul] at h
  linarith

private theorem bern (L y : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y) (n : ℕ) :
    L ^ (n + 1) + ((n : ℝ) + 1) * y * L ^ n ≤ (y + L) ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, mul_one, one_mul]
    linarith
  | succ n ih =>
    have hyL : 0 ≤ y + L := add_nonneg hy hL
    have h1 := mul_le_mul_of_nonneg_right ih hyL
    have h2 : 0 ≤ ((n : ℝ) + 1) * y * y * L ^ n := by positivity
    have e1 : (L ^ (n + 1) + ((n : ℝ) + 1) * y * L ^ n) * (y + L)
        = L ^ (n + 1 + 1) + (((n : ℝ) + 1) + 1) * y * L ^ (n + 1)
          + ((n : ℝ) + 1) * y * y * L ^ n := by ring
    have e2 : (y + L) ^ (n + 1) * (y + L) = (y + L) ^ (n + 1 + 1) := by ring
    rw [e1, e2] at h1
    push_cast
    linarith

/-- An elementary symmetric sum of nonnegative numbers is at most `Λ ^ n / n !`, where `Λ` is
their sum. -/
theorem esum_le_pow_div_factorial (s : Finset ι) (y : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ y i) → ∀ n : ℕ, esum s y n ≤ (∑ i ∈ s, y i) ^ n / (n.factorial : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ n
    cases n with
    | zero => simp [esum_zero]
    | succ n =>
      rw [esum_empty_succ, Finset.sum_empty]
      positivity
  | insert a s ha ih =>
    intro h0 n
    have h0' : ∀ i ∈ s, 0 ≤ y i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hya : 0 ≤ y a := h0 a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    cases n with
    | zero => simp [esum_zero]
    | succ n =>
      rw [esum_insert_succ ha]
      have e1 := ih h0' (n + 1)
      have e2 := ih h0' n
      have hL0 : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg h0'
      have hb := bern (∑ i ∈ s, y i) (y a) hL0 hya n
      have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
      have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have m := mul_le_mul_of_nonneg_left e2 hya
      have step : (∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ)
          + y a * ((∑ i ∈ s, y i) ^ n / (n.factorial : ℝ))
          = ((∑ i ∈ s, y i) ^ (n + 1) + ((n : ℝ) + 1) * y a * (∑ i ∈ s, y i) ^ n)
            / ((n + 1).factorial : ℝ) := by
        rw [hf]
        field_simp
      calc esum s y (n + 1) + y a * esum s y n
          ≤ (∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ)
            + y a * ((∑ i ∈ s, y i) ^ n / (n.factorial : ℝ)) := by linarith
        _ = ((∑ i ∈ s, y i) ^ (n + 1) + ((n : ℝ) + 1) * y a * (∑ i ∈ s, y i) ^ n)
            / ((n + 1).factorial : ℝ) := step
        _ ≤ (y a + ∑ i ∈ s, y i) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hb
          positivity

/-- `Λ ^ n / n !` is at most `exp (-n)` as soon as `n ≥ e² Λ`. -/
theorem pow_div_factorial_le_exp_neg {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (h : Real.exp 2 * L ≤ n) : L ^ n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ)) := by
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  -- `n ^ n / n ! ≤ exp n`
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  -- `L ≤ n / e²`
  have h2 : L ≤ (n : ℝ) * Real.exp (-2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he2]
    linarith
  have h3 : L ^ n ≤ ((n : ℝ) * Real.exp (-2)) ^ n := pow_le_pow_left₀ hL h2 n
  have h4 : ((n : ℝ) * Real.exp (-2)) ^ n = (n : ℝ) ^ n * Real.exp (-(2 * (n : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  calc L ^ n / (n.factorial : ℝ)
      ≤ ((n : ℝ) ^ n * Real.exp (-(2 * (n : ℝ)))) / (n.factorial : ℝ) := by
        rw [← h4]
        exact div_le_div_of_nonneg_right h3 hfpos.le
    _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * Real.exp (-(2 * (n : ℝ))) := by ring
    _ ≤ Real.exp n * Real.exp (-(2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Bonferroni

end S302
