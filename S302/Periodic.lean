module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Sums of periodic functions

Elementary counting for functions `ℕ → ℝ` that are invariant under `x ↦ x + q`:
sums over blocks, over windows `[1, Y]`, and the "Chinese remainder" product formula for two
coprime periods. Everything is stated for sums of real functions, so no residue rings are needed.
-/

/-- Invariance under adding `q` gives invariance under adding multiples of `q`. -/
theorem periodic_mul_add (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (k j : ℕ) :
    f (q * k + j) = f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : q * (k + 1) + j = (q * k + j) + q := by ring
    rw [h, hf, ih]

/-- A `q`-periodic function has the same sum over every window of length `q`. -/
theorem sum_range_shift (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (a : ℕ) :
    ∑ j ∈ range q, f (a + j) = ∑ j ∈ range q, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : ∑ j ∈ range (q + 1), f (a + j) = ∑ j ∈ range q, f (a + j) + f (a + q) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ j ∈ range (q + 1), f (a + j) = ∑ j ∈ range q, f (a + (j + 1)) + f (a + 0) :=
      Finset.sum_range_succ' _ _
    have h3 : ∑ j ∈ range q, f (a + 1 + j) = ∑ j ∈ range q, f (a + (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    have h4 : f (a + q) = f a := hf a
    have h5 : f (a + 0) = f a := by simp
    rw [h3]
    linarith

/-- Splitting `range (a * b)` into `b` blocks of length `a`. -/
theorem sum_range_mul_block (h : ℕ → ℝ) (a b : ℕ) :
    ∑ x ∈ range (a * b), h x = ∑ k ∈ range b, ∑ i ∈ range a, h (a * k + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The sum of a `q`-periodic function over `k` full periods. -/
theorem sum_range_mul_periodic (f : ℕ → ℝ) (q : ℕ) (hf : ∀ x, f (x + q) = f x) (k : ℕ) :
    ∑ x ∈ range (q * k), f x = k * ∑ j ∈ range q, f j := by
  rw [sum_range_mul_block]
  have h : ∀ k' ∈ range k, ∑ i ∈ range q, f (q * k' + i) = ∑ j ∈ range q, f j := by
    intro k' _
    apply Finset.sum_congr rfl
    intro i _
    exact periodic_mul_add f q hf k' i
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A nonnegative `q`-periodic function summed over `[1, Y]`: between `⌊Y/q⌋` and `⌊Y/q⌋ + 1`
full periods. -/
theorem sum_Icc_periodic_bounds (f : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (hf : ∀ x, f (x + q) = f x)
    (h0 : ∀ x, 0 ≤ f x) (Y : ℕ) :
    ((Y / q : ℕ) : ℝ) * ∑ j ∈ range q, f j ≤ ∑ x ∈ Icc 1 Y, f x ∧
      ∑ x ∈ Icc 1 Y, f x ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ j ∈ range q, f j := by
  have hwin : ∀ m : ℕ, ∑ x ∈ Ico 1 (1 + q * m), f x = (m : ℝ) * ∑ j ∈ range q, f j := by
    intro m
    have hg : ∀ x, f (1 + (x + q)) = f (1 + x) := by
      intro x
      have h : 1 + (x + q) = (1 + x) + q := by ring
      rw [h, hf]
    have e1 : ∑ x ∈ Ico 1 (1 + q * m), f x = ∑ k ∈ range (q * m), f (1 + k) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have e2 : ∑ k ∈ range (q * m), f (1 + k) = (m : ℝ) * ∑ j ∈ range q, f (1 + j) :=
      sum_range_mul_periodic (fun x => f (1 + x)) q hg m
    have e3 : ∑ j ∈ range q, f (1 + j) = ∑ j ∈ range q, f j := sum_range_shift f q hf 1
    rw [e1, e2, e3]
  constructor
  · rw [← hwin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_Icc]
      have h := Nat.mul_div_le Y q
      omega
    · intro x _ _
      exact h0 x
  · have h1 : ((Y / q : ℕ) : ℝ) + 1 = ((Y / q + 1 : ℕ) : ℝ) := by norm_num
    rw [h1, ← hwin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ico]
      have h := Nat.lt_mul_div_succ Y hq
      omega
    · intro x _ _
      exact h0 x

/-- If `a` and `b` are coprime and `g` is `b`-periodic, then `k ↦ i + a * k` runs through a
full period of `g`. -/
theorem sum_range_coprime_shift (g : ℕ → ℝ) (a b i : ℕ) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hg : ∀ x, g (x + b) = g x) :
    ∑ k ∈ range b, g (i + a * k) = ∑ y ∈ range b, g y := by
  have hmod : ∀ x, g (x % b) = g x := by
    intro x
    have h := periodic_mul_add g b hg (x / b) (x % b)
    rw [Nat.div_add_mod] at h
    exact h.symm
  have hinj : ∀ k ∈ range b, ∀ k' ∈ range b,
      (i + a * k) % b = (i + a * k') % b → k = k' := by
    intro k hk k' hk' h
    have h1 : i + a * k ≡ i + a * k' [MOD b] := h
    have h2 : a * k ≡ a * k' [MOD b] := Nat.ModEq.add_left_cancel' i h1
    have h3 : k ≡ k' [MOD b] := Nat.ModEq.cancel_left_of_coprime hab.symm h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 (mem_range.mp hk) (mem_range.mp hk')
  have himg : (range b).image (fun k => (i + a * k) % b) = range b := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hb)
    · have hc : ((range b).image (fun k => (i + a * k) % b)).card = (range b).card := by
        apply Finset.card_image_of_injOn
        intro k hk k' hk' h
        exact hinj k (Finset.mem_coe.mp hk) k' (Finset.mem_coe.mp hk') h
      exact hc.ge
  calc ∑ k ∈ range b, g (i + a * k) = ∑ k ∈ range b, g ((i + a * k) % b) :=
        Finset.sum_congr rfl (fun k _ => (hmod _).symm)
    _ = ∑ y ∈ (range b).image (fun k => (i + a * k) % b), g y :=
        (Finset.sum_image hinj).symm
    _ = ∑ y ∈ range b, g y := by rw [himg]

/-- Product formula for two coprime periods (one variable). -/
theorem sum_range_mul_coprime (f g : ℕ → ℝ) (a b : ℕ) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hf : ∀ x, f (x + a) = f x) (hg : ∀ x, g (x + b) = g x) :
    ∑ x ∈ range (a * b), f x * g x = (∑ x ∈ range a, f x) * ∑ y ∈ range b, g y := by
  have h1 : ∀ k ∈ range b, ∑ i ∈ range a, f (a * k + i) * g (a * k + i)
      = ∑ i ∈ range a, f i * g (i + a * k) := by
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [periodic_mul_add f a hf k i, add_comm (a * k) i]
  have h2 : ∀ i ∈ range a, ∑ k ∈ range b, f i * g (i + a * k) = f i * ∑ y ∈ range b, g y := by
    intro i _
    rw [← Finset.mul_sum, sum_range_coprime_shift g a b i hb hab hg]
  calc ∑ x ∈ range (a * b), f x * g x
      = ∑ k ∈ range b, ∑ i ∈ range a, f (a * k + i) * g (a * k + i) :=
        sum_range_mul_block (fun x => f x * g x) a b
    _ = ∑ k ∈ range b, ∑ i ∈ range a, f i * g (i + a * k) := Finset.sum_congr rfl h1
    _ = ∑ i ∈ range a, ∑ k ∈ range b, f i * g (i + a * k) := Finset.sum_comm
    _ = ∑ i ∈ range a, f i * ∑ y ∈ range b, g y := Finset.sum_congr rfl h2
    _ = (∑ x ∈ range a, f x) * ∑ y ∈ range b, g y := (Finset.sum_mul _ _ _).symm

/-- Product formula for two coprime periods (two variables). -/
theorem sum_range_mul_coprime₂ (F G : ℕ → ℕ → ℝ) (a b : ℕ) (hb : 0 < b)
    (hab : Nat.Coprime a b)
    (hF1 : ∀ u v, F (u + a) v = F u v) (hF2 : ∀ u v, F u (v + a) = F u v)
    (hG1 : ∀ u v, G (u + b) v = G u v) (hG2 : ∀ u v, G u (v + b) = G u v) :
    ∑ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v =
      (∑ u ∈ range a, ∑ v ∈ range a, F u v) * ∑ u ∈ range b, ∑ v ∈ range b, G u v := by
  have h1 : ∀ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v =
      (∑ v ∈ range a, F u v) * ∑ v ∈ range b, G u v := by
    intro u _
    exact sum_range_mul_coprime (F u) (G u) a b hb hab (hF2 u) (hG2 u)
  have hf : ∀ u, ∑ v ∈ range a, F (u + a) v = ∑ v ∈ range a, F u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hF1 u v)
  have hg : ∀ u, ∑ v ∈ range b, G (u + b) v = ∑ v ∈ range b, G u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hG1 u v)
  calc ∑ u ∈ range (a * b), ∑ v ∈ range (a * b), F u v * G u v
      = ∑ u ∈ range (a * b), (∑ v ∈ range a, F u v) * ∑ v ∈ range b, G u v :=
        Finset.sum_congr rfl h1
    _ = (∑ u ∈ range a, ∑ v ∈ range a, F u v) * ∑ u ∈ range b, ∑ v ∈ range b, G u v :=
        sum_range_mul_coprime (fun u => ∑ v ∈ range a, F u v) (fun u => ∑ v ∈ range b, G u v)
          a b hb hab hf hg

/-- Two-variable version of `sum_Icc_periodic_bounds`. -/
theorem sum_Icc_periodic_bounds₂ (F : ℕ → ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hF1 : ∀ u v, F (u + q) v = F u v) (hF2 : ∀ u v, F u (v + q) = F u v)
    (h0 : ∀ u v, 0 ≤ F u v) (Y : ℕ) :
    ((Y / q : ℕ) : ℝ) ^ 2 * (∑ u ∈ range q, ∑ v ∈ range q, F u v) ≤
        ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v ∧
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v ≤
        (((Y / q : ℕ) : ℝ) + 1) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v := by
  have hk0 : (0 : ℝ) ≤ ((Y / q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs0 : ∀ u, 0 ≤ ∑ v ∈ range q, F u v := fun u => Finset.sum_nonneg (fun v _ => h0 u v)
  have hsper : ∀ u, ∑ v ∈ range q, F (u + q) v = ∑ v ∈ range q, F u v :=
    fun u => Finset.sum_congr rfl (fun v _ => hF1 u v)
  have hin : ∀ u, ((Y / q : ℕ) : ℝ) * ∑ v ∈ range q, F u v ≤ ∑ v ∈ Icc 1 Y, F u v ∧
      ∑ v ∈ Icc 1 Y, F u v ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ v ∈ range q, F u v :=
    fun u => sum_Icc_periodic_bounds (F u) q hq (hF2 u) (h0 u) Y
  have hout : ((Y / q : ℕ) : ℝ) * (∑ u ∈ range q, ∑ v ∈ range q, F u v)
        ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v ∧
      ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v
        ≤ (((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ range q, ∑ v ∈ range q, F u v :=
    sum_Icc_periodic_bounds (fun u => ∑ v ∈ range q, F u v) q hq hsper hs0 Y
  constructor
  · calc ((Y / q : ℕ) : ℝ) ^ 2 * (∑ u ∈ range q, ∑ v ∈ range q, F u v)
        = ((Y / q : ℕ) : ℝ) * (((Y / q : ℕ) : ℝ) * ∑ u ∈ range q, ∑ v ∈ range q, F u v) := by
          ring
      _ ≤ ((Y / q : ℕ) : ℝ) * ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v :=
          mul_le_mul_of_nonneg_left hout.1 hk0
      _ = ∑ u ∈ Icc 1 Y, ((Y / q : ℕ) : ℝ) * ∑ v ∈ range q, F u v := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v := Finset.sum_le_sum (fun u _ => (hin u).1)
  · calc ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v
        ≤ ∑ u ∈ Icc 1 Y, (((Y / q : ℕ) : ℝ) + 1) * ∑ v ∈ range q, F u v :=
          Finset.sum_le_sum (fun u _ => (hin u).2)
      _ = (((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ Icc 1 Y, ∑ v ∈ range q, F u v :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((Y / q : ℕ) : ℝ) + 1)
            * ((((Y / q : ℕ) : ℝ) + 1) * ∑ u ∈ range q, ∑ v ∈ range q, F u v) :=
          mul_le_mul_of_nonneg_left hout.2 (by linarith)
      _ = (((Y / q : ℕ) : ℝ) + 1) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v := by ring

/-- Counting in a box: for `F` with values in `[0, 1]` and period `q` in both variables, the sum
over `[1, Y]²` is `(Y / q)² · S` up to `2 Y q + q²`, where `S` is the sum over one period. -/
theorem box_count_periodic (F : ℕ → ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hF1 : ∀ u v, F (u + q) v = F u v) (hF2 : ∀ u v, F u (v + q) = F u v)
    (h0 : ∀ u v, 0 ≤ F u v) (h1 : ∀ u v, F u v ≤ 1) (Y : ℕ) :
    |∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v
        - ((Y : ℝ) / q) ^ 2 * ∑ u ∈ range q, ∑ v ∈ range q, F u v|
      ≤ 2 * (Y : ℝ) * q + (q : ℝ) ^ 2 := by
  have hS0 : 0 ≤ ∑ u ∈ range q, ∑ v ∈ range q, F u v :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => h0 u v))
  have hSle : ∑ u ∈ range q, ∑ v ∈ range q, F u v ≤ (q : ℝ) ^ 2 := by
    calc ∑ u ∈ range q, ∑ v ∈ range q, F u v ≤ ∑ u ∈ range q, ∑ v ∈ range q, (1 : ℝ) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => h1 u v))
      _ = (q : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          ring
  obtain ⟨hlo, hhi⟩ := sum_Icc_periodic_bounds₂ F q hq hF1 hF2 h0 Y
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hk0 : (0 : ℝ) ≤ ((Y / q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk1 : ((Y / q : ℕ) : ℝ) ≤ (Y : ℝ) / q := Nat.cast_div_le
  have hk2 : (Y : ℝ) / q < ((Y / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR]
    have h := Nat.lt_mul_div_succ Y hq
    have h2 : (Y : ℝ) < ((q * (Y / q + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hy0 : (0 : ℝ) ≤ (Y : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hYq : (Y : ℝ) = ((Y : ℝ) / q) * q := by field_simp
  generalize (∑ u ∈ range q, ∑ v ∈ range q, F u v) = S at hS0 hSle hlo hhi ⊢
  generalize (∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, F u v) = N at hlo hhi ⊢
  generalize ((Y / q : ℕ) : ℝ) = k at hk0 hk1 hk2 hlo hhi
  generalize (Y : ℝ) / q = y at hk1 hk2 hy0 hYq ⊢
  have e1 : k ^ 2 * S ≤ y ^ 2 * S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk1 2) hS0
  have e2 : y ^ 2 * S ≤ (k + 1) ^ 2 * S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hk2.le 2) hS0
  have e3 : (2 * k + 1) * S ≤ (2 * y + 1) * (q : ℝ) ^ 2 :=
    mul_le_mul (by linarith) hSle hS0 (by linarith)
  have e4 : (2 * y + 1) * (q : ℝ) ^ 2 = 2 * (Y : ℝ) * q + (q : ℝ) ^ 2 := by
    rw [hYq]
    ring
  rw [abs_le]
  constructor
  · nlinarith [e1, e2, e3, e4, hlo, hhi]
  · nlinarith [e1, e2, e3, e4, hlo, hhi]

end S302
