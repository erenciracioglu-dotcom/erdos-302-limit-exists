module

public import Mathlib
public import S302.Mertens

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Prime factors below a bound, an exponential moment, and "good" integers

`OmegaLe X n` counts the prime factors `p ≤ X` of `n` with multiplicity. The moment bound
`∑ n ≤ N, t ^ OmegaLe X n ≤ N ∏ p ≤ X, (1 + (t - 1) / (p - t))` holds for every `N` without an
error term; with Mertens' theorem it shows that integers with too many small prime factors are
rare, uniformly in `N`.
-/

/-- The number of prime factors of `n` in the set `Q`, counted with multiplicity. -/
def OmegaIn (Q : Finset ℕ) (n : ℕ) : ℕ := ∑ q ∈ Q, n.factorization q

/-- The number of prime factors `p ≤ X` of `n`, counted with multiplicity. -/
def OmegaLe (X n : ℕ) : ℕ := OmegaIn (Nat.primesLE X) n

/-- The number of distinct primes `p ≤ Z` dividing `n`. -/
def omegaLe (Z n : ℕ) : ℕ := ((Nat.primesLE Z).filter (fun p => p ∣ n)).card

theorem OmegaIn_mul (Q : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    OmegaIn Q (m * n) = OmegaIn Q m + OmegaIn Q n := by
  unfold OmegaIn
  rw [Nat.factorization_mul hm hn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => Finsupp.add_apply _ _ q

theorem OmegaLe_mul (X : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    OmegaLe X (m * n) = OmegaLe X m + OmegaLe X n :=
  OmegaIn_mul _ hm hn

theorem OmegaLe_mono {X Y : ℕ} (h : X ≤ Y) (n : ℕ) : OmegaLe X n ≤ OmegaLe Y n := by
  unfold OmegaLe OmegaIn
  exact Finset.sum_le_sum_of_subset (Nat.primesLE_mono h)

theorem omegaLe_le_OmegaLe (Z : ℕ) {n : ℕ} (hn : n ≠ 0) : omegaLe Z n ≤ OmegaLe Z n := by
  unfold omegaLe OmegaLe OmegaIn
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases h : p ∣ n
  · simp only [h, ↓reduceIte]
    exact (Nat.prime_of_mem_primesLE hp).factorization_pos_of_dvd hn h
  · simp only [h, ↓reduceIte]
    exact Nat.zero_le _

theorem omegaLe_mono {Z X : ℕ} (h : Z ≤ X) (n : ℕ) : omegaLe Z n ≤ omegaLe X n := by
  unfold omegaLe
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Nat.primesLE_mono h))

/-! ## The exponential moment -/

private theorem sum_filter_dvd (p : ℕ) (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), f n = ∑ m ∈ Icc 1 (N / p), f (p * m) := by
  have himg : (Icc 1 N).filter (fun n => p ∣ n) = (Icc 1 (N / p)).image (fun m => p * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hp h1, ?_⟩, dvd_mul_right p m⟩
      calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p h2
        _ ≤ N := Nat.mul_div_le N p
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

private theorem fact_mul_self {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).factorization p = m.factorization p + 1 := by
  rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization_self, add_comm]

private theorem fact_mul_other {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hm : m ≠ 0) : (p * m).factorization q = m.factorization q := by
  rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)), zero_add]

private theorem OmegaIn_insert {Q : Finset ℕ} {p : ℕ} (hpQ : p ∉ Q) (n : ℕ) :
    OmegaIn (insert p Q) n = n.factorization p + OmegaIn Q n := by
  unfold OmegaIn
  rw [Finset.sum_insert hpQ]

private theorem OmegaIn_mul_prime {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∉ Q) {m : ℕ} (hm : m ≠ 0) :
    OmegaIn Q (p * m) = OmegaIn Q m := by
  unfold OmegaIn
  refine Finset.sum_congr rfl fun q hq => ?_
  exact fact_mul_other hp (hQ q hq) (fun h => hpQ (h ▸ hq)) hm

/-- Splitting the integers `n ≤ N` according to whether `p` divides `n`. -/
private theorem moment_rec (t : ℝ) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∉ Q) (N : ℕ) :
    ∑ n ∈ Icc 1 N, t ^ OmegaIn (insert p Q) n + ∑ n ∈ Icc 1 (N / p), t ^ OmegaIn Q n
      = ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n
        + t * ∑ n ∈ Icc 1 (N / p), t ^ OmegaIn (insert p Q) n := by
  have s1 := Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => p ∣ n)
    (fun n => t ^ OmegaIn (insert p Q) n)
  have s2 := Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => p ∣ n)
    (fun n => t ^ OmegaIn Q n)
  have hA : ∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n), t ^ OmegaIn (insert p Q) n
      = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n), t ^ OmegaIn Q n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [OmegaIn_insert hpQ,
      Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hn).2, zero_add]
  have hB : ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), t ^ OmegaIn (insert p Q) n
      = t * ∑ m ∈ Icc 1 (N / p), t ^ OmegaIn (insert p Q) m := by
    rw [sum_filter_dvd p hp.pos N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [OmegaIn_insert hpQ, OmegaIn_insert hpQ, fact_mul_self hp hm0,
      OmegaIn_mul_prime hQ hp hpQ hm0, ← pow_succ']
    congr 1
    omega
  have hC : ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), t ^ OmegaIn Q n
      = ∑ m ∈ Icc 1 (N / p), t ^ OmegaIn Q m := by
    rw [sum_filter_dvd p hp.pos N]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [OmegaIn_mul_prime hQ hp hpQ hm0]
  linarith [s1, s2, hA, hB, hC]

/-- The exponential moment of `OmegaIn Q`: no error term, every `N`. -/
theorem moment_bound (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t < 2) (Q : Finset ℕ) :
    (∀ q ∈ Q, q.Prime) → ∀ N : ℕ,
      ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n ≤ N * ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) := by
  induction Q using Finset.induction_on with
  | empty =>
    intro _ N
    simp [OmegaIn]
  | insert p Q hpQ ih =>
    intro hQ' N
    have hp : p.Prime := hQ' p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hQ' q (Finset.mem_insert_of_mem hq)
    have ihQ := ih hQ
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpt : (0 : ℝ) < (p : ℝ) - t := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have ha0 : 0 ≤ (t - 1) / ((p : ℝ) - t) := div_nonneg (by linarith) hpt.le
    have hap : (t - 1) / ((p : ℝ) - t) * ((p : ℝ) - t) = t - 1 := div_mul_cancel₀ _ hpt.ne'
    have hc0 : 0 ≤ ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
      have : 0 ≤ (t - 1) / ((q : ℝ) - t) := div_nonneg (by linarith) (by linarith)
      linarith
    rw [Finset.prod_insert hpQ]
    generalize hc : ∏ q ∈ Q, (1 + (t - 1) / ((q : ℝ) - t)) = c at ihQ hc0 ⊢
    generalize ha : (t - 1) / ((p : ℝ) - t) = a at ha0 hap ⊢
    have ht0 : 0 ≤ t := by linarith
    have hΔ : ∀ N : ℕ, ∑ n ∈ Icc 1 N, t ^ OmegaIn (insert p Q) n
        ≤ ∑ n ∈ Icc 1 N, t ^ OmegaIn Q n + c * a * N := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N IH =>
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hlt : N / p < N := Nat.div_lt_self hN hp.one_lt
          have h1 := IH (N / p) hlt
          have h2 := ihQ (N / p)
          have hrec := moment_rec t hQ hp hpQ N
          have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
          have hk0 : (0 : ℝ) ≤ ((N / p : ℕ) : ℝ) := Nat.cast_nonneg _
          have e1 := mul_le_mul_of_nonneg_left h1 ht0
          have e2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ t - 1)
          have hcap : 0 ≤ c * a * (p : ℝ) := by positivity
          have e3 := mul_le_mul_of_nonneg_left hdiv hcap
          have e4 : c * a * (p : ℝ) * ((N : ℝ) / p) = c * a * N := by
            field_simp
          have e5 : (t - 1) * (((N / p : ℕ) : ℝ) * c) + t * (c * a * ((N / p : ℕ) : ℝ))
              = c * a * (p : ℝ) * ((N / p : ℕ) : ℝ) := by
            linear_combination (-(((N / p : ℕ) : ℝ) * c)) * hap
          linarith
    have h3 := hΔ N
    have h4 := ihQ N
    have e6 : (N : ℝ) * ((1 + a) * c) = (N : ℝ) * c + c * a * N := by ring
    rw [e6]
    linarith

/-- With Mertens' theorem the product in `moment_bound` is `O((log X) ^ (t - 1))`. -/
theorem prod_moment_le (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∏ p ∈ Nat.primesLE X, (1 + (t - 1) / ((p : ℝ) - t))
        ≤ C * Real.exp ((t - 1) * Real.log (Real.log X)) := by
  obtain ⟨C₀, hC₀⟩ := mertens_upper
  refine ⟨Real.exp ((t - 1) * (C₀ + 3)), Real.exp_pos _, fun X hX => ?_⟩
  have ht0 : 0 ≤ t - 1 := by linarith
  -- one factor
  have hfac : ∀ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
      ≤ (t - 1) * (1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hpt : (0 : ℝ) < (p : ℝ) - t := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : 1 / ((p : ℝ) - t) ≤ 3 / ((p : ℝ) - 1) - 2 / (p : ℝ) := by
      rw [div_sub_div _ _ hp1.ne' hp0.ne', div_le_div_iff₀ hpt (mul_pos hp1 hp0)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2) (by linarith : (0 : ℝ) ≤ 3 - t)]
    have h2 : 3 / ((p : ℝ) - 1) - 2 / (p : ℝ)
        = 1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by ring
    calc (t - 1) / ((p : ℝ) - t) = (t - 1) * (1 / ((p : ℝ) - t)) := by ring
      _ ≤ (t - 1) * (3 / ((p : ℝ) - 1) - 2 / (p : ℝ)) := mul_le_mul_of_nonneg_left h1 ht0
      _ = _ := by rw [h2]
  have hsum : ∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
      ≤ (t - 1) * (Real.log (Real.log X) + C₀ + 3) := by
    calc ∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)
        ≤ ∑ p ∈ Nat.primesLE X,
            (t - 1) * (1 / (p : ℝ) + 3 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) :=
          Finset.sum_le_sum hfac
      _ = (t - 1) * (∑ p ∈ Nat.primesLE X, 1 / (p : ℝ)
            + 3 * ∑ p ∈ Nat.primesLE X, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (t - 1) * (Real.log (Real.log X) + C₀ + 3) := by
          apply mul_le_mul_of_nonneg_left _ ht0
          have h1 := hC₀ X hX
          have h2 := sum_primesLE_inv_pred_sub_inv_le_one X hX
          linarith
  calc ∏ p ∈ Nat.primesLE X, (1 + (t - 1) / ((p : ℝ) - t))
      ≤ ∏ p ∈ Nat.primesLE X, Real.exp ((t - 1) / ((p : ℝ) - t)) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have : 0 ≤ (t - 1) / ((p : ℝ) - t) := div_nonneg ht0 (by linarith)
          linarith
        · linarith [Real.add_one_le_exp ((t - 1) / ((p : ℝ) - t))]
    _ = Real.exp (∑ p ∈ Nat.primesLE X, (t - 1) / ((p : ℝ) - t)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((t - 1) * (Real.log (Real.log X) + C₀ + 3)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp ((t - 1) * (C₀ + 3)) * Real.exp ((t - 1) * Real.log (Real.log X)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ## Good integers -/

/-- `n` has at most `(101/100) m log 2` prime factors below `2 ^ 2 ^ (m + 1)`, for every
`m ≥ M`. -/
def Good (M n : ℕ) : Prop :=
  ∀ m : ℕ, M ≤ m → (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) ≤ 101 / 100 * (m * Real.log 2)

/-- At the scale `2 ^ j` a good integer has at most `(101/100) log j` prime factors. -/
theorem Good.omega_le {M n m j : ℕ} (h : Good M n) (hm : M ≤ m) (hj1 : 2 ^ m ≤ j)
    (hj2 : j ≤ 2 ^ (m + 1)) : (OmegaLe (2 ^ j) n : ℝ) ≤ 101 / 100 * Real.log j := by
  have h1 : OmegaLe (2 ^ j) n ≤ OmegaLe (2 ^ 2 ^ (m + 1)) n :=
    OmegaLe_mono (Nat.pow_le_pow_right (by norm_num) hj2) n
  have h2 := h m hm
  have h3 : (m : ℝ) * Real.log 2 ≤ Real.log j := by
    have hle : ((2 : ℝ) ^ m) ≤ j := by exact_mod_cast hj1
    calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
      _ ≤ Real.log j := Real.log_le_log (by positivity) hle
  have h4 : (OmegaLe (2 ^ j) n : ℝ) ≤ (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Markov's inequality for the exponential moment at one checkpoint. -/
private theorem bad_at (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ X : ℕ, 2 ≤ X →
      ∏ p ∈ Nat.primesLE X, (1 + ((101 / 100 : ℝ) - 1) / ((p : ℝ) - 101 / 100))
        ≤ C * Real.exp (((101 / 100 : ℝ) - 1) * Real.log (Real.log X)))
    (m N : ℕ) :
    (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ C * Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m * N := by
  have hlt0 : 0 ≤ Real.log (101 / 100) := Real.log_nonneg (by norm_num)
  have hexp : Real.exp (Real.log (101 / 100)) = 101 / 100 := Real.exp_log (by norm_num)
  have hpow : ∀ k : ℕ, ((101 / 100 : ℝ)) ^ k = Real.exp (k * Real.log (101 / 100)) := by
    intro k
    rw [Real.exp_nat_mul, hexp]
  have hX : 2 ≤ 2 ^ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hLL : Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)) ≤ ((m : ℝ) + 1) * Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have e1 : Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) * Real.log 2 := by
      have h : ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (m + 1) : ℕ) := by norm_cast
      rw [h, Real.log_pow]
      norm_cast
    rw [e1, Real.log_mul (by positivity) hl2.ne', Real.log_pow]
    have := Real.log_nonpos hl2.le hl2'
    push_cast
    linarith
  have hmarkov : (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := by
    rw [Finset.mul_sum]
    calc (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
        = ∑ n ∈ (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)), (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
          < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)),
            Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
              * (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := (Finset.mem_filter.mp hn).2
          rw [hpow, ← Real.exp_add]
          apply Real.one_le_exp
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)
            - 101 / 100 * (m * Real.log 2)) hlt0
          linarith
      _ ≤ ∑ n ∈ Icc 1 N, Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
              * (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  have hmom : ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n
      ≤ N * (C * Real.exp (((101 / 100 : ℝ) - 1)
          * Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)))) := by
    have h1 := moment_bound (101 / 100) (by norm_num) (by norm_num)
      (Nat.primesLE (2 ^ 2 ^ (m + 1))) (fun q hq => Nat.prime_of_mem_primesLE hq) N
    have h2 := hC (2 ^ 2 ^ (m + 1)) hX
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
  have hstep : Real.exp (((101 / 100 : ℝ) - 1)
        * Real.log (Real.log ((2 ^ 2 ^ (m + 1) : ℕ) : ℝ)))
      ≤ Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have h100 : ((101 / 100 : ℝ) - 1) = 1 / 100 := by norm_num
    rw [h100]
    linarith
  have hexpeq : Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2))
      = Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
        < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℝ)
      ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * ∑ n ∈ Icc 1 N, (101 / 100 : ℝ) ^ OmegaLe (2 ^ 2 ^ (m + 1)) n := hmarkov
    _ ≤ Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * (N * (C * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        refine hmom.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact mul_le_mul_of_nonneg_left hstep hC0.le
    _ = C * (Real.exp (-(101 / 100 * (m * Real.log 2)) * Real.log (101 / 100))
        * Real.exp (1 / 100 * (((m : ℝ) + 1) * Real.log 2))) * N := by ring
    _ = C * (Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m) * N := by
        rw [hexpeq]
    _ = C * Real.exp (1 / 100 * Real.log 2)
        * Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) ^ m * N := by
        ring

open Classical in
/-- Integers that are not good are rare, uniformly in `N`. -/
theorem bad_count : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    (((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℝ) ≤ ε M * N := by
  obtain ⟨C, hC0, hC⟩ := prod_moment_le (101 / 100) (by norm_num) (by norm_num)
  have hδ0 : 0 < Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : (1 : ℝ) / 101 < Real.log (101 / 100) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 101)
        (by norm_num)
      have e : (1 : ℝ) / (1 - 1 / 101) = 101 / 100 := by norm_num
      rw [e] at h
      exact h
    apply mul_pos hl2
    linarith
  set r : ℝ := Real.exp (-(Real.log 2 * (101 / 100 * Real.log (101 / 100) - 1 / 100))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    calc r < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  set K : ℝ := C * Real.exp (1 / 100 * Real.log 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0.le (Real.exp_pos _).le
  refine ⟨fun M => K * (r ^ M / (1 - r)), ?_, fun M N => ?_⟩
  · have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h2 := (h1.div_const (1 - r)).const_mul K
    simpa using h2
  · have hw : ∀ n ∈ (Icc 1 N).filter (fun n => ¬ Good M n), ∃ m : ℕ, M ≤ m ∧
        (101 / 100 * (m * Real.log 2) : ℝ) < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ) := by
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      unfold Good at h
      push Not at h
      exact h
    choose! w hw1 hw2 using hw
    have hsub : (Icc 1 N).filter (fun n => ¬ Good M n)
        ⊆ (((Icc 1 N).filter (fun n => ¬ Good M n)).image w).biUnion
          (fun m => (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
            < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))) := by
      intro n hn
      rw [Finset.mem_biUnion]
      exact ⟨w n, Finset.mem_image_of_mem w hn,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hw2 n hn⟩⟩
    have hcard : ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
        ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, K * r ^ m * N := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le
        (s := ((Icc 1 N).filter (fun n => ¬ Good M n)).image w)
        (t := fun m => (Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
            < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ)))
      have h3 : ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
          ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w,
            ((((Icc 1 N).filter (fun n => (101 / 100 * (m * Real.log 2) : ℝ)
              < (OmegaLe (2 ^ 2 ^ (m + 1)) n : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      exact h3.trans (Finset.sum_le_sum fun m _ => bad_at C hC0 hC m N)
    have hS : ∀ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, M ≤ m := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      exact hw1 n hn
    have hgeo : ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m
        ≤ r ^ M / (1 - r) := by
      have hsub2 : ((Icc 1 N).filter (fun n => ¬ Good M n)).image w
          ⊆ Finset.Ico M ((((Icc 1 N).filter (fun n => ¬ Good M n)).image w).sup id + 1) := by
        intro m hm
        rw [Finset.mem_Ico]
        exact ⟨hS m hm, Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
      calc ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m
          ≤ ∑ m ∈ Finset.Ico M
              ((((Icc 1 N).filter (fun n => ¬ Good M n)).image w).sup id + 1), r ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
        _ ≤ r ^ M / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
    calc ((((Icc 1 N).filter (fun n => ¬ Good M n)).card : ℕ) : ℝ)
        ≤ ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, K * r ^ m * N := hcard
      _ = K * N * ∑ m ∈ ((Icc 1 N).filter (fun n => ¬ Good M n)).image w, r ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ K * N * (r ^ M / (1 - r)) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = K * (r ^ M / (1 - r)) * N := by ring

end S302
