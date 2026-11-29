module

public import Mathlib
public import S302.Basic
public import S302.Prune
public import S302.Truncated

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Erdős problem 302: the limit of `f(N) / N` exists

`f N` is the largest size of a subset of `{1, …, N}` without distinct `a, b, c` with
`1 / a = 1 / b + 1 / c`. For every `M`, the problem restricted to triples of parameter
`v < 2 ^ 2 ^ M` has a limit (`truncated_limit`), and it differs from the full problem by at most
`ε M * N` for all `N`, with `ε M → 0` (`pruning`). Hence `f N / N` is a Cauchy sequence.
-/

theorem limit_exists_of_mf :
    ∃ c : ℝ, Filter.Tendsto (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) Filter.atTop
      (nhds c) := by
  obtain ⟨ε, hε, hprune⟩ := pruning
  choose c hc using fun M : ℕ => truncated_limit (2 ^ 2 ^ M)
  have hclose : ∀ M N : ℕ, |(mf FreeAll (Icc 1 N) : ℝ) / N
      - (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) / N| ≤ ε M := by
    intro M N
    have h1 : (mf FreeAll (Icc 1 N) : ℝ) ≤ (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) := by
      exact_mod_cast mf_freeAll_le_mf_freeLt (2 ^ 2 ^ M) (Icc 1 N)
    have h2 := hprune M N
    have hε0 : 0 ≤ ε M := by
      have h3 := hprune M 1
      have h4 : (mf FreeAll (Icc 1 1) : ℝ) ≤ (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 1) : ℝ) := by
        exact_mod_cast mf_freeAll_le_mf_freeLt (2 ^ 2 ^ M) (Icc 1 1)
      simp only [Nat.cast_one, mul_one] at h3
      linarith
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]
      simpa using hε0
    · have hNR : (0 : ℝ) < N := by exact_mod_cast h0
      have h5 := mul_nonneg hε0 hNR.le
      rw [← sub_div, abs_div, abs_of_pos hNR, div_le_iff₀ hNR, abs_le]
      constructor
      · linarith
      · linarith
  have hcau : CauchySeq (fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N) := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨M, hM⟩ := (hε.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).exists
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.mp (hc M).cauchySeq (δ / 3) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := abs_le.mp (hclose M n)
    have h2 := abs_le.mp (hclose M N₀)
    have h3 : |(mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 n) : ℝ) / n
        - (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N₀) : ℝ) / N₀| < δ / 3 := by
      have h := hN₀ n hn
      rwa [Real.dist_eq] at h
    have h3' := abs_lt.mp h3
    show dist ((mf FreeAll (Icc 1 n) : ℝ) / n) ((mf FreeAll (Icc 1 N₀) : ℝ) / N₀) < δ
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
    · linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  exact cauchySeq_tendsto_of_complete hcau

/-- **Erdős problem 302, existence of the limit.** If `f N` is the largest size of a subset of
`{1, …, N}` containing no distinct `a, b, c` with `1 / a = 1 / b + 1 / c`, then `f N / N`
converges. -/
theorem erdos_302_limit_exists (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ∃ c : ℝ, Filter.Tendsto (fun N : ℕ => (f N : ℝ) / N) Filter.atTop (nhds c) := by
  obtain ⟨c, hc⟩ := limit_exists_of_mf
  refine ⟨c, ?_⟩
  have h : (fun N : ℕ => (f N : ℝ) / N) = fun N : ℕ => (mf FreeAll (Icc 1 N) : ℝ) / N := by
    funext N
    rw [f_eq_mf f hf N]
  rw [h]
  exact hc

end S302
