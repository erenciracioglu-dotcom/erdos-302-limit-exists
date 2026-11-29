module

public import Mathlib
public import S302.Periodic
public import S302.Rough

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# The truncated problem has a limit

Fix `K`. By `mf_decomp`, `g N = mf (FreeLt K) (Icc 1 N)` is the sum of `hT K (N / r)` over the
rough numbers `r ≤ N`, where `hT K m` is the largest free set of smooth numbers up to `m`.
Writing `hT K m` as the sum of its increments `HT K n` and exchanging the sums,
`g N = ∑ n ≤ N, HT K n * #{r ≤ N / n rough}`. The number of rough `r ≤ x` is `ρ x + O(1)`, and
`hT K N = O(√N)`, so `g N / N = ρ ∑ n ≤ N, HT K n / n + O(1 / √N)`. The partial sums are
monotone and bounded, hence convergent.
-/

/-! ## Increments -/

/-- The largest set of `2 K`-smooth numbers up to `m` without triples of parameter `< K`. -/
noncomputable def hT (K m : ℕ) : ℕ := mf (FreeLt K) (Sm (2 * K) m)

theorem hT_mono (K : ℕ) {m m' : ℕ} (h : m ≤ m') : hT K m ≤ hT K m' :=
  mf_mono (Sm_mono _ h)

theorem Sm_zero (k : ℕ) : Sm k 0 = ∅ := by
  unfold Sm
  rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.filter_empty]

theorem hT_zero (K : ℕ) : hT K 0 = 0 := by
  have h := mf_le_card (FreeLt K) (Sm (2 * K) 0)
  rw [Sm_zero, Finset.card_empty] at h
  exact Nat.le_zero.mp h

theorem hT_le (K m : ℕ) : hT K m ≤ 2 ^ (Nat.primesBelow (2 * K)).card * Nat.sqrt m :=
  (mf_le_card _ _).trans (card_Sm_le _ _)

/-- The increments of `hT K`. -/
noncomputable def HT (K n : ℕ) : ℕ := hT K n - hT K (n - 1)

theorem sum_HT (K m : ℕ) : ∑ n ∈ Icc 1 m, HT K n = hT K m := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty, hT_zero]
  | succ m ih =>
    have hm : hT K m ≤ hT K (m + 1) := hT_mono K (Nat.le_succ m)
    rw [Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega), ih]
    unfold HT
    rw [Nat.add_sub_cancel]
    omega

/-! ## Rough numbers in an interval -/

/-- The number of `r ∈ [1, x]` coprime to all primes below `2 K`. -/
def Rc (K x : ℕ) : ℕ := ((Icc 1 x).filter (fun r => Nat.Coprime r (Q (2 * K)))).card

/-- The truncated problem as a sum over the increments. -/
theorem g_eq_sum (K N : ℕ) :
    mf (FreeLt K) (Icc 1 N) = ∑ n ∈ Icc 1 N, HT K n * Rc K (N / n) := by
  have h1 : ∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
      mf (FreeLt K) (Sm (2 * K) (N / r)) = ∑ n ∈ Icc 1 (N / r), HT K n :=
    fun r _ => (sum_HT K (N / r)).symm
  have hswap : ∀ (r n : ℕ), r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))) ∧
      n ∈ Icc 1 (N / r) ↔
      r ∈ (Icc 1 (N / n)).filter (fun r => Nat.Coprime r (Q (2 * K))) ∧ n ∈ Icc 1 N := by
    intro r n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hr1, hrN⟩, hcop⟩, hn1, hnr⟩
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hnr
      have h' : r * n ≤ N := by
        rw [mul_comm]
        exact h
      exact ⟨⟨⟨hr1, (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr h'⟩, hcop⟩, hn1,
        hnr.trans (Nat.div_le_self N r)⟩
    · rintro ⟨⟨⟨hr1, hrn⟩, hcop⟩, hn1, hnN⟩
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hrn
      have h' : n * r ≤ N := by
        rw [mul_comm]
        exact h
      exact ⟨⟨⟨hr1, hrn.trans (Nat.div_le_self N n)⟩, hcop⟩, hn1,
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr h'⟩
  rw [mf_decomp, Finset.sum_congr rfl h1, Finset.sum_comm' hswap]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_const, smul_eq_mul]
  exact mul_comm _ _

/-- Indicator of being coprime to all primes below `2 K`. -/
noncomputable def iota (K r : ℕ) : ℝ := if Nat.Coprime r (Q (2 * K)) then 1 else 0

theorem iota_nonneg (K r : ℕ) : 0 ≤ iota K r := by
  unfold iota
  split_ifs <;> norm_num

theorem iota_le_one (K r : ℕ) : iota K r ≤ 1 := by
  unfold iota
  split_ifs <;> norm_num

theorem iota_periodic (K r : ℕ) : iota K (r + Q (2 * K)) = iota K r := by
  unfold iota
  exact if_congr Nat.coprime_add_self_left rfl rfl

theorem Rc_cast (K x : ℕ) : (Rc K x : ℝ) = ∑ r ∈ Icc 1 x, iota K r := by
  unfold Rc iota
  rw [Finset.sum_boole]

/-- The number of rough residues in one period. -/
noncomputable def phiQ (K : ℕ) : ℝ := ∑ j ∈ range (Q (2 * K)), iota K j

/-- The density of the rough numbers. -/
noncomputable def rho (K : ℕ) : ℝ := phiQ K / (Q (2 * K) : ℝ)

theorem phiQ_nonneg (K : ℕ) : 0 ≤ phiQ K :=
  Finset.sum_nonneg (fun j _ => iota_nonneg K j)

theorem phiQ_le (K : ℕ) : phiQ K ≤ (Q (2 * K) : ℝ) := by
  unfold phiQ
  calc ∑ j ∈ range (Q (2 * K)), iota K j ≤ ∑ _j ∈ range (Q (2 * K)), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => iota_le_one K j)
    _ = (Q (2 * K) : ℝ) := by simp

theorem phiQ_pos (K : ℕ) : 0 < phiQ K := by
  have hQ := Q_pos (2 * K)
  have h := (sum_Icc_periodic_bounds (iota K) (Q (2 * K)) hQ (iota_periodic K)
    (iota_nonneg K) 1).2
  have h1 : ∑ r ∈ Icc 1 1, iota K r = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    unfold iota
    simp
  have h' : (1 : ℝ) ≤ (((1 / Q (2 * K) : ℕ) : ℝ) + 1) * phiQ K := le_of_eq_of_le h1.symm h
  have h2 : ((1 / Q (2 * K) : ℕ) : ℝ) ≤ 1 := by
    have h3 : 1 / Q (2 * K) ≤ 1 := Nat.div_le_self 1 _
    exact_mod_cast h3
  have h3 := phiQ_nonneg K
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]

theorem rho_pos (K : ℕ) : 0 < rho K :=
  div_pos (phiQ_pos K) (by exact_mod_cast Q_pos (2 * K))

theorem rho_le_one (K : ℕ) : rho K ≤ 1 := by
  unfold rho
  rw [div_le_one (by exact_mod_cast Q_pos (2 * K))]
  exact phiQ_le K

/-- The rough numbers up to `x`: `ρ x` up to an error `≤ φ`. -/
theorem Rc_bounds (K x : ℕ) : |(Rc K x : ℝ) - rho K * x| ≤ phiQ K := by
  have hQ := Q_pos (2 * K)
  have hQR : (0 : ℝ) < (Q (2 * K) : ℝ) := by exact_mod_cast hQ
  have hb := sum_Icc_periodic_bounds (iota K) (Q (2 * K)) hQ (iota_periodic K)
    (iota_nonneg K) x
  have hlo : ((x / Q (2 * K) : ℕ) : ℝ) * phiQ K ≤ (Rc K x : ℝ) := by
    rw [Rc_cast]
    exact hb.1
  have hhi : (Rc K x : ℝ) ≤ (((x / Q (2 * K) : ℕ) : ℝ) + 1) * phiQ K := by
    rw [Rc_cast]
    exact hb.2
  have hφ0 := phiQ_nonneg K
  have hk1 : ((x / Q (2 * K) : ℕ) : ℝ) ≤ (x : ℝ) / (Q (2 * K) : ℝ) := Nat.cast_div_le
  have hk2 : (x : ℝ) / (Q (2 * K) : ℝ) < ((x / Q (2 * K) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hQR]
    have h := Nat.lt_mul_div_succ x hQ
    have h2 : (x : ℝ) < ((Q (2 * K) * (x / Q (2 * K) + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hρ : rho K * x = (x : ℝ) / (Q (2 * K) : ℝ) * phiQ K := by
    unfold rho
    ring
  have e1 := mul_nonneg (sub_nonneg.mpr hk1) hφ0
  have e2 : 0 ≤ (((x / Q (2 * K) : ℕ) : ℝ) + 1 - (x : ℝ) / (Q (2 * K) : ℝ)) * phiQ K :=
    mul_nonneg (by linarith) hφ0
  rw [hρ, abs_le]
  constructor
  · nlinarith [e1, e2, hlo, hhi]
  · nlinarith [e1, e2, hlo, hhi]

theorem Rc_div_bound (K N n : ℕ) (hn : 1 ≤ n) :
    |(Rc K (N / n) : ℝ) - rho K * ((N : ℝ) / n)| ≤ (Q (2 * K) : ℝ) + 1 := by
  have h1 := Rc_bounds K (N / n)
  have hφ := phiQ_le K
  have hρ0 := (rho_pos K).le
  have hρ1 := rho_le_one K
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  have hk2 : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hnR]
    have h := Nat.lt_mul_div_succ N hn
    have h2 : (N : ℝ) < ((n * (N / n + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith
  have hδ0 : 0 ≤ rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) :=
    mul_nonneg hρ0 (sub_nonneg.mpr hk1)
  have hδ1 : rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 := by
    calc rho K * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 * 1 :=
          mul_le_mul hρ1 (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_le] at h1 ⊢
  constructor
  · nlinarith [h1.1, h1.2, hδ0, hδ1]
  · nlinarith [h1.1, h1.2, hδ0, hδ1]

/-! ## The main comparison -/

/-- The partial sums `∑ n ≤ N, HT K n / n`. -/
noncomputable def PT (K N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (HT K n : ℝ) / n

theorem PT_mono (K : ℕ) : Monotone (PT K) := by
  intro a b hab
  unfold PT
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
  intro n _ _
  positivity

theorem PT_zero (K : ℕ) : PT K 0 = 0 := by
  unfold PT
  rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty]

theorem g_sub_le (K N : ℕ) :
    |(mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N|
      ≤ ((Q (2 * K) : ℝ) + 1) * hT K N := by
  have h1 : (mf (FreeLt K) (Icc 1 N) : ℝ)
      = ∑ n ∈ Icc 1 N, (HT K n : ℝ) * (Rc K (N / n) : ℝ) := by
    rw [g_eq_sum K N, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.cast_mul]
  have h2 : rho K * N * PT K N
      = ∑ n ∈ Icc 1 N, (HT K n : ℝ) * (rho K * ((N : ℝ) / n)) := by
    unfold PT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have h3 : ∑ n ∈ Icc 1 N, (HT K n : ℝ) = (hT K N : ℝ) := by
    exact_mod_cast sum_HT K N
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ n ∈ Icc 1 N, ((HT K n : ℝ) * (Rc K (N / n) : ℝ)
          - (HT K n : ℝ) * (rho K * ((N : ℝ) / n)))|
      ≤ ∑ n ∈ Icc 1 N, |(HT K n : ℝ) * (Rc K (N / n) : ℝ)
          - (HT K n : ℝ) * (rho K * ((N : ℝ) / n))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, (HT K n : ℝ) * ((Q (2 * K) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hb := Rc_div_bound K N n hn1
        have hH : (0 : ℝ) ≤ (HT K n : ℝ) := Nat.cast_nonneg _
        rw [← mul_sub, abs_mul, abs_of_nonneg hH]
        exact mul_le_mul_of_nonneg_left hb hH
    _ = ((Q (2 * K) : ℝ) + 1) * hT K N := by
        rw [← Finset.sum_mul, h3]
        ring

/-- The constant in the error term. -/
noncomputable def BT (K : ℕ) : ℝ :=
  ((Q (2 * K) : ℝ) + 1) * (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card

theorem BT_nonneg (K : ℕ) : 0 ≤ BT K := by
  unfold BT
  positivity

theorem g_div_sub_le (K N : ℕ) (hN : 1 ≤ N) :
    |(mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N| ≤ BT K / Real.sqrt N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
  have h1 := g_sub_le K N
  have h2 : (hT K N : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * Real.sqrt N := by
    have h3 : hT K N ≤ 2 ^ (Nat.primesBelow (2 * K)).card * Nat.sqrt N := hT_le K N
    have h4 : (hT K N : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * (Nat.sqrt N : ℝ) := by
      exact_mod_cast h3
    have h5 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have h6 : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    linarith
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNR.le
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hQ0 : (0 : ℝ) ≤ (Q (2 * K) : ℝ) + 1 := by positivity
  have h7 : (mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N
      = ((mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N) / N := by
    rw [sub_div]
    congr 1
    rw [eq_div_iff hN0]
    ring
  rw [h7, abs_div, abs_of_pos hNR, div_le_div_iff₀ hNR hs0]
  calc |(mf (FreeLt K) (Icc 1 N) : ℝ) - rho K * N * PT K N| * Real.sqrt N
      ≤ (((Q (2 * K) : ℝ) + 1) * hT K N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right h1 hs0.le
    _ ≤ (((Q (2 * K) : ℝ) + 1) * ((2 : ℝ) ^ (Nat.primesBelow (2 * K)).card * Real.sqrt N))
          * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hQ0) hs0.le
    _ = ((Q (2 * K) : ℝ) + 1) * (2 : ℝ) ^ (Nat.primesBelow (2 * K)).card
          * (Real.sqrt N * Real.sqrt N) := by ring
    _ = BT K * N := by
        rw [hs]
        rfl

/-- The partial sums are bounded. -/
theorem PT_le (K N : ℕ) : PT K N ≤ (1 + BT K) / rho K := by
  have hρ := rho_pos K
  have hB := BT_nonneg K
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, PT_zero]
    exact div_nonneg (by linarith) hρ.le
  · have hNR : (1 : ℝ) ≤ N := by exact_mod_cast h0
    have h1 := g_div_sub_le K N h0
    have h2 : (mf (FreeLt K) (Icc 1 N) : ℝ) / N ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h3 : mf (FreeLt K) (Icc 1 N) ≤ N := by
        have h4 := mf_le_card (FreeLt K) (Icc 1 N)
        simpa using h4
      exact_mod_cast h3
    have h3 : BT K / Real.sqrt N ≤ BT K := by
      apply div_le_self hB
      rw [Real.one_le_sqrt]
      exact hNR
    have h4 := (abs_le.mp h1).1
    rw [le_div_iff₀ hρ]
    linarith

/-- The truncated problem has a limit. -/
theorem truncated_limit (K : ℕ) : ∃ c : ℝ,
    Filter.Tendsto (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N) Filter.atTop (nhds c) := by
  have hbdd : BddAbove (Set.range (PT K)) := by
    refine ⟨(1 + BT K) / rho K, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact PT_le K N
  have hPlim := tendsto_atTop_ciSup (PT_mono K) hbdd
  have hB : Filter.Tendsto (fun N : ℕ => BT K / Real.sqrt N) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hBneg : Filter.Tendsto (fun N : ℕ => -(BT K / Real.sqrt N)) Filter.atTop (nhds 0) := by
    have h := hB.neg
    rw [neg_zero] at h
    exact h
  have he : Filter.Tendsto
      (fun N : ℕ => (mf (FreeLt K) (Icc 1 N) : ℝ) / N - rho K * PT K N)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hBneg hB
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).1⟩
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun N hN => (abs_le.mp (g_div_sub_le K N hN)).2⟩
  refine ⟨rho K * (⨆ i, PT K i) + 0, ?_⟩
  have h := (hPlim.const_mul (rho K)).add he
  refine h.congr (fun N => ?_)
  ring

end S302
