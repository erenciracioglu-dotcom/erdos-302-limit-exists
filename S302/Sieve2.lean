module

public import Mathlib
public import S302.Periodic
public import S302.Sieve
public import S302.Omega

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# The two-dimensional sieve for `u * v * (u + v)`

For a finite set `T` of primes, the pairs `(u, v)` with `p ∣ u * v * (u + v)` for all `p ∈ T`
have density `∏ p ∈ T, (3 p - 2) / p ^ 2`. On one period `[0, q)²`, `q = ∏ T`, the count is
exactly `∏ p ∈ T, (3 p - 2)`; in a box `[1, Y]²` it is the density times `Y²` up to
`2 Y q + q²`.
-/

/-- Indicator of `p ∣ u * v * (u + v)`. -/
noncomputable def ind3 (p u v : ℕ) : ℝ := if p ∣ u * v * (u + v) then 1 else 0

theorem ind3_nonneg (p u v : ℕ) : 0 ≤ ind3 p u v := by
  unfold ind3
  split_ifs <;> norm_num

theorem ind3_le_one (p u v : ℕ) : ind3 p u v ≤ 1 := by
  unfold ind3
  split_ifs <;> norm_num

theorem ind3_add_mul_left (p u v m : ℕ) : ind3 p (u + p * m) v = ind3 p u v := by
  have h : u + p * m ≡ u [MOD p] := Nat.add_mul_mod_self_left u p m
  have h2 : (u + p * m) * v * (u + p * m + v) ≡ u * v * (u + v) [MOD p] :=
    (h.mul_right v).mul (h.add_right v)
  unfold ind3
  exact if_congr (h2.dvd_iff dvd_rfl) rfl rfl

theorem ind3_add_mul_right (p u v m : ℕ) : ind3 p u (v + p * m) = ind3 p u v := by
  have h : v + p * m ≡ v [MOD p] := Nat.add_mul_mod_self_left v p m
  have h2 : u * (v + p * m) * (u + (v + p * m)) ≡ u * v * (u + v) [MOD p] :=
    (h.mul_left u).mul (h.add_left u)
  unfold ind3
  exact if_congr (h2.dvd_iff dvd_rfl) rfl rfl

theorem ind3_periodic_left (p u v : ℕ) : ind3 p (u + p) v = ind3 p u v := by
  simpa using ind3_add_mul_left p u v 1

theorem ind3_periodic_right (p u v : ℕ) : ind3 p u (v + p) = ind3 p u v := by
  simpa using ind3_add_mul_right p u v 1

/-- The count on one period for a single prime: `3 p - 2`. -/
theorem sum_ind3_prime (p : ℕ) (hp : p.Prime) :
    ∑ u ∈ range p, ∑ v ∈ range p, ind3 p u v = 3 * (p : ℝ) - 2 := by
  have hp2 := hp.two_le
  have h0 : ∑ v ∈ range p, ind3 p 0 v = (p : ℝ) := by
    have h : ∀ v ∈ range p, ind3 p 0 v = 1 := by
      intro v _
      unfold ind3
      simp
    rw [Finset.sum_congr rfl h]
    simp
  have h1 : ∀ u ∈ range (p - 1), ∑ v ∈ range p, ind3 p (u + 1) v = 2 := by
    intro u hu
    have hu' : u + 1 < p := by
      have := mem_range.mp hu
      omega
    have hset : (range p).filter (fun v => p ∣ (u + 1) * v * (u + 1 + v))
        = {0, p - (u + 1)} := by
      ext v
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, hd⟩
        rcases (Nat.Prime.dvd_mul hp).mp hd with hd1 | hd2
        · rcases (Nat.Prime.dvd_mul hp).mp hd1 with hd3 | hd4
          · exfalso
            have := Nat.eq_zero_of_dvd_of_lt hd3 hu'
            omega
          · left
            exact Nat.eq_zero_of_dvd_of_lt hd4 hv
        · right
          obtain ⟨c, hc⟩ := hd2
          rcases c with _ | _ | c
          · omega
          · omega
          · exfalso
            have : p * 2 ≤ p * (c + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, by simp⟩
        · refine ⟨by omega, ?_⟩
          have h : u + 1 + (p - (u + 1)) = p := by omega
          rw [h]
          exact dvd_mul_left p _
    have hne : (0 : ℕ) ≠ p - (u + 1) := by omega
    unfold ind3
    rw [Finset.sum_boole, hset, Finset.card_pair hne]
    norm_num
  have hp1 : p = (p - 1) + 1 := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_pred (by omega : 0 < p)
  calc ∑ u ∈ range p, ∑ v ∈ range p, ind3 p u v
      = ∑ u ∈ range ((p - 1) + 1), ∑ v ∈ range p, ind3 p u v := by rw [← hp1]
    _ = ∑ u ∈ range (p - 1), ∑ v ∈ range p, ind3 p (u + 1) v + ∑ v ∈ range p, ind3 p 0 v :=
        Finset.sum_range_succ' _ _
    _ = ∑ u ∈ range (p - 1), (2 : ℝ) + (p : ℝ) := by rw [Finset.sum_congr rfl h1, h0]
    _ = 3 * (p : ℝ) - 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]
        ring

/-- Indicator that every prime of `T` divides `u * v * (u + v)`. -/
noncomputable def H3 (T : Finset ℕ) (u v : ℕ) : ℝ := ∏ p ∈ T, ind3 p u v

theorem H3_nonneg (T : Finset ℕ) (u v : ℕ) : 0 ≤ H3 T u v :=
  Finset.prod_nonneg (fun p _ => ind3_nonneg p u v)

theorem H3_le_one (T : Finset ℕ) (u v : ℕ) : H3 T u v ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => ind3_nonneg p u v) (fun p _ => ind3_le_one p u v)

theorem H3_eq_ite (T : Finset ℕ) (u v : ℕ) :
    H3 T u v = if ∀ p ∈ T, p ∣ u * v * (u + v) then 1 else 0 := by
  unfold H3 ind3
  rw [Finset.prod_ite_zero]
  simp

theorem H3_periodic_left (T : Finset ℕ) (u v : ℕ) :
    H3 T (u + ∏ x ∈ T, x) v = H3 T u v := by
  unfold H3
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨m, hm⟩ : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem (fun x => x) hp
  rw [hm, ind3_add_mul_left]

theorem H3_periodic_right (T : Finset ℕ) (u v : ℕ) :
    H3 T u (v + ∏ x ∈ T, x) = H3 T u v := by
  unfold H3
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨m, hm⟩ : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem (fun x => x) hp
  rw [hm, ind3_add_mul_right]

/-- The count on one period `[0, q)²`, `q = ∏ T`: exactly `∏ p ∈ T, (3 p - 2)`. -/
theorem sum_H3 (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ u ∈ range (∏ x ∈ T, x), ∑ v ∈ range (∏ x ∈ T, x), H3 T u v
      = ∏ p ∈ T, (3 * (p : ℝ) - 2) := by
  induction T using Finset.induction_on with
  | empty => simp [H3]
  | insert p T hpT ih =>
    have hp : p.Prime := hT p (mem_insert_self p T)
    have hT' : ∀ x ∈ T, x.Prime := fun x hx => hT x (mem_insert_of_mem hx)
    have hq : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hT' x hx).pos)
    have hcop : Nat.Coprime p (∏ x ∈ T, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      refine (Nat.coprime_primes hp (hT' x hx)).mpr ?_
      rintro rfl
      exact hpT hx
    have hH : ∀ u v, H3 (insert p T) u v = ind3 p u v * H3 T u v := by
      intro u v
      unfold H3
      exact Finset.prod_insert hpT
    have hprodN : ∏ x ∈ insert p T, x = p * ∏ x ∈ T, x := Finset.prod_insert hpT
    have hprodR : ∏ x ∈ insert p T, (3 * (x : ℝ) - 2)
        = (3 * (p : ℝ) - 2) * ∏ x ∈ T, (3 * (x : ℝ) - 2) := Finset.prod_insert hpT
    rw [hprodN, hprodR]
    simp only [hH]
    rw [sum_range_mul_coprime₂ (ind3 p) (H3 T) p (∏ x ∈ T, x) hq hcop
      (ind3_periodic_left p) (ind3_periodic_right p)
      (H3_periodic_left T) (H3_periodic_right T), sum_ind3_prime p hp, ih hT']

/-- The local density `(3 p - 2) / p ^ 2` of pairs with `p ∣ u * v * (u + v)`. -/
noncomputable def nu3 (p : ℕ) : ℝ := (3 * (p : ℝ) - 2) / (p : ℝ) ^ 2

/-- Counting in the box `[1, Y]²`. -/
theorem box_count_H3 (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (Y : ℕ) :
    |∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, H3 T u v - (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p|
      ≤ 2 * (Y : ℝ) * ((∏ x ∈ T, x : ℕ) : ℝ) + (((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2 := by
  have hq0 : 0 < ∏ x ∈ T, x := Finset.prod_pos (fun x hx => (hT x hx).pos)
  have hbox := box_count_periodic (H3 T) (∏ x ∈ T, x) hq0 (H3_periodic_left T)
    (H3_periodic_right T) (H3_nonneg T) (H3_le_one T) Y
  have hmain : (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p
      = ((Y : ℝ) / ((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2
          * ∑ u ∈ range (∏ x ∈ T, x), ∑ v ∈ range (∏ x ∈ T, x), H3 T u v := by
    unfold nu3
    rw [sum_H3 T hT, Finset.prod_div_distrib, Finset.prod_pow, Nat.cast_prod]
    ring
  rw [hmain]
  exact hbox

theorem nu3_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ nu3 p := by
  unfold nu3
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  apply div_nonneg _ (pow_pos hp0 2).le
  linarith

theorem nu3_le_one {p : ℕ} (hp : p.Prime) : nu3 p ≤ 1 := by
  unfold nu3
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_one (pow_pos hp0 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ p))]

/-- The two-dimensional sieve bound. -/
theorem sieve2 (Z Y n : ℕ) (hZ : 1 ≤ Z) (hn : Odd n) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (1 - w) ^ omegaLe Z (u * v * (u + v)) ≤
      (Y : ℝ) ^ 2 * (∏ p ∈ Nat.primesLE Z, (1 - w * nu3 p)
          + esum (Nat.primesLE Z) (fun p => w * nu3 p) n)
        + (2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2)
            * ∑ k ∈ range n, (((Nat.primesLE Z).powersetCard k).card : ℝ) := by
  have hcount : ∀ T ⊆ Nat.primesLE Z, T.card < n →
      |(((Icc 1 Y ×ˢ Icc 1 Y).filter
            (fun ω : ℕ × ℕ => ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2))).card : ℝ)
        - (Y : ℝ) ^ 2 * ∏ p ∈ T, nu3 p|
        ≤ 2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2 := by
    intro T hT hcard
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hT hp)
    have e1 : ∑ ω ∈ Icc 1 Y ×ˢ Icc 1 Y,
          (if ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2) then (1 : ℝ) else 0)
        = (((Icc 1 Y ×ˢ Icc 1 Y).filter
            (fun ω : ℕ × ℕ => ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2))).card : ℝ) := by
      rw [Finset.sum_boole]
    have e2 : ∑ ω ∈ Icc 1 Y ×ˢ Icc 1 Y,
          (if ∀ p ∈ T, p ∣ ω.1 * ω.2 * (ω.1 + ω.2) then (1 : ℝ) else 0)
        = ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, H3 T u v := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact (H3_eq_ite T u v).symm
    rw [← e1, e2]
    have hb := box_count_H3 T hTp Y
    have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    have hq : ((∏ x ∈ T, x : ℕ) : ℝ) ≤ (Z : ℝ) ^ (n - 1) := by
      calc ((∏ x ∈ T, x : ℕ) : ℝ) = ∏ x ∈ T, (x : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _x ∈ T, (Z : ℝ) := by
            refine Finset.prod_le_prod₀ (fun x _ => Nat.cast_nonneg x) (fun x hx => ?_)
            exact_mod_cast (Nat.mem_primesLE.mp (hT hx)).1
        _ = (Z : ℝ) ^ T.card := Finset.prod_const _
        _ ≤ (Z : ℝ) ^ (n - 1) := pow_le_pow_right₀ hZR (by omega)
    have hq0 : (0 : ℝ) ≤ ((∏ x ∈ T, x : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    refine hb.trans ?_
    have h1 : 2 * (Y : ℝ) * ((∏ x ∈ T, x : ℕ) : ℝ) ≤ 2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : (((∏ x ∈ T, x : ℕ) : ℝ)) ^ 2 ≤ ((Z : ℝ) ^ (n - 1)) ^ 2 :=
      pow_le_pow_left₀ hq0 hq 2
    linarith
  have h := abstract_sieve (Icc 1 Y ×ˢ Icc 1 Y) (Nat.primesLE Z)
    (fun p (ω : ℕ × ℕ) => p ∣ ω.1 * ω.2 * (ω.1 + ω.2)) w hw0 hw1 nu3
    (fun p hp => nu3_nonneg (Nat.prime_of_mem_primesLE hp))
    (fun p hp => nu3_le_one (Nat.prime_of_mem_primesLE hp))
    ((Y : ℝ) ^ 2) (2 * (Y : ℝ) * (Z : ℝ) ^ (n - 1) + ((Z : ℝ) ^ (n - 1)) ^ 2)
    (by positivity) n hn hcount
  rw [Finset.sum_product] at h
  exact h

end S302
