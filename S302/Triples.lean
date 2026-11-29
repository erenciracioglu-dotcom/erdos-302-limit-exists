module

public import Mathlib
public import S302.SieveBounds

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Few triples with three good vertices

A triple is `(d u v, d u (u + v), d v (u + v))`. If the three vertices are good, then
`3 Ω(d) + 2 Ω(u v (u + v))` is at most `3.03 log j` for the primes up to `2 ^ j`, where
`2 ^ j ≤ v < 2 ^ (j + 1)`. Weighting by `(2 / 3)` to that power and applying the two sieves
shows that the number of such triples with `v ≥ 2 ^ 2 ^ M` and largest vertex `≤ N` is at most
`ε M * N` with `ε M → 0`.
-/

/-! ## Small tools -/

theorem log_three_halves_le : Real.log (3 / 2) ≤ 5 / 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)
  norm_num at h
  linarith

theorem two_thirds_pow (n : ℕ) :
    (2 / 3 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log (3 / 2))) := by
  have h : (2 / 3 : ℝ) = Real.exp (-Real.log (3 / 2)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  rw [h, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The weight is at least `1` when `3 a + 2 b ≤ τ`. -/
theorem one_le_weight (τ : ℝ) (a b : ℕ) (h : 3 * (a : ℝ) + 2 * (b : ℝ) ≤ τ) :
    1 ≤ Real.exp (τ * Real.log (3 / 2)) * ((8 / 27 : ℝ) ^ a * (4 / 9 : ℝ) ^ b) := by
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h1 : (8 / 27 : ℝ) ^ a * (4 / 9 : ℝ) ^ b = (2 / 3 : ℝ) ^ (3 * a + 2 * b) := by
    rw [pow_add, pow_mul, pow_mul]
    norm_num
  rw [h1, two_thirds_pow, ← Real.exp_add]
  apply Real.one_le_exp
  have h2 := mul_nonneg (sub_nonneg.mpr h) hL.le
  push_cast
  linarith

theorem OmegaLe_vertices (X d u v : ℕ) (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    OmegaLe X (d * u * v) + OmegaLe X (d * u * (u + v)) + OmegaLe X (d * v * (u + v))
      = 3 * OmegaLe X d + 2 * OmegaLe X (u * v * (u + v)) := by
  have huv : u + v ≠ 0 := by omega
  rw [OmegaLe_mul X (mul_ne_zero hd hu) hv, OmegaLe_mul X (mul_ne_zero hd hu) huv,
    OmegaLe_mul X (mul_ne_zero hd hv) huv, OmegaLe_mul X (mul_ne_zero hu hv) huv,
    OmegaLe_mul X hd hu, OmegaLe_mul X hd hv, OmegaLe_mul X hu hv]
  ring

/-- Three good vertices force few small prime factors of `d` and of `u v (u + v)`. -/
theorem good_weight {M j d u v Z₁ Z₂ : ℕ} (hj : 2 ^ M ≤ j) (hd : d ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hZ₁ : Z₁ ≤ 2 ^ j) (hZ₂ : Z₂ ≤ 2 ^ j)
    (ha : Good M (d * u * v)) (hb : Good M (d * u * (u + v)))
    (hc : Good M (d * v * (u + v))) :
    3 * (omegaLe Z₁ d : ℝ) + 2 * (omegaLe Z₂ (u * v * (u + v)) : ℝ)
      ≤ 303 / 100 * Real.log j := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    have h := Nat.one_le_two_pow (n := M)
    omega
  have hm : M ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  have hj1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 hj0
  have hj2 : j ≤ 2 ^ (Nat.log 2 j + 1) := (Nat.lt_pow_succ_log_self (by norm_num) j).le
  have h1 := ha.omega_le hm hj1 hj2
  have h2 := hb.omega_le hm hj1 hj2
  have h3 := hc.omega_le hm hj1 hj2
  have hsum := OmegaLe_vertices (2 ^ j) d u v hd hu hv
  have huv : u * v * (u + v) ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) (by omega)
  have hω₁ : omegaLe Z₁ d ≤ OmegaLe (2 ^ j) d :=
    (omegaLe_le_OmegaLe Z₁ hd).trans (OmegaLe_mono hZ₁ d)
  have hω₂ : omegaLe Z₂ (u * v * (u + v)) ≤ OmegaLe (2 ^ j) (u * v * (u + v)) :=
    (omegaLe_le_OmegaLe Z₂ huv).trans (OmegaLe_mono hZ₂ _)
  have hsumR : (OmegaLe (2 ^ j) (d * u * v) : ℝ) + (OmegaLe (2 ^ j) (d * u * (u + v)) : ℝ)
      + (OmegaLe (2 ^ j) (d * v * (u + v)) : ℝ)
      = 3 * (OmegaLe (2 ^ j) d : ℝ) + 2 * (OmegaLe (2 ^ j) (u * v * (u + v)) : ℝ) := by
    exact_mod_cast hsum
  have hω₁R : (omegaLe Z₁ d : ℝ) ≤ (OmegaLe (2 ^ j) d : ℝ) := by exact_mod_cast hω₁
  have hω₂R : (omegaLe Z₂ (u * v * (u + v)) : ℝ) ≤ (OmegaLe (2 ^ j) (u * v * (u + v)) : ℝ) := by
    exact_mod_cast hω₂
  linarith

theorem rpow_neg_le_two_mul {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 2 * x)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : x ^ (-b) ≤ 2 * y ^ (-b) := by
  have h1 : y ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow hy.le hyx hb0
  have h2 : (2 * x) ^ b = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hx.le
  have h3 : (2 : ℝ) ^ b ≤ 2 := by
    calc (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
      _ = 2 := Real.rpow_one 2
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hyb : 0 < y ^ b := Real.rpow_pos_of_pos hy b
  have h4 := mul_le_mul_of_nonneg_right h3 hxb.le
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hxb hyb]
  linarith

theorem rpow_neg_le_rpow_neg {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb0 : 0 ≤ b) :
    y ^ (-b) ≤ x ^ (-b) := by
  have h1 : x ^ b ≤ y ^ b := Real.rpow_le_rpow hx.le hxy hb0
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_anti₀ hxb h1

theorem card_le_weighted {α : Type*} (F Box : Finset α) (W : α → ℝ) (hsub : F ⊆ Box)
    (hW0 : ∀ t ∈ Box, 0 ≤ W t) (hW1 : ∀ t ∈ F, 1 ≤ W t) :
    (F.card : ℝ) ≤ ∑ t ∈ Box, W t := by
  calc (F.card : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ F, W t := Finset.sum_le_sum hW1
    _ ≤ ∑ t ∈ Box, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hW0 t ht)

theorem sum_box_weight (A : Finset ℕ) (B : Finset (ℕ × ℕ)) (E : ℝ) (f : ℕ → ℝ)
    (g : ℕ × ℕ → ℝ) :
    ∑ t ∈ A ×ˢ B, E * (f t.1 * g t.2) = E * ((∑ d ∈ A, f d) * ∑ p ∈ B, g p) := by
  rw [Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

theorem assemble_fiber {card E S₁ S₂ D Y2 P R Nr jr C₁ C₂ : ℝ} (hE : 0 ≤ E) (hS₂0 : 0 ≤ S₂)
    (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂) (hD0 : 0 ≤ D) (hY0 : 0 ≤ Y2) (hP0 : 0 ≤ P) (hR0 : 0 ≤ R)
    (hcard : card ≤ E * (S₁ * S₂)) (h1 : S₁ ≤ (2 * C₁ + 1) * D * P) (h2 : S₂ ≤ C₂ * Y2 * R)
    (hDY : D * Y2 ≤ 4 * Nr) (hER : E * R ≤ jr) :
    card ≤ 4 * (2 * C₁ + 1) * C₂ * Nr * jr * P := by
  have hA : 0 ≤ (2 * C₁ + 1) * D * P := by positivity
  have h3 : S₁ * S₂ ≤ (2 * C₁ + 1) * D * P * (C₂ * Y2 * R) := mul_le_mul h1 h2 hS₂0 hA
  have h4 : E * (S₁ * S₂) ≤ E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R)) :=
    mul_le_mul_of_nonneg_left h3 hE
  have h5 : E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R))
      = (2 * C₁ + 1) * C₂ * P * ((D * Y2) * (E * R)) := by ring
  have hK : 0 ≤ (2 * C₁ + 1) * C₂ * P := by positivity
  have hER0 : 0 ≤ E * R := mul_nonneg hE hR0
  have hN0 : 0 ≤ 4 * Nr := le_trans (mul_nonneg hD0 hY0) hDY
  have h6 : (D * Y2) * (E * R) ≤ (4 * Nr) * jr := mul_le_mul hDY hER hER0 hN0
  have h7 := mul_le_mul_of_nonneg_left h6 hK
  calc card ≤ E * (S₁ * S₂) := hcard
    _ ≤ E * ((2 * C₁ + 1) * D * P * (C₂ * Y2 * R)) := h4
    _ = (2 * C₁ + 1) * C₂ * P * ((D * Y2) * (E * R)) := h5
    _ ≤ (2 * C₁ + 1) * C₂ * P * ((4 * Nr) * jr) := h7
    _ = 4 * (2 * C₁ + 1) * C₂ * Nr * jr * P := by ring

/-! ## The triples -/

open Classical in
/-- The triples `(d, u, v)` with `u < v`, `2 ^ 2 ^ M ≤ v`, whose vertices `d u v`,
`d u (u + v)`, `d v (u + v)` are good, the largest being at most `N`. -/
noncomputable def TS (M N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter (fun t =>
    t.2.1 < t.2.2 ∧ 2 ^ 2 ^ M ≤ t.2.2 ∧ t.1 * t.2.2 * (t.2.1 + t.2.2) ≤ N ∧
      Good M (t.1 * t.2.1 * t.2.2) ∧ Good M (t.1 * t.2.1 * (t.2.1 + t.2.2)) ∧
      Good M (t.1 * t.2.2 * (t.2.1 + t.2.2)))

theorem mem_TS {M N d u v : ℕ} : (d, u, v) ∈ TS M N ↔
    ((1 ≤ d ∧ d ≤ N) ∧ (1 ≤ u ∧ u ≤ N) ∧ 1 ≤ v ∧ v ≤ N) ∧ u < v ∧ 2 ^ 2 ^ M ≤ v ∧
      d * v * (u + v) ≤ N ∧ Good M (d * u * v) ∧ Good M (d * u * (u + v)) ∧
      Good M (d * v * (u + v)) := by
  unfold TS
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- The triples with `2 ^ j ≤ v < 2 ^ (j + 1)`. -/
theorem fiber_bound_aux (C₁ C₂ : ℝ) (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂)
    (hC₁ : ∀ s : ℕ, 1 ≤ s → ∀ D : ℕ, 2 ^ s ≤ D →
      ∑ d ∈ Icc 1 D, (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
        ≤ C₁ * (D : ℝ) * (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ)))
    (hC₂ : ∀ s : ℕ, 1 ≤ s → ∀ Y : ℕ, 2 ^ s ≤ Y →
      ∑ u ∈ Icc 1 Y, ∑ v ∈ Icc 1 Y, (4 / 9 : ℝ) ^ omegaLe (ZZ s) (u * v * (u + v))
        ≤ C₂ * (Y : ℝ) ^ 2 * (s : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)))
    (M N j lam : ℕ) (hj : 2 ^ M ≤ j) (hjl : 2 * j ≤ lam) (hlam : 2 ^ lam ≤ N) :
    (((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card : ℝ)
      ≤ 4 * (2 * C₁ + 1) * C₂ * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = min j (lam - 2 * j) := ⟨_, rfl⟩
  rw [← hs]
  have hs1 : s ≤ j := by
    rw [hs]
    exact min_le_left _ _
  have hs2 : s ≤ lam - 2 * j := by
    rw [hs]
    exact min_le_right _ _
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj0 : (0 : ℝ) < j := by linarith
  have h4 : (4 : ℕ) ^ j = 2 ^ (2 * j) := by
    rw [pow_mul]
    norm_num
  have h4pos : 0 < (4 : ℕ) ^ j := by positivity
  have hD : 2 ^ s ≤ N / 4 ^ j := by
    rw [Nat.le_div_iff_mul_le h4pos, h4, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlam
  have hZ₁ : ZZ s ≤ 2 ^ j := (ZZ_le s).trans (Nat.pow_le_pow_right (by norm_num) hs1)
  have hZ₂ : ZZ j ≤ 2 ^ j := ZZ_le j
  -- the fibre lies in a box
  have hsub : (TS M N).filter (fun t => Nat.log 2 t.2.2 = j)
      ⊆ Icc 1 (N / 4 ^ j) ×ˢ (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1))) := by
    rintro ⟨d, u, v⟩ ht
    obtain ⟨hTS, hlog⟩ := Finset.mem_filter.mp ht
    have hlog' : Nat.log 2 v = j := hlog
    obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ := mem_TS.mp hTS
    have hv0 : v ≠ 0 := by omega
    have hvlo : 2 ^ j ≤ v := by
      rw [← hlog']
      exact Nat.pow_log_le_self 2 hv0
    have hvhi : v < 2 ^ (j + 1) := by
      rw [← hlog']
      exact Nat.lt_pow_succ_log_self (by norm_num) v
    have hdD : d ≤ N / 4 ^ j := by
      rw [Nat.le_div_iff_mul_le h4pos]
      calc d * 4 ^ j = d * (2 ^ j * 2 ^ j) := by rw [h4, two_mul, pow_add]
        _ ≤ d * (v * (u + v)) := Nat.mul_le_mul_left d (Nat.mul_le_mul hvlo (by omega))
        _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
        _ ≤ N := hcN
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hd1, hdD⟩, ⟨hu1, by omega⟩, hv1, by omega⟩
  -- the weight is at least one on the fibre
  have hW1 : ∀ t ∈ (TS M N).filter (fun t => Nat.log 2 t.2.2 = j),
      1 ≤ Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        * ((8 / 27 : ℝ) ^ omegaLe (ZZ s) t.1
          * (4 / 9 : ℝ) ^ omegaLe (ZZ j) (t.2.1 * t.2.2 * (t.2.1 + t.2.2))) := by
    rintro ⟨d, u, v⟩ ht
    obtain ⟨hTS, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ := mem_TS.mp hTS
    have hw := good_weight hj (by omega : d ≠ 0) (by omega : u ≠ 0) (by omega : v ≠ 0)
      hZ₁ hZ₂ hga hgb hgc
    exact one_le_weight _ _ _ hw
  have hcard := card_le_weighted ((TS M N).filter (fun t => Nat.log 2 t.2.2 = j))
    (Icc 1 (N / 4 ^ j) ×ˢ (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1))))
    (fun t => Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        * ((8 / 27 : ℝ) ^ omegaLe (ZZ s) t.1
          * (4 / 9 : ℝ) ^ omegaLe (ZZ j) (t.2.1 * t.2.2 * (t.2.1 + t.2.2))))
    hsub (fun t _ => by positivity) hW1
  have hcard2 := hcard.trans_eq (sum_box_weight (Icc 1 (N / 4 ^ j))
    (Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)))
    (Real.exp (303 / 100 * Real.log j * Real.log (3 / 2)))
    (fun d => (8 / 27 : ℝ) ^ omegaLe (ZZ s) d)
    (fun p => (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))))
  -- the one-dimensional sum
  have hD0 : (0 : ℝ) ≤ ((N / 4 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS₁ : ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
      ≤ (2 * C₁ + 1) * ((N / 4 ^ j : ℕ) : ℝ) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have htriv : ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
          ≤ ((N / 4 ^ j : ℕ) : ℝ) := by
        calc ∑ d ∈ Icc 1 (N / 4 ^ j), (8 / 27 : ℝ) ^ omegaLe (ZZ s) d
            ≤ ∑ d ∈ Icc 1 (N / 4 ^ j), (1 : ℝ) :=
              Finset.sum_le_sum (fun d _ => pow_le_one₀ (by norm_num) (by norm_num))
          _ = ((N / 4 ^ j : ℕ) : ℝ) := by simp
      have h1 : (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [hs0]
        norm_num
      rw [h1]
      have h2 := mul_nonneg hC₁0.le hD0
      linarith
    · have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs0
      have h1 := hC₁ s hs0 (N / 4 ^ j) hD
      have h2 : (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ)) ≤ (s : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hsR (by norm_num)
      have h3 : (s : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
        rpow_neg_le_two_mul (by linarith) (by linarith) (by linarith) (by norm_num)
          (by norm_num)
      have hP0 : 0 ≤ (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have h4 : C₁ * ((N / 4 ^ j : ℕ) : ℝ) * (s : ℝ) ^ (-(19 / 27 - 1 / 100 : ℝ))
          ≤ C₁ * ((N / 4 ^ j : ℕ) : ℝ) * (2 * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hC₁0.le hD0)
      have h5 : 0 ≤ ((N / 4 ^ j : ℕ) : ℝ) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
        mul_nonneg hD0 hP0
      linarith
  -- the two-dimensional sum
  have hS₂ : ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
        (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))
      ≤ C₂ * (((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 * (j : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)) := by
    have h := hC₂ j hj1 (2 ^ (j + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have he : ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
          (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2))
        = ∑ u ∈ Icc 1 (2 ^ (j + 1)), ∑ v ∈ Icc 1 (2 ^ (j + 1)),
          (4 / 9 : ℝ) ^ omegaLe (ZZ j) (u * v * (u + v)) := Finset.sum_product _ _ _
    rw [he]
    exact h
  have hS₂0 : 0 ≤ ∑ p ∈ Icc 1 (2 ^ (j + 1)) ×ˢ Icc 1 (2 ^ (j + 1)),
        (4 / 9 : ℝ) ^ omegaLe (ZZ j) (p.1 * p.2 * (p.1 + p.2)) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  -- the factor from the weight
  have hER : Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
      * (j : ℝ) ^ (-(3 * (5 / 9) - 1 / 100 : ℝ)) ≤ (j : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hE : Real.exp (303 / 100 * Real.log j * Real.log (3 / 2))
        = (j : ℝ) ^ (303 / 100 * Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos hj0]
      congr 1
      ring
    rw [hE, ← Real.rpow_add hj0]
    apply Real.rpow_le_rpow_of_exponent_le hjR
    have h := log_three_halves_le
    linarith
  -- sizes
  have hDY : ((N / 4 ^ j : ℕ) : ℝ) * (((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have h2 : (2 ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
      calc (2 ^ (j + 1)) ^ 2 = 2 ^ (2 * j + 2) := by
            rw [← pow_mul]
            congr 1
            ring
        _ = 2 ^ (2 * j) * 2 ^ 2 := pow_add 2 (2 * j) 2
        _ = 4 * 4 ^ j := by
            rw [h4]
            ring
    have h1 : N / 4 ^ j * (2 ^ (j + 1)) ^ 2 ≤ 4 * N := by
      rw [h2]
      calc N / 4 ^ j * (4 * 4 ^ j) = 4 * (N / 4 ^ j * 4 ^ j) := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self N (4 ^ j))
    exact_mod_cast h1
  exact assemble_fiber (Real.exp_pos _).le hS₂0 hC₁0 hC₂0 hD0 (by positivity)
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hj0.le _) hcard2 hS₁ hS₂ hDY hER

theorem fiber_bound : ∃ C : ℝ, 0 < C ∧ ∀ M N j : ℕ, 2 ^ M ≤ j → 2 * j ≤ Nat.log 2 N →
    (((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card : ℝ)
      ≤ C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := sieve1_scale (19 / 27) (1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂0, hC₂⟩ := sieve2_scale (5 / 9) (1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e1 : (1 - 19 / 27 : ℝ) = 8 / 27 := by norm_num
  have e2 : (1 - 5 / 9 : ℝ) = 4 / 9 := by norm_num
  rw [e1] at hC₁
  rw [e2] at hC₂
  refine ⟨4 * (2 * C₁ + 1) * C₂, by positivity, ?_⟩
  intro M N j hj hjN
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hjN
    omega
  exact fiber_bound_aux C₁ C₂ hC₁0 hC₂0 hC₁ hC₂ M N j (Nat.log 2 N) hj hjN
    (Nat.pow_log_le_self 2 hN)

/-! ## Summation over the scales -/

/-- `ζ(49/48)`, as a sum over all natural numbers (the term for `0` vanishes). -/
noncomputable def Zeta : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(49 / 48 : ℝ))

theorem summable_zeta : Summable (fun k : ℕ => (k : ℝ) ^ (-(49 / 48 : ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem zeta_nonneg : 0 ≤ Zeta :=
  tsum_nonneg (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem sum_comp_le_zeta (S : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b) :
    ∑ j ∈ S, ((φ j : ℕ) : ℝ) ^ (-(49 / 48 : ℝ)) ≤ Zeta := by
  have h : ∑ k ∈ S.image φ, (k : ℝ) ^ (-(49 / 48 : ℝ))
      = ∑ j ∈ S, ((φ j : ℕ) : ℝ) ^ (-(49 / 48 : ℝ)) := Finset.sum_image hφ
  rw [← h]
  exact summable_zeta.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem scale_sum_le (J lam : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
        * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ 4 * Zeta * (J : ℝ) ^ (-(1 / 48 : ℝ)) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hterm : ∀ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
        * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
          + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := by
    intro j hj
    obtain ⟨hjJ, hjl⟩ := Finset.mem_Icc.mp hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hjJ
    have hj0 : (0 : ℝ) < j := by linarith
    have hJj : (J : ℝ) ≤ j := by exact_mod_cast hjJ
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = min j (lam - 2 * j) := ⟨_, rfl⟩
    rw [← hs]
    have hs0 : (0 : ℝ) < 1 + (s : ℝ) := by positivity
    have hsj : 1 + (s : ℝ) ≤ 2 * (j : ℝ) := by
      have h1 : s ≤ j := by
        rw [hs]
        exact min_le_left _ _
      have h2 : (s : ℝ) ≤ j := by exact_mod_cast h1
      linarith
    have e1 : (j : ℝ) ^ (-(3 / 8 : ℝ))
        = (j : ℝ) ^ (-(1 / 48 : ℝ)) * (j : ℝ) ^ (-(17 / 48 : ℝ)) := by
      rw [← Real.rpow_add hj0]
      congr 1
      norm_num
    have b1 : (j : ℝ) ^ (-(1 / 48 : ℝ)) ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) :=
      rpow_neg_le_rpow_neg hJ0 hJj (by norm_num)
    have b2 : (j : ℝ) ^ (-(17 / 48 : ℝ)) ≤ 2 * (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) :=
      rpow_neg_le_two_mul hj0 hs0 hsj (by norm_num) (by norm_num)
    have e2 : (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))
        = (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) := by
      rw [← Real.rpow_add hs0]
      congr 1
      norm_num
    have hn1 : 0 ≤ (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hn2 : 0 ≤ (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have b3 : (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) ≤ (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
        + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) := by
      rcases min_choice j (lam - 2 * j) with h | h
      · have h' : (1 + (s : ℝ)) = ((1 + j : ℕ) : ℝ) := by
          rw [hs, h, Nat.cast_add, Nat.cast_one]
        rw [h']
        linarith
      · have h' : (1 + (s : ℝ)) = ((1 + (lam - 2 * j) : ℕ) : ℝ) := by
          rw [hs, h, Nat.cast_add, Nat.cast_one]
        rw [h']
        linarith
    have hP0 : 0 ≤ (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hs0.le _
    have hJp : 0 ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) := Real.rpow_nonneg hJ0.le _
    have hj17 : 0 ≤ (j : ℝ) ^ (-(17 / 48 : ℝ)) := Real.rpow_nonneg hj0.le _
    calc (j : ℝ) ^ (-(3 / 8 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))
        = (j : ℝ) ^ (-(1 / 48 : ℝ)) * (j : ℝ) ^ (-(17 / 48 : ℝ))
            * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) := by rw [e1]
      _ ≤ (J : ℝ) ^ (-(1 / 48 : ℝ)) * (2 * (1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)))
            * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul b1 b2 hj17 hJp) hP0
      _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
            * ((1 + (s : ℝ)) ^ (-(17 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(2 / 3 : ℝ))) := by ring
      _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * (1 + (s : ℝ)) ^ (-(49 / 48 : ℝ)) := by rw [e2]
      _ ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
  have hT1 : ∑ j ∈ Icc J (lam / 2), (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ)) ≤ Zeta :=
    sum_comp_le_zeta _ (fun j => 1 + j) (fun a _ b _ h => by
      have h' : 1 + a = 1 + b := h
      omega)
  have hT2 : ∑ j ∈ Icc J (lam / 2), (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
      ≤ Zeta :=
    sum_comp_le_zeta _ (fun j => 1 + (lam - 2 * j)) (fun a ha b hb h => by
      have h' : 1 + (lam - 2 * a) = 1 + (lam - 2 * b) := h
      have ha' := (Finset.mem_Icc.mp ha).2
      have hb' := (Finset.mem_Icc.mp hb).2
      omega)
  calc ∑ j ∈ Icc J (lam / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (lam - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))
      ≤ ∑ j ∈ Icc J (lam / 2), 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
          * ((((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := Finset.sum_le_sum hterm
    _ = 2 * (J : ℝ) ^ (-(1 / 48 : ℝ))
          * (∑ j ∈ Icc J (lam / 2), (((1 + j : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))
            + ∑ j ∈ Icc J (lam / 2), (((1 + (lam - 2 * j) : ℕ) : ℝ)) ^ (-(49 / 48 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (J : ℝ) ^ (-(1 / 48 : ℝ)) * (Zeta + Zeta) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (by positivity)
    _ = 4 * Zeta * (J : ℝ) ^ (-(1 / 48 : ℝ)) := by ring

/-! ## The count of triples -/

/-- The number of triples with three good vertices and `v ≥ 2 ^ 2 ^ M` is `≤ ε M * N`. -/
theorem triples_count : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ M N : ℕ, ((TS M N).card : ℝ) ≤ ε M * N := by
  obtain ⟨C, hC0, hC⟩ := fiber_bound
  refine ⟨fun M => C * (4 * Zeta) * ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 48 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have h1 : (2 : ℝ) ^ (-(1 / 48 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (C * (4 * Zeta))
    rw [mul_zero] at h
    exact h
  · intro M N
    have hfib : (TS M N).card = ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2),
        ((TS M N).filter (fun t => Nat.log 2 t.2.2 = j)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      rintro ⟨d, u, v⟩ ht
      obtain ⟨⟨⟨hd1, hdN⟩, ⟨hu1, huN⟩, hv1, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩ :=
        mem_TS.mp (Finset.mem_coe.mp ht)
      have hv0 : v ≠ 0 := by omega
      have h1 : 2 ^ M ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hK
      have hvlo : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv0
      have h2 : 2 ^ (2 * Nat.log 2 v) ≤ N := by
        calc 2 ^ (2 * Nat.log 2 v) = 2 ^ Nat.log 2 v * 2 ^ Nat.log 2 v := by
              rw [two_mul, pow_add]
          _ ≤ v * (u + v) := Nat.mul_le_mul hvlo (by omega)
          _ ≤ d * (v * (u + v)) := Nat.le_mul_of_pos_left _ (by omega)
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have h3 : 2 * Nat.log 2 v ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2
      have h4 : Nat.log 2 v ≤ Nat.log 2 N / 2 := by omega
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h4⟩)
    have hsum : ((TS M N).card : ℝ) ≤ ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2),
        C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
          * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
      rw [hfib, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact hC M N j h1 (by omega)
    have hsc := scale_sum_le (2 ^ M) (Nat.log 2 N) Nat.one_le_two_pow
    have hCN : 0 ≤ C * (N : ℝ) := by positivity
    have hpow : (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ)) = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M := by
      have h2 : (0 : ℝ) ≤ 2 := by norm_num
      calc (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ))
          = ((2 : ℝ) ^ (M : ℝ)) ^ (-(1 / 48 : ℝ)) := by
            rw [Real.rpow_natCast]
            norm_num
        _ = (2 : ℝ) ^ ((M : ℝ) * (-(1 / 48 : ℝ))) := (Real.rpow_mul h2 _ _).symm
        _ = (2 : ℝ) ^ ((-(1 / 48 : ℝ)) * (M : ℝ)) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ (M : ℝ) := Real.rpow_mul h2 _ _
        _ = ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M := Real.rpow_natCast _ _
    calc ((TS M N).card : ℝ)
        ≤ ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2), C * (N : ℝ) * (j : ℝ) ^ (-(3 / 8 : ℝ))
            * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := hsum
      _ = C * (N : ℝ) * ∑ j ∈ Icc (2 ^ M) (Nat.log 2 N / 2), (j : ℝ) ^ (-(3 / 8 : ℝ))
            * (1 + ((min j (Nat.log 2 N - 2 * j) : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ C * (N : ℝ) * (4 * Zeta * (((2 ^ M : ℕ) : ℝ)) ^ (-(1 / 48 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsc hCN
      _ = C * (4 * Zeta) * ((2 : ℝ) ^ (-(1 / 48 : ℝ))) ^ M * N := by
          rw [hpow]
          ring

end S302
