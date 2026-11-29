module

public import Mathlib
public import S302.Basic

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Smooth and rough parts, and the decomposition of the truncated problem

Fix `K` and put `k = 2 K`. Every `n ≥ 1` is `sm k n * rg k n`, where `sm k n` is the product of
the prime powers `p ^ v_p(n)` with `p < k`, and `rg k n` is coprime to all primes below `k`.
In a triple `(d u v, d u (u + v), d v (u + v))` with `v < K` the numbers `u`, `v`, `u + v` are
smaller than `k`, so the three elements have the same rough part. Hence the problem on
`{1, …, N}` splits into independent problems on the classes of equal rough part, and the class
of `r` is `r` times the smooth numbers up to `N / r`.
-/

/-! ## The smooth part -/

/-- The `k`-smooth part of `n`: the product of the prime powers `p ^ v_p(n)` with `p < k`. -/
noncomputable def sm (k n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => p < k)).prod (fun p e => p ^ e)

theorem factorization_sm (k n : ℕ) :
    (sm k n).factorization = n.factorization.filter (fun p => p < k) := by
  unfold sm
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem factorization_sm_apply (k n p : ℕ) :
    (sm k n).factorization p = if p < k then n.factorization p else 0 := by
  rw [factorization_sm, Finsupp.filter_apply]

theorem sm_ne_zero (k n : ℕ) : sm k n ≠ 0 := by
  unfold sm
  rw [Finsupp.prod_ne_zero_iff]
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero

theorem sm_pos (k n : ℕ) : 0 < sm k n := Nat.pos_of_ne_zero (sm_ne_zero k n)

theorem sm_dvd (k : ℕ) {n : ℕ} (hn : n ≠ 0) : sm k n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (sm_ne_zero k n) hn]
  refine Finsupp.le_def.mpr (fun p => ?_)
  rw [factorization_sm_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem sm_mul (k : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sm k (a * b) = sm k a * sm k b := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k _)
    (mul_ne_zero (sm_ne_zero k a) (sm_ne_zero k b))
  intro p
  rw [Nat.factorization_mul (sm_ne_zero k a) (sm_ne_zero k b), Finsupp.add_apply,
    factorization_sm_apply, factorization_sm_apply, factorization_sm_apply,
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> rfl

theorem sm_eq_self {k n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ n → p < k) :
    sm k n = n := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k n) hn
  intro p
  rw [factorization_sm_apply]
  split_ifs with hp
  · rfl
  · by_contra hne
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (Ne.symm hne)
    have hpp : p.Prime := by
      by_contra hnp
      exact hne (Nat.factorization_eq_zero_of_not_prime n hnp).symm
    exact hp (h p hpp hpn)

theorem sm_of_lt {k u : ℕ} (hu : u ≠ 0) (huk : u < k) : sm k u = u :=
  sm_eq_self hu
    (fun _ _ hpu => lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpu) huk)

theorem sm_sm (k n : ℕ) : sm k (sm k n) = sm k n := by
  apply sm_eq_self (sm_ne_zero k n)
  intro p hp hpn
  have h1 := hp.factorization_pos_of_dvd (sm_ne_zero k n) hpn
  rw [factorization_sm_apply] at h1
  split_ifs at h1 with hlt
  · exact hlt
  · exact absurd h1 (lt_irrefl 0)

/-! ## The rough part -/

/-- The `k`-rough part of `n`. -/
noncomputable def rg (k n : ℕ) : ℕ := n / sm k n

theorem sm_mul_rg (k : ℕ) {n : ℕ} (hn : n ≠ 0) : sm k n * rg k n = n :=
  Nat.mul_div_cancel' (sm_dvd k hn)

theorem rg_ne_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) : rg k n ≠ 0 := by
  intro h
  have h1 := sm_mul_rg k hn
  rw [h, mul_zero] at h1
  exact hn h1.symm

theorem rg_dvd (k : ℕ) {n : ℕ} (hn : n ≠ 0) : rg k n ∣ n :=
  Dvd.intro_left _ (sm_mul_rg k hn)

theorem rg_mul_smooth (k : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hys : sm k y = y) :
    rg k (x * y) = rg k x := by
  unfold rg
  rw [sm_mul k hx hy, hys, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hy)]

/-- The product of the primes below `k`. -/
def Q (k : ℕ) : ℕ := ∏ p ∈ Nat.primesBelow k, p

theorem Q_pos (k : ℕ) : 0 < Q k :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primesBelow hp).pos)

theorem not_dvd_of_coprime_Q {k r p : ℕ} (hr : Nat.Coprime r (Q k)) (hp : p.Prime)
    (hpk : p < k) : ¬ p ∣ r := by
  intro hpr
  have hpQ : p ∣ Q k :=
    Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primesBelow.mpr ⟨hpk, hp⟩)
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr hpr hpQ)

theorem coprime_Q_of_not_dvd {k r : ℕ} (h : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ r) :
    Nat.Coprime r (Q k) := by
  unfold Q
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpk, hpp⟩ := Nat.mem_primesBelow.mp hp
  exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (h p hpp hpk)).symm

theorem coprime_of_lt {k r u : ℕ} (hr : Nat.Coprime r (Q k)) (hu : u ≠ 0) (huk : u < k) :
    Nat.Coprime r u := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hpu
  exact not_dvd_of_coprime_Q hr hp
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpu) huk) hpr

theorem sm_of_coprime_Q {k r : ℕ} (_hr0 : r ≠ 0) (hr : Nat.Coprime r (Q k)) : sm k r = 1 := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero k r) one_ne_zero
  intro p
  rw [factorization_sm_apply, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs with hpk
  · by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime_Q hr hp hpk)
    · exact Nat.factorization_eq_zero_of_not_prime r hp
  · rfl

theorem rg_mul_of_coprime {k r s : ℕ} (hr0 : r ≠ 0) (hr : Nat.Coprime r (Q k)) (hs0 : s ≠ 0)
    (hs : sm k s = s) : rg k (r * s) = r := by
  unfold rg
  rw [sm_mul k hr0 hs0, sm_of_coprime_Q hr0 hr, hs, one_mul,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0)]

theorem rg_coprime_Q (k : ℕ) {n : ℕ} (hn : n ≠ 0) : Nat.Coprime (rg k n) (Q k) := by
  apply coprime_Q_of_not_dvd
  intro p hp hpk hpr
  have h1 := hp.factorization_pos_of_dvd (rg_ne_zero k hn) hpr
  have h2 : (rg k n).factorization p = n.factorization p - (sm k n).factorization p := by
    unfold rg
    rw [Nat.factorization_div (sm_dvd k hn), Finsupp.tsub_apply]
  rw [h2, factorization_sm_apply] at h1
  simp only [hpk, ↓reduceIte] at h1
  omega

/-! ## Triples and rough parts -/

/-- The three elements of a triple with parameter `v < K` have the same `2 K`-rough part. -/
theorem TripLt.rg_eq {K a b c : ℕ} (h : TripLt K a b c) :
    rg (2 * K) a = rg (2 * K) b ∧ rg (2 * K) b = rg (2 * K) c := by
  obtain ⟨d, u, v, hd, hu, huv, hvK, -, rfl, rfl, rfl⟩ := h
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have huv0 : u + v ≠ 0 := by omega
  have su : sm (2 * K) u = u := sm_of_lt hu0 (by omega)
  have sv : sm (2 * K) v = v := sm_of_lt hv0 (by omega)
  have suv : sm (2 * K) (u + v) = u + v := sm_of_lt huv0 (by omega)
  have s1 : sm (2 * K) (u * v) = u * v := by rw [sm_mul _ hu0 hv0, su, sv]
  have s2 : sm (2 * K) (u * (u + v)) = u * (u + v) := by rw [sm_mul _ hu0 huv0, su, suv]
  have s3 : sm (2 * K) (v * (u + v)) = v * (u + v) := by rw [sm_mul _ hv0 huv0, sv, suv]
  have e1 : rg (2 * K) (d * u * v) = rg (2 * K) d := by
    rw [mul_assoc d u v]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hu0 hv0) s1
  have e2 : rg (2 * K) (d * u * (u + v)) = rg (2 * K) d := by
    rw [mul_assoc d u (u + v)]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hu0 huv0) s2
  have e3 : rg (2 * K) (d * v * (u + v)) = rg (2 * K) d := by
    rw [mul_assoc d v (u + v)]
    exact rg_mul_smooth _ hd0 (mul_ne_zero hv0 huv0) s3
  exact ⟨e1.trans e2.symm, e2.trans e3.symm⟩

/-- Multiplying a set by a rough number does not create or destroy triples. -/
theorem freeLt_image_mul {K r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime r (Q (2 * K)))
    (A : Finset ℕ) : FreeLt K (A.image (fun s => r * s)) ↔ FreeLt K A := by
  constructor
  · intro h a ha b hb c hc ht
    obtain ⟨d, u, v, hd, hu, huv, hvK, hc', rfl, rfl, rfl⟩ := ht
    refine h (r * (d * u * v)) (Finset.mem_image_of_mem _ ha) (r * (d * u * (u + v)))
      (Finset.mem_image_of_mem _ hb) (r * (d * v * (u + v))) (Finset.mem_image_of_mem _ hc) ?_
    exact ⟨r * d, u, v, Nat.mul_pos hr hd, hu, huv, hvK, hc', by ring, by ring, by ring⟩
  · intro h x hx y hy z hz ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d, u, v, hd, hu, huv, hvK, hc', h1, h2, h3⟩ := ht
    have h1' : r * a = d * u * v := h1
    have h2' : r * b = d * u * (u + v) := h2
    have h3' : r * c = d * v * (u + v) := h3
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    have hcu : Nat.Coprime r u := coprime_of_lt hcop hu0 (by omega)
    have hcv : Nat.Coprime r v := coprime_of_lt hcop hv0 (by omega)
    have hrd : r ∣ d := by
      apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_right hcu hcv)
      rw [← mul_assoc, ← h1']
      exact dvd_mul_right r a
    obtain ⟨d', rfl⟩ := hrd
    have hd' : 0 < d' := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp at hd
    refine h a ha b hb c hc ⟨d', u, v, hd', hu, huv, hvK, hc', ?_, ?_, ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h1']
      ring
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h2']
      ring
    · apply Nat.eq_of_mul_eq_mul_left hr
      rw [h3']
      ring

/-! ## The largest free subset of an image and of a disjoint union -/

theorem mf_image (P P' : Finset ℕ → Prop) (V : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : Function.Injective φ) (hP : ∀ A : Finset ℕ, P (A.image φ) ↔ P' A) :
    mf P (V.image φ) = mf P' V := by
  apply le_antisymm
  · apply mf_le
    intro B hB hPB
    have hBeq : (V.filter (fun x => φ x ∈ B)).image φ = B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp (hB hy)
        exact ⟨x, ⟨hxV, hy⟩, rfl⟩
    have hP' : P' (V.filter (fun x => φ x ∈ B)) := (hP _).mp (by rw [hBeq]; exact hPB)
    calc B.card = ((V.filter (fun x => φ x ∈ B)).image φ).card := by rw [hBeq]
      _ = (V.filter (fun x => φ x ∈ B)).card := Finset.card_image_of_injective _ hφ
      _ ≤ mf P' V := le_mf (Finset.filter_subset _ _) hP'
  · apply mf_le
    intro A hA hPA
    calc A.card = (A.image φ).card := (Finset.card_image_of_injective _ hφ).symm
      _ ≤ mf P (V.image φ) := le_mf (Finset.image_subset_image hA) ((hP A).mpr hPA)

theorem mf_biUnion (P : Finset ℕ → Prop) (h0 : P ∅)
    (hsub : ∀ A B : Finset ℕ, P A → B ⊆ A → P B)
    (I : Finset ℕ) (V : ℕ → Finset ℕ) (c : ℕ → ℕ)
    (hc : ∀ i ∈ I, ∀ x ∈ V i, c x = i)
    (hloc : ∀ A : Finset ℕ, A ⊆ I.biUnion V →
      (∀ i ∈ I, P (A.filter (fun x => c x = i))) → P A) :
    mf P (I.biUnion V) = ∑ i ∈ I, mf P (V i) := by
  apply le_antisymm
  · apply mf_le
    intro A hA hPA
    have hmaps : Set.MapsTo c (A : Set ℕ) (I : Set ℕ) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hA (Finset.mem_coe.mp hx))
      rw [hc i hi x hxi]
      exact Finset.mem_coe.mpr hi
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro i _
    apply le_mf
    · intro x hx
      obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (hA hxA)
      have hji : j = i := (hc j hj x hxj).symm.trans hxi
      rw [← hji]
      exact hxj
    · exact hsub A _ hPA (Finset.filter_subset _ _)
  · choose! Af hAf using fun i => exists_mf h0 (V i)
    have hB : (I.biUnion Af).card = ∑ i ∈ I, (Af i).card := by
      apply Finset.card_biUnion
      intro i hi j hj hij
      show Disjoint (Af i) (Af j)
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact hij ((hc i (Finset.mem_coe.mp hi) x ((hAf i).1 hxi)).symm.trans
        (hc j (Finset.mem_coe.mp hj) x ((hAf j).1 hxj)))
    have hPB : P (I.biUnion Af) := by
      apply hloc
      · exact Finset.biUnion_mono (fun i _ => (hAf i).1)
      · intro i _
        apply hsub (Af i) _ (hAf i).2.1
        intro x hx
        obtain ⟨hxB, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxB
        have hji : j = i := (hc j hj x ((hAf j).1 hxj)).symm.trans hxi
        rw [← hji]
        exact hxj
    calc ∑ i ∈ I, mf P (V i) = ∑ i ∈ I, (Af i).card :=
          Finset.sum_congr rfl (fun i _ => (hAf i).2.2.symm)
      _ = (I.biUnion Af).card := hB.symm
      _ ≤ mf P (I.biUnion V) := le_mf (Finset.biUnion_mono (fun i _ => (hAf i).1)) hPB

/-! ## The decomposition -/

/-- The `k`-smooth numbers in `[1, m]`. -/
noncomputable def Sm (k m : ℕ) : Finset ℕ := (Icc 1 m).filter (fun n => sm k n = n)

theorem mem_Sm {k m n : ℕ} : n ∈ Sm k m ↔ (1 ≤ n ∧ n ≤ m) ∧ sm k n = n := by
  unfold Sm
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem Sm_mono (k : ℕ) {m m' : ℕ} (h : m ≤ m') : Sm k m ⊆ Sm k m' := by
  intro n hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Sm.mp hn
  exact mem_Sm.mpr ⟨⟨h1, h2.trans h⟩, h3⟩

theorem card_Sm_le (k m : ℕ) : (Sm k m).card ≤ 2 ^ (Nat.primesBelow k).card * Nat.sqrt m := by
  refine (Finset.card_le_card ?_).trans (Nat.smoothNumbersUpTo_card_le m k)
  intro n hn
  obtain ⟨⟨h1, h2⟩, hsm⟩ := mem_Sm.mp hn
  have hn0 : n ≠ 0 := by omega
  rw [Nat.mem_smoothNumbersUpTo]
  refine ⟨h2, Nat.mem_smoothNumbers'.mpr ?_⟩
  intro p hp hpn
  have h3 := hp.factorization_pos_of_dvd hn0 hpn
  rw [← hsm, factorization_sm_apply] at h3
  split_ifs at h3 with hlt
  · exact hlt
  · exact absurd h3 (lt_irrefl 0)

/-- `{1, …, N}` is the union of the classes `r * Sm (N / r)`, `r` rough. -/
theorem Icc_eq_biUnion (K N : ℕ) :
    Icc 1 N = ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
      (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, mem_Sm]
  constructor
  · rintro ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hmul := sm_mul_rg (2 * K) hn0
    have hr0 := rg_ne_zero (2 * K) hn0
    have hr0' : 0 < rg (2 * K) n := Nat.pos_of_ne_zero hr0
    have hrle : rg (2 * K) n ≤ n := Nat.le_of_dvd (by omega) (rg_dvd (2 * K) hn0)
    refine ⟨rg (2 * K) n, ⟨⟨hr0', by omega⟩, rg_coprime_Q (2 * K) hn0⟩, sm (2 * K) n,
      ⟨⟨sm_pos _ _, ?_⟩, sm_sm _ _⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hr0', hmul]
      exact hnN
    · rw [mul_comm]
      exact hmul
  · rintro ⟨r, ⟨⟨hr1, hrN⟩, -⟩, s, ⟨⟨hs1, hsN⟩, -⟩, rfl⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hsN
    refine ⟨Nat.mul_pos hr1 hs1, ?_⟩
    rw [mul_comm]
    exact h

/-- The truncated problem on `{1, …, N}` splits according to the rough part. -/
theorem mf_decomp (K N : ℕ) :
    mf (FreeLt K) (Icc 1 N)
      = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) (Sm (2 * K) (N / r)) := by
  have hc : ∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
      ∀ x ∈ (Sm (2 * K) (N / r)).image (fun s => r * s), rg (2 * K) x = r := by
    intro r hr x hx
    obtain ⟨hr1, hcop⟩ := Finset.mem_filter.mp hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨hs1, -⟩, hsm⟩ := mem_Sm.mp hs
    have hr0 : r ≠ 0 := by
      have := (Finset.mem_Icc.mp hr1).1
      omega
    exact rg_mul_of_coprime hr0 hcop (by omega) hsm
  have hloc : ∀ A : Finset ℕ,
      A ⊆ ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
        (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) →
      (∀ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
        FreeLt K (A.filter (fun x => rg (2 * K) x = r))) → FreeLt K A := by
    intro A hA hfil a ha b hb c hc' ht
    obtain ⟨hab, hbc⟩ := ht.rg_eq
    obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.mp (hA ha)
    have hra : rg (2 * K) a = r := hc r hr a har
    exact hfil r hr a (Finset.mem_filter.mpr ⟨ha, hra⟩)
      b (Finset.mem_filter.mpr ⟨hb, hab.symm.trans hra⟩)
      c (Finset.mem_filter.mpr ⟨hc', hbc.symm.trans (hab.symm.trans hra)⟩) ht
  have hstep := mf_biUnion (FreeLt K) (freeLt_empty K) (fun _ _ hA hBA => hA.subset hBA)
    ((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))))
    (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s)) (rg (2 * K)) hc hloc
  calc mf (FreeLt K) (Icc 1 N)
      = mf (FreeLt K) (((Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K)))).biUnion
          (fun r => (Sm (2 * K) (N / r)).image (fun s => r * s))) :=
        congrArg (mf (FreeLt K)) (Icc_eq_biUnion K N)
    _ = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) ((Sm (2 * K) (N / r)).image (fun s => r * s)) := hstep
    _ = ∑ r ∈ (Icc 1 N).filter (fun r => Nat.Coprime r (Q (2 * K))),
          mf (FreeLt K) (Sm (2 * K) (N / r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨hr1, hcop⟩ := Finset.mem_filter.mp hr
        have hr0 : 0 < r := (Finset.mem_Icc.mp hr1).1
        exact mf_image (FreeLt K) (FreeLt K) _ (fun s => r * s)
          (fun x y h => Nat.eq_of_mul_eq_mul_left hr0 h)
          (fun A => freeLt_image_mul hr0 hcop A)

end S302
