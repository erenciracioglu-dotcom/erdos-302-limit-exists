module

public import Mathlib
public import S302.Basic
public import S302.Triples

@[expose] public section

set_option autoImplicit false

namespace S302

open Finset

/-!
# Pruning

A set `A ⊆ {1, …, N}` without triples of parameter `v < 2 ^ 2 ^ M` becomes free of all triples
after removing its elements that are not good and, for every remaining triple (all of whose
vertices are good, and whose parameter is `≥ 2 ^ 2 ^ M`), the vertex `d u v`.
-/

open Classical in
theorem bad_set : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    ∃ Bad : Finset ℕ, (∀ n ∈ Icc 1 N, n ∉ Bad → Good M n) ∧ (Bad.card : ℝ) ≤ ε M * N := by
  obtain ⟨ε, hε, h⟩ := bad_count
  refine ⟨ε, hε, fun M N => ⟨(Icc 1 N).filter (fun n => ¬ Good M n), ?_, ?_⟩⟩
  · intro n hn hnb
    by_contra hg
    exact hnb (Finset.mem_filter.mpr ⟨hn, hg⟩)
  · convert h M N

/-- The full problem and the problem restricted to parameters `v < 2 ^ 2 ^ M` differ by at most
`ε M * N`, uniformly in `N`. -/
theorem pruning : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ M N : ℕ,
    (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ) ≤ (mf FreeAll (Icc 1 N) : ℝ) + ε M * N := by
  obtain ⟨ε₁, hε₁, hbad⟩ := bad_set
  obtain ⟨ε₃, hε₃, htri⟩ := triples_count
  refine ⟨fun M => ε₁ M + ε₃ M, ?_, ?_⟩
  · have h := hε₁.add hε₃
    rw [add_zero] at h
    exact h
  · intro M N
    show (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ)
      ≤ (mf FreeAll (Icc 1 N) : ℝ) + (ε₁ M + ε₃ M) * N
    obtain ⟨Bad, hBad, hBadcard⟩ := hbad M N
    obtain ⟨A, hAsub, hAfree, hAcard⟩ := exists_mf (freeLt_empty (2 ^ 2 ^ M)) (Icc 1 N)
    have hfree : FreeAll ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)) := by
      intro a ha b hb c hc htrip
      obtain ⟨ha1, haR⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha1
      obtain ⟨hb1, -⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hbA, hbB⟩ := Finset.mem_sdiff.mp hb1
      obtain ⟨hc1, -⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc1
      obtain ⟨d, u, v, hd, hu, huv, hcop, rfl, rfl, rfl⟩ := htrip
      have hK : 2 ^ 2 ^ M ≤ v := by
        by_contra hlt
        exact hAfree _ haA _ hbA _ hcA
          ⟨d, u, v, hd, hu, huv, by omega, hcop, rfl, rfl, rfl⟩
      have hga := hBad _ (hAsub haA) haB
      have hgb := hBad _ (hAsub hbA) hbB
      have hgc := hBad _ (hAsub hcA) hcB
      have hcN : d * v * (u + v) ≤ N := (Finset.mem_Icc.mp (hAsub hcA)).2
      have hv : 0 < v := lt_trans hu huv
      have hdN : d ≤ N := by
        calc d = d * 1 := (mul_one d).symm
          _ ≤ d * (v * (u + v)) := Nat.mul_le_mul_left d (Nat.mul_pos hv (by omega))
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have hvN : v ≤ N := by
        calc v ≤ v * (u + v) := Nat.le_mul_of_pos_right v (by omega)
          _ ≤ d * (v * (u + v)) := Nat.le_mul_of_pos_left _ hd
          _ = d * v * (u + v) := (mul_assoc d v (u + v)).symm
          _ ≤ N := hcN
      have hmem : (d, u, v) ∈ TS M N :=
        mem_TS.mpr ⟨⟨⟨hd, hdN⟩, ⟨hu, by omega⟩, hv, hvN⟩, huv, hK, hcN, hga, hgb, hgc⟩
      exact haR (Finset.mem_image.mpr ⟨(d, u, v), hmem, rfl⟩)
    have hB : ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card
        ≤ mf FreeAll (Icc 1 N) :=
      le_mf (fun x hx => hAsub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1) hfree
    have h1 : A.card ≤ (A \ Bad).card + Bad.card := Finset.card_le_card_sdiff_add_card
    have h2 : (A \ Bad).card
        ≤ ((A \ Bad) \ (TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card
          + ((TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card :=
      Finset.card_le_card_sdiff_add_card
    have h3 : ((TS M N).image (fun t => t.1 * t.2.1 * t.2.2)).card ≤ (TS M N).card :=
      Finset.card_image_le
    have h4 : mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N)
        ≤ mf FreeAll (Icc 1 N) + (TS M N).card + Bad.card := by
      rw [← hAcard]
      omega
    have h5 : (mf (FreeLt (2 ^ 2 ^ M)) (Icc 1 N) : ℝ)
        ≤ (mf FreeAll (Icc 1 N) : ℝ) + ((TS M N).card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast h4
    have h6 := htri M N
    linarith

end S302
