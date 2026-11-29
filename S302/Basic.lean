module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace S302

/-!
# Erdős Problem 302: definitions, the parametrization of the triples, and a "largest free subset" API

`NoUnitFractionTriple` and `IsMaxNoTripleCard` are copied from
`FormalConjectures/ErdosProblems/302.lean` (formal-conjectures, Apache-2.0).
-/

/-- A finite set of positive integers with no solution of `1/a = 1/b + 1/c` in distinct elements. -/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- `m` is the largest size of a subset of `{1, …, N}` without a unit fraction triple. -/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/-- `(a, b, c) = (d u v, d u (u + v), d v (u + v))` with `0 < d`, `0 < u < v`, `gcd u v = 1`. -/
def Trip (a b c : ℕ) : Prop :=
  ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ u < v ∧ Nat.Coprime u v ∧
    a = d * u * v ∧ b = d * u * (u + v) ∧ c = d * v * (u + v)

/-- A triple whose parameter `v` is smaller than `K`. -/
def TripLt (K a b c : ℕ) : Prop :=
  ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ u < v ∧ v < K ∧ Nat.Coprime u v ∧
    a = d * u * v ∧ b = d * u * (u + v) ∧ c = d * v * (u + v)

/-- No triple inside `A`. -/
def FreeAll (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ Trip a b c

/-- No triple with parameter `v < K` inside `A`. -/
def FreeLt (K : ℕ) (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ TripLt K a b c

theorem TripLt.trip {K a b c : ℕ} (h : TripLt K a b c) : Trip a b c := by
  obtain ⟨d, u, v, hd, hu, huv, -, hcop, ha, hb, hc⟩ := h
  exact ⟨d, u, v, hd, hu, huv, hcop, ha, hb, hc⟩

theorem FreeAll.freeLt {A : Finset ℕ} (h : FreeAll A) (K : ℕ) : FreeLt K A :=
  fun a ha b hb c hc ht => h a ha b hb c hc ht.trip

theorem freeAll_empty : FreeAll ∅ := fun a ha => by simp at ha

theorem freeLt_empty (K : ℕ) : FreeLt K ∅ := fun a ha => by simp at ha

theorem FreeLt.subset {K : ℕ} {A B : Finset ℕ} (h : FreeLt K A) (hBA : B ⊆ A) : FreeLt K B :=
  fun a ha b hb c hc => h a (hBA ha) b (hBA hb) c (hBA hc)

theorem FreeAll.subset {A B : Finset ℕ} (h : FreeAll A) (hBA : B ⊆ A) : FreeAll B :=
  fun a ha b hb c hc => h a (hBA ha) b (hBA hb) c (hBA hc)

/-- The elements of a triple are positive and increasing. -/
theorem Trip.lt_lt {a b c : ℕ} (h : Trip a b c) : 0 < a ∧ a < b ∧ b < c := by
  obtain ⟨d, u, v, hd, hu, huv, -, rfl, rfl, rfl⟩ := h
  have hv : 0 < v := lt_trans hu huv
  have hdu : 0 < d * u := Nat.mul_pos hd hu
  refine ⟨Nat.mul_pos hdu hv, ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (by omega) hdu
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left huv hd) (by omega)

/-- A triple solves `1/a = 1/b + 1/c`. -/
theorem Trip.eq {a b c : ℕ} (h : Trip a b c) :
    (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c := by
  obtain ⟨d, u, v, hd, hu, huv, -, rfl, rfl, rfl⟩ := h
  have hv : 0 < v := lt_trans hu huv
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have huv' : (u : ℚ) + v ≠ 0 := by
    have : (0 : ℚ) < (u : ℚ) + v := by
      have h1 : (0 : ℚ) < u := by exact_mod_cast hu
      have h2 : (0 : ℚ) < v := by exact_mod_cast hv
      linarith
    exact this.ne'
  push_cast
  rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero hd' hu') huv')
    (mul_ne_zero (mul_ne_zero hd' hv') huv'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' hu') hv')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd' hu') huv')
        (mul_ne_zero (mul_ne_zero hd' hv') huv'))]
  ring

/-- Every solution of `1/a = 1/b + 1/c` in positive integers with `b < c` is a triple. -/
theorem trip_of_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b < c)
    (h : (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c) : Trip a b c := by
  have hnat : b * c = a * (b + c) := by
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [div_add_div _ _ hb' hc', div_eq_div_iff ha' (mul_ne_zero hb' hc')] at h
    have h2 : (b : ℚ) * c = a * (b + c) := by linear_combination h
    exact_mod_cast h2
  obtain ⟨g, u, v, hg, hcop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c hb)
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have huv : u < v := lt_of_mul_lt_mul_right hbc (Nat.zero_le g)
  have hv : 0 < v := lt_trans hu huv
  have key : g * (u * v) = a * (u + v) := by
    have h3 : g * (u * v) * g = a * (u + v) * g := by
      calc g * (u * v) * g = u * g * (v * g) := by ring
        _ = a * (u * g + v * g) := hnat
        _ = a * (u + v) * g := by ring
    exact Nat.eq_of_mul_eq_mul_right hg h3
  have hcop' : Nat.Coprime (u + v) (u * v) :=
    Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr hcop.symm)
      (Nat.coprime_add_self_left.mpr hcop)
  have hdvd : (u + v) ∣ g := by
    have h4 : (u + v) ∣ g * (u * v) := by
      rw [key]
      exact dvd_mul_left _ _
    exact hcop'.dvd_of_dvd_mul_right h4
  obtain ⟨d, rfl⟩ := hdvd
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
  have hsum : 0 < u + v := by omega
  have ha_eq : a = d * u * v := by
    have h5 : a * (u + v) = d * u * v * (u + v) := by
      rw [← key]
      ring
    exact Nat.eq_of_mul_eq_mul_right hsum h5
  exact ⟨d, u, v, hd, hu, huv, hcop, ha_eq, by ring, by ring⟩

/-- For sets of positive integers, the condition of formal-conjectures says that there is no
triple. -/
theorem noUnitFractionTriple_iff_freeAll {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    NoUnitFractionTriple A ↔ FreeAll A := by
  constructor
  · intro h a ha b hb c hc ht
    obtain ⟨-, hab, hbc⟩ := ht.lt_lt
    exact h a ha b hb c hc hab.ne (hab.trans hbc).ne hbc.ne ht.eq
  · intro h a ha b hb c hc _ _ hbc heq
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · exact h a ha b hb c hc (trip_of_eq (hpos a ha) (hpos b hb) (hpos c hc) hlt heq)
    · exact h a ha c hc b hb
        (trip_of_eq (hpos a ha) (hpos c hc) (hpos b hb) hgt (by rw [heq, add_comm]))

/-! ## Largest subset with a property -/

open Classical in
/-- The largest cardinality of a subset of `V` with the property `P`. -/
noncomputable def mf (P : Finset ℕ → Prop) (V : Finset ℕ) : ℕ :=
  (V.powerset.filter P).sup Finset.card

theorem le_mf {P : Finset ℕ → Prop} {A V : Finset ℕ} (hA : A ⊆ V) (hP : P A) :
    A.card ≤ mf P V := by
  classical
  unfold mf
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hP⟩)

theorem mf_le {P : Finset ℕ → Prop} {V : Finset ℕ} {n : ℕ}
    (h : ∀ A ⊆ V, P A → A.card ≤ n) : mf P V ≤ n := by
  classical
  unfold mf
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact h A hA.1 hA.2

theorem mf_le_card (P : Finset ℕ → Prop) (V : Finset ℕ) : mf P V ≤ V.card :=
  mf_le fun _ hA _ => Finset.card_le_card hA

theorem exists_mf {P : Finset ℕ → Prop} (h0 : P ∅) (V : Finset ℕ) :
    ∃ A ⊆ V, P A ∧ A.card = mf P V := by
  classical
  have hne : (V.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset V, h0⟩⟩
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  unfold mf
  exact hAeq.symm

theorem mf_mono {P : Finset ℕ → Prop} {V W : Finset ℕ} (h : V ⊆ W) : mf P V ≤ mf P W :=
  mf_le fun _ hA hP => le_mf (hA.trans h) hP

theorem mf_mono_prop {P Q : Finset ℕ → Prop} (hPQ : ∀ A, P A → Q A) (V : Finset ℕ) :
    mf P V ≤ mf Q V :=
  mf_le fun A hA hP => le_mf hA (hPQ A hP)

theorem mf_eq_of_isGreatest {P : Finset ℕ → Prop} (h0 : P ∅) {V : Finset ℕ} {m : ℕ}
    (h : IsGreatest {k | ∃ A ⊆ V, P A ∧ A.card = k} m) : m = mf P V := by
  apply le_antisymm
  · obtain ⟨A, hA, hP, rfl⟩ := h.1
    exact le_mf hA hP
  · obtain ⟨A, hA, hP, hcard⟩ := exists_mf h0 V
    exact h.2 ⟨A, hA, hP, hcard⟩

/-- The extremal function of the problem is `mf FreeAll` on `{1, …, N}`. -/
theorem f_eq_mf (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) :
    f N = mf FreeAll (Finset.Icc 1 N) := by
  apply mf_eq_of_isGreatest freeAll_empty
  have hS : {k | ∃ A ⊆ Finset.Icc 1 N, FreeAll A ∧ A.card = k} =
      {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} := by
    ext k
    constructor
    · rintro ⟨A, hA, hP, rfl⟩
      exact ⟨A, hA, (noUnitFractionTriple_iff_freeAll
        (fun a ha => (Finset.mem_Icc.mp (hA ha)).1)).mpr hP, rfl⟩
    · rintro ⟨A, hA, hP, rfl⟩
      exact ⟨A, hA, (noUnitFractionTriple_iff_freeAll
        (fun a ha => (Finset.mem_Icc.mp (hA ha)).1)).mp hP, rfl⟩
  rw [hS]
  exact hf N

/-- Fewer forbidden triples allow larger sets. -/
theorem mf_freeAll_le_mf_freeLt (K : ℕ) (V : Finset ℕ) : mf FreeAll V ≤ mf (FreeLt K) V :=
  mf_mono_prop (fun _ h => h.freeLt K) V

end S302
