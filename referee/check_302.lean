module

public import Solution

public section

/-!
Referee for the Erdős #302 limit theorem.

`referee_statement` restates the theorem by hand, with the two definitions of formal-conjectures written out, so
that the statement can be read without any definition of this repository. If this file compiles, the theorem
`Erdos302.limit_exists` of `Solution.lean` proves exactly that statement. `referee_nonvacuous` checks that the
hypothesis can be satisfied: a function `f` as in the statement exists. `#print axioms` shows what the theorems
depend on. The recorded statement is checked independently by `lake comparator` (`Challenge.lean` against
`Solution.lean`).
-/

open Filter
open scoped Topology

/-- The theorem with all definitions written out: `f N` is the greatest size of a subset of `{1, …, N}` without
three distinct elements `a`, `b`, `c` such that `1/a = 1/b + 1/c`; then `f N / N` converges. -/
theorem referee_statement (f : ℕ → ℕ)
    (hf : ∀ N : ℕ, IsGreatest
      {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
          (1 : ℚ) / (a : ℚ) ≠ (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ)) ∧ A.card = k} (f N)) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (𝓝 c) :=
  Erdos302.limit_exists f hf

/-- The hypothesis of the theorem can be satisfied. -/
theorem referee_nonvacuous : ∃ f : ℕ → ℕ, ∀ N : ℕ, Erdos302.IsMaxNoTripleCard N (f N) := by
  have key : ∀ N : ℕ, ∃ m : ℕ, Erdos302.IsMaxNoTripleCard N m := by
    intro N
    have hne : ({k | ∃ A ⊆ Finset.Icc 1 N, Erdos302.NoUnitFractionTriple A ∧ A.card = k} :
        Set ℕ).Nonempty := by
      refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
      intro a ha
      simp at ha
    have hbdd : BddAbove ({k | ∃ A ⊆ Finset.Icc 1 N, Erdos302.NoUnitFractionTriple A ∧ A.card = k} :
        Set ℕ) := by
      refine ⟨N, ?_⟩
      rintro k ⟨A, hA, -, rfl⟩
      have h := Finset.card_le_card hA
      simpa using h
    exact ⟨_, Nat.sSup_mem hne hbdd, fun k hk => le_csSup hbdd hk⟩
  choose f hf using key
  exact ⟨f, hf⟩

/-- The definitions of the statement files agree with the copies used by the library. -/
theorem referee_defs (N m : ℕ) : Erdos302.IsMaxNoTripleCard N m ↔ S302.IsMaxNoTripleCard N m :=
  Iff.rfl

#print axioms referee_statement
#print axioms referee_nonvacuous
#print axioms referee_defs
#print axioms Erdos302.limit_exists
#print axioms S302.erdos_302_limit_exists
#print axioms S302.limit_exists_of_mf
#print axioms S302.pruning
#print axioms S302.triples_count
#print axioms S302.truncated_limit
#print axioms S302.mf_decomp
#print axioms S302.sieve1_scale
#print axioms S302.sieve2_scale
#print axioms S302.bad_count
#print axioms S302.mertens_upper
#print axioms S302.mertens_lower
