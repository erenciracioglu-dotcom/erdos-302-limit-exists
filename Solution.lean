module

public import Mathlib
public import S302

@[expose] public section

/-!
# Proved solution

`Erdos302.NoUnitFractionTriple`, `Erdos302.IsMaxNoTripleCard` and the statement of `Erdos302.limit_exists` are
those of `Challenge.lean`. The proof is `S302.erdos_302_limit_exists` (`S302/Main.lean`). The library states that
theorem with its own copies `S302.NoUnitFractionTriple` and `S302.IsMaxNoTripleCard` of the two definitions; they
agree with the definitions below by unfolding.
-/

open Filter Finset
open scoped Topology

namespace Erdos302

/--
A finite set $A$ of positive integers admits no solution to
$\frac{1}{a} = \frac{1}{b} + \frac{1}{c}$ with $a, b, c$ distinct elements of $A$.
-/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/--
$f N$ is the size of the largest $A ⊆ \{1, …, N\}$ containing no solution to
$\frac{1}{a} = \frac{1}{b} + \frac{1}{c}$ with distinct $a, b, c ∈ A$.
-/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/--
**Erdős Problem 302: the limit exists.**
Let `f N` be the largest size of a subset of `{1, …, N}` that contains no three distinct elements `a`, `b`, `c`
with `1/a = 1/b + 1/c`. Then `f N / N` converges as `N → ∞`.
-/
theorem limit_exists (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 c) :=
  S302.erdos_302_limit_exists f fun N => hf N

end Erdos302
