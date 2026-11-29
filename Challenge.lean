module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 302: the limit of `f N / N` exists

## The problem

Let `f N` be the largest size of a set `A ⊆ {1, …, N}` that contains no three distinct elements `a`, `b`, `c` with
`1/a = 1/b + 1/c`. Erdős Problem 302 (<https://www.erdosproblems.com/302>), from Erdős and Graham (1980), asks
for an estimate of `f N`, and in particular whether `f N = (1/2 + o(1)) N`. The second question has a negative
answer, by Cambie's lower bound `(5/8 + o(1)) N`. The problem of estimating `f N` is open; the bounds known to
us are listed in `README.md`.

## The result recorded here

`f N / N` converges as `N → ∞`. The theorem does not give the value of the limit, and it does not solve the
problem. It shows that the question "what is the limit of `f N / N`?" is well posed. This is the form in which
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/302.lean)
states the open problem: `erdos_302.parts.i` asks for the real number that `f N / N` tends to. Upper bounds for
`limsup f N / N` and lower bounds for `liminf f N / N` are therefore bounds for one and the same number.

## The result is not new

The existence of the limit was first claimed, as far as we know, by Dmitry Khanukov, *A limiting density for the
distinct-variable Erdős Problem 302*, a manuscript dated 17 September 2026 in the repository
<https://github.com/khanukov/erdos302> (directory `paper/limit-density`, added on 21 September 2026). Its own
README calls it a preliminary proof candidate that has not been refereed. It is not formalized, and it uses
K. Ford's theorem on integers with a divisor in a given interval (Annals of Mathematics, 2008) as an external
input.

What this repository adds is a proof checked by Lean. The proof follows the same overall plan as the manuscript:
a decomposition by smooth and rough parts for the problem restricted to finitely many primitive ratios, and a
bound for the remaining solutions whose three members all have a normal number of small prime factors. It differs
in the range of small scaling parameter, where it uses neither Ford's theorem nor any other result outside
Mathlib, and it uses a weighted Brun sieve where the manuscript uses a Selberg sieve. Unlike the manuscript, the
recorded statement gives no rate of convergence and no formula for the limit.

The Lean proof was written without knowledge of the manuscript. We found the manuscript on 29 November 2026,
after the proof was complete, by following a link in a proof claim on the problem page. The plan of the proof had
been proposed by an AI model (GPT-6.2 Astra), which named no source; we cannot tell whether that model had been
exposed to the manuscript. See `README.md` and `formalization.yaml`.

## How the statement is encoded

`NoUnitFractionTriple` and `IsMaxNoTripleCard` below are copied, with their docstrings, from
`FormalConjectures/ErdosProblems/302.lean` (formal-conjectures, Apache-2.0), and the hypothesis `hf` is the one
used for every statement in that file.

* A set `A` is a `Finset ℕ`. In `IsMaxNoTripleCard` it is a subset of `Finset.Icc 1 N`, so its elements are
  positive. The equation is stated in `ℚ`.
* `IsMaxNoTripleCard N m` says that `m` is the greatest element of the set of sizes of admissible subsets of
  `{1, …, N}`. For every `N` exactly one such `m` exists (the empty set is admissible, and sizes are at most `N`),
  so the hypothesis `hf` determines `f`. That such an `f` exists is checked in `referee/check_302.lean`.
* For `N = 0` the quotient `(f 0 : ℝ) / 0` is `0` in Lean. This does not affect the limit.
* The conclusion is `∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 c)`: the sequence converges in `ℝ`.

## How it was produced

All mathematics and all Lean code were written by AI models (GPT-6.2 Astra and Claude Fable 5.2) under human
supervision. No human expert has reviewed the argument. See `README.md` and `formalization.yaml`.
The repository is licensed under Apache-2.0.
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
    ∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 c) := by
  sorry

end Erdos302
