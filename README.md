# Erdős Problem 302: a Lean proof that the limit of f(N)/N exists

**Status.** This does not solve Erdős Problem 302, and the theorem is not new. As far as we know, the existence
of the limit was first claimed by Dmitry Khanukov, in a manuscript dated 17 September 2026 (see "Relation to
earlier work"). This repository contains a proof of that statement checked by Lean 4. It was written without
consulting the manuscript, which we did not know at the time. As far as we know it is the first formal proof of
the statement. First published 29 November 2026. License: Apache-2.0.

**Registry record:**
[PALOMAR-2026-11-29-000077](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000077)
(version 1, commit `327ba0b`) records `Erdos302.limit_exists` (`Challenge.lean`, `Solution.lean`,
`comparator.json`). Before a record can be registered, the registry rebuilds the project in a sandbox and checks the
solution file against the challenge file with Comparator and the Lean, NanoDa and con-ron kernels. The record is
about the formal proof only; it says nothing about who proved the statement first.

## The problem
Let `f(N)` be the largest size of a set `A ⊆ {1, …, N}` that contains no three distinct elements `a`, `b`, `c`
with `1/a = 1/b + 1/c`. Erdős and Graham (1980) asked for an estimate of `f(N)`, and in particular whether
`f(N) = (1/2 + o(1)) N`. See <https://www.erdosproblems.com/302>. The second question has a negative answer
(Cambie: `f(N) ≥ (5/8 + o(1)) N`). The first is open.

## The theorem (Lean 4, no `sorry`, standard axioms only)

```lean
theorem Erdos302.limit_exists (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 c)
```

`NoUnitFractionTriple`, `IsMaxNoTripleCard` and the hypothesis `hf` are those of
[`FormalConjectures/ErdosProblems/302.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/302.lean):

```lean
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m
```

What the theorem gives and what it does not:

* The value of the limit is not determined. The problem stays open.
* In formal-conjectures the open problem is the statement `erdos_302.parts.i`: `f N / N` tends to a real number
  whose value is the unknown. The theorem shows that this question is well posed. It is proposed there as a solved
  variant, `erdos_302.variants.limit_exists`, in issue
  [#8666](https://github.com/google-deepmind/formal-conjectures/issues/8666).
* Upper bounds for `limsup f(N)/N` and lower bounds for `liminf f(N)/N` are bounds for one number `c`. With the
  results quoted below, `5/8 ≤ c ≤ 0.8461739827964010`; both inequalities have Lean proofs by other authors.
* The library proves more than the recorded statement. If only the triples with parameter `v < K` are forbidden
  (finitely many "primitive ratios" `u/v`; see "Idea of the proof"), the corresponding maximum `g_K(N)` has a
  limit `c_K` (`S302.truncated_limit`), and for `K = 2^(2^M)` one has `0 ≤ g_K(N) - f(N) ≤ ε(M) N` for all `N`,
  with `ε(M) → 0` (`S302.pruning`). So `c` is the limit of the `c_K`.

## Relation to earlier work (what is new here and what is not)

* **The theorem is not new.** Dmitry Khanukov, *A limiting density for the distinct-variable Erdős Problem 302*,
  manuscript dated 17 September 2026:
  [`paper/limit-density`](https://github.com/khanukov/erdos302/tree/ec770bcfd86861bac7f682c5f839d094cc16c604/paper/limit-density)
  in the repository `khanukov/erdos302`, added there on 21 September 2026 (commit `a60f435`). Its main theorem
  says that the limit `α` exists, that `0 ≤ f_R(N) - f(N) ≤ C N (log R)^(-1/1000)` for the problem `f_R`
  truncated at `v ≤ R`, and that `α = inf α_R`. Its README calls it a preliminary proof candidate that has not
  been refereed. It is not formalized. It uses K. Ford's theorem on integers with a divisor in a given interval (Ann. of Math. 168, 2008)
  as an external input. It is not mentioned on the problem page of erdosproblems.com, where the same author's
  proof claim of 13 September 2026 lists his bounds only.
* **Same plan.** Both proofs parametrize the solutions as `(d u v, d u (u+v), d v (u+v))`, treat the problem with
  bounded `v` by splitting integers into a smooth and a rough part, delete the integers that have too many small
  prime factors at some scale, and count the remaining solutions with large `v` with the weight
  `z^(3 Ω(d) + 2 Ω(u v (u+v)))`, using a sieve with the local densities `1/p` and `(3p - 2)/p²`.
* **Differences.** The manuscript uses one sieve level for `d` and for `(u, v)`. That needs `d ≥ N^η`, and the
  range `d < N^η` is handled there by Ford's theorem. The proof here uses separate levels for `d` and for `(u, v)`
  and sums the resulting bound directly, so it needs neither Ford's theorem nor anything else outside Mathlib.
  It uses a weighted Brun sieve (Bonferroni inequalities) where the manuscript uses a Selberg sieve. In the other
  direction, the manuscript has more: an explicit rate and a variational formula for the limit. The recorded
  statement here is the bare existence of the limit.
* **How independent is it?** The Lean proof was written on 29 November 2026 from a proof plan given by an AI
  model (GPT-6.2 Astra), which was asked without tools or internet access and named no source. The maintainer and
  the model that wrote the Lean code did not know the manuscript. We found it the same day, after the Lean proof
  was complete, when the maintainer copied the comments and proof claims of the problem page (our tools cannot
  read them) and we followed the link in Khanukov's proof claim. The manuscript had been public for two months,
  and we cannot tell whether GPT-6.2 Astra had been exposed to it. We therefore claim a machine-checked proof
  written without consulting the manuscript, and no priority of any kind.
* **Known bounds** (not part of this repository): `f(N) ≥ (5/8 + o(1)) N` (Cambie; a Lean proof is linked in
  formal-conjectures PR [#8275](https://github.com/google-deepmind/formal-conjectures/pull/8275)); a lower-order
  improvement `5N/8 + N/(log N)^(β + o(1))` (Sam Korsky, comment of 5 July 2026 on the problem page) and
  `(5/8 + δ) N` with a very small `δ > 0` (Khanukov, [preprint v0.2.0](https://doi.org/10.5281/zenodo.22737316),
  with Lean); `f(N) ≤ (9/10 + o(1)) N` (van Doorn), `≤ (0.8461739827964010 + o(1)) N`
  (Kenta Kitamura, [Lean proof](https://github.com/KitaKen1/erdos-302-upper-bound)), and a computer-assisted
  `0.830783022367` (Khanukov, [preprint v0.3.0](https://doi.org/10.5281/zenodo.24457000), not fully formalized).
  We have not checked any of these.
* The two comments on the problem page (Kenta Kitamura, 25 September 2026; Sam Korsky, 5 July 2026) and its two
  proof claims (Dmitry Khanukov, 13 September 2026; Robert Schuh, 20 July 2026) concern bounds. None of them
  mentions the existence of the limit. They were read on 29 November 2026 in a copy made by the maintainer.

## Idea of the proof
For positive `a`, `b`, `c` with `b < c`, the equation `1/a = 1/b + 1/c` holds exactly when
`(a, b, c) = (d u v, d u (u+v), d v (u+v))` with `d ≥ 1`, `1 ≤ u < v`, `gcd(u, v) = 1` (`S302/Basic.lean`).
Let `g_K(N)` be the largest size of a subset of `{1, …, N}` without such triples with `v < K`. Then
`f(N) ≤ g_K(N)`.

* **Bounded `v` has a limit** (`Rough.lean`, `Truncated.lean`). Write `n = s r` with `s` a product of primes below
  `2K` and `r` free of such primes. For `v < K` the three members of a triple have the same `r`, so
  `g_K(N) = Σ_r h(⌊N/r⌋)`, where `h(m)` is the answer for the smooth numbers up to `m` and `r` runs over the rough
  numbers. With `H(n) = h(n) - h(n-1) ≥ 0` and an exchange of the two sums,
  `g_K(N) = Σ_{n ≤ N} H(n) · #{r ≤ N/n rough}`. The number of rough `r ≤ x` is `ρ x + O(1)` by periodicity, and
  `h(N) ≤ 2^π(2K) √N`. Hence `g_K(N)/N = ρ Σ_{n ≤ N} H(n)/n + O(1/√N)`, and the partial sums are monotone and
  bounded.
* **Good integers** (`Mertens.lean`, `Omega.lean`). Call `n` good (for a parameter `M`) if, for every `m ≥ M`, it
  has at most `1.01 · m log 2` prime factors `p ≤ 2^(2^(m+1))`, counted with multiplicity. A moment bound
  `Σ_{n ≤ N} t^(Ω_Q(n)) ≤ N ∏_{p ∈ Q} (1 + (t-1)/(p-t))`, valid for all `N`, and Mertens' theorem
  `Σ_{p ≤ n} 1/p = log log n + O(1)` (proved here, both directions) show that at most `ε₁(M) N` integers up to `N`
  are not good, with `ε₁(M) → 0`, uniformly in `N`.
* **A weighted sieve** (`Bonferroni.lean`, `Sieve.lean`, `Periodic.lean`, `Sieve1.lean`, `Sieve2.lean`,
  `SieveBounds.lean`). For `0 ≤ w ≤ 1`, `γ > 0` and boxes of side at least `2^s`,
  `Σ_{d ≤ D} (1-w)^(ω_Z(d)) ≤ C D s^(-(w-γ))` and
  `Σ_{u, v ≤ Y} (1-w)^(ω_Z(u v (u+v))) ≤ C Y² s^(-(3w-γ))`, where `ω_Z` counts the primes up to a level `Z = Z(s)`.
  This is Brun's sieve from weighted Bonferroni inequalities. The local count `3p - 2` of pairs `(u, v)` modulo
  `p` with `p | u v (u+v)` is exact, and the count over squarefree moduli comes from sums of periodic functions
  with coprime periods.
* **Few triples with three good members** (`Triples.lean`). The number of prime factors below a level is
  additive, so the three members of a triple carry `3 Ω(d) + 2 Ω(u v (u+v))` of them. If all three are good and
  `2^j ≤ v < 2^(j+1)`, this is at most `3.03 log j` at the level `2^j`. Weighting with `z = 2/3` and using the
  sieve for `d ≤ N/4^j` and for `u, v ≤ 2^(j+1)`, the number of such triples up to `N` is at most
  `C N j^(-3/8) (1 + s_j)^(-2/3)`, where `s_j = min(j, ⌊log₂ N⌋ - 2j)`. Since `3/8 + 2/3 > 1`, the sum over
  `j ≥ 2^M` is at most `C (2^M)^(-1/48) N`; here the two maps `j ↦ j` and `j ↦ ⌊log₂ N⌋ - 2j` are injective, which
  replaces a case distinction on the size of `d`.
* **Pruning** (`Prune.lean`). Take a largest set for `g_K(N)` with `K = 2^(2^M)`. Remove the integers that are not
  good, then one member of each remaining triple. The rest has no triple at all. So
  `g_K(N) ≤ f(N) + ε(M) N` for all `N`, with `ε(M) → 0`.
* **Conclusion** (`Main.lean`). `f(N)/N` is within `ε(M)` of a convergent sequence, for every `M`. So it is a
  Cauchy sequence.

## How it was made
* The proof plan is the answer of GPT-6.2 Astra (OpenAI) to one prompt, on 29 November 2026, in a sweep over open
  statements of formal-conjectures. The prompt, which quotes a short triage note by the same model, and the
  unedited answer are `notes/astra_question.md` and `notes/astra_answer.md`. The model had no tools and no
  internet access.
* Claude Fable 5.2 (Anthropic) audited the answer, rewrote the plan for Lean (`notes/blueprint.md`: checkpoints at
  powers of two, Mertens' theorem by Abel summation, a monotone limit in place of dominated convergence, a direct
  summation over scales) and wrote all the Lean code: 14 modules, about 4,300 lines, in about two and a half hours.
* Everything was compiled on the PC of Faruk Eren Çıracıoğlu (Independent Researcher, Türkiye), who initiated and
  supervised the project. He is an engineer, not a mathematician. No human expert has checked the argument:
  correctness rests on the Lean check, and the account of earlier work rests on the sources listed here.

## Checking it yourself
Lean `v4.36.0`, Mathlib `v4.36.0`. Every Lean file uses the module system. The library files only import Mathlib
and each other.

* `lake exe cache get`, then `lake build` builds the library and the two statement files.
* `Challenge.lean` states the theorem with `sorry`. `Solution.lean` proves the same statement.
  `lake comparator` checks that the statements and the two definitions agree and that the proof uses only
  `propext`, `Quot.sound` and `Classical.choice`. On Linux, `bash scripts/verify-comparator.sh` does this the way
  the [Palomar registry](https://palomar-registry.org/) does, with the NanoDa and con-ron kernels (it needs
  `bwrap`).
* `lake env lean referee/check_302.lean` restates the theorem with the definitions written out
  (`referee_statement`), checks that a function `f` as in the hypothesis exists (`referee_nonvacuous`), and prints
  the axioms. Each line should end with `[propext, Classical.choice, Quot.sound]`.

## Layout
`S302/` the Lean library, `Challenge.lean` and `Solution.lean` the statement and its proof in the form used by the
Palomar registry, `comparator.json` and `formalization.yaml` the matching configuration and metadata, `referee/`
the hand-written statement and axiom check, `logs/` the output of the referee and of the local Comparator run,
`notes/` the prompt, the model's unedited answer (its last line is a marker written by the driver script), the
blueprint and a small numerical check of the decomposition (none of them formalized as written), `scripts/` checks
taken from the Palomar template.
