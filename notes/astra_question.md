# Erdős Problem 302 — target `Erdos302.erdos_302.parts.i`

## Informal statement of the target
Let $f(N)$ be the size of the largest $A\subseteq \{1,\ldots,N\}$ such that there are no
solutions to
$$\frac{1}{a}= \frac{1}{b}+\frac{1}{c}$$
with distinct $a,b,c\in A$? Estimate $f(N)$.

The colouring version of this is [303], which was solved by Brown and Rödl [BrRo91].

## Target (Lean 4, google-deepmind/formal-conjectures)
```lean
theorem erdos_302.parts.i (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 erdos_302.parts.i.answer)
```

## Full source file `FormalConjectures/ErdosProblems/302.lean` (definitions, the main problem, recorded variants and references)
```lean
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 302

*References:*
- [erdosproblems.com/302](https://www.erdosproblems.com/302)
- [BrRo91] Brown, Tom C. and Rödl, Voijtech, Monochromatic solutions to equations with unit
  fractions. Bull. Austral. Math. Soc. (1991), 387-392.
- [ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
  theory. Monographies de L'Enseignement Mathematique (1980).
- [va25](https://github.com/Woett/Mathematical-shorts/blob/main/Two-colouring%20and%20density%20lead%20to%20solutions%20to%20an%20equation%20in%20unit%20fractions.pdf)
-/

@[expose] public section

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

def erdos_302.parts.i.answer : ℝ := sorry

/--
Let $f(N)$ be the size of the largest $A\subseteq \{1,\ldots,N\}$ such that there are no
solutions to
$$\frac{1}{a}= \frac{1}{b}+\frac{1}{c}$$
with distinct $a,b,c\in A$? Estimate $f(N)$.

The colouring version of this is [303], which was solved by Brown and Rödl [BrRo91].
-/
@[category research open, question value, AMS 11]
theorem erdos_302.parts.i (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 erdos_302.parts.i.answer) := by
  sorry

/--
In particular, is $f(N)=(\tfrac{1}{2}+o(1))N$?

This is false: it is contradicted by Cambie's lower bound of $(5/8+o(1))N$ recorded below,
since $5/8 > 1/2$.
-/
@[category research solved, AMS 11]
theorem erdos_302.parts.ii (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ¬ Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2)) := by
  sorry

/--
One can take either $A$ to be all odd integers in $[1,N]$ or all integers in $[N/2,N]$ to show
$f(N)\geq (1/2+o(1))N$.
-/
@[category research solved, AMS 11]
theorem erdos_302.variants.lower_half (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((1 : ℝ) / 2 - ε) * N ≤ f N := by
  refine Filter.Eventually.of_forall fun N => ?_
  set A : Finset ℕ := (Finset.range ((N + 1) / 2)).image (fun x => 2 * x + 1) with hA
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc]
    omega
  have hno : NoUnitFractionTriple A := by
    intro a ha b hb c hc _ _ _ h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    have hx : ((2 * x + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hy : ((2 * y + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hz : ((2 * z + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp at h
    have h' : (2 * y + 1) * (2 * z + 1) = (2 * x + 1) * (2 * z + 1 + (2 * y + 1)) := by
      exact_mod_cast h
    have := congrArg (· % 2) h'
    simp [Nat.mul_mod, Nat.add_mod] at this
  have hcard : A.card = (N + 1) / 2 := by
    rw [hA, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
      Finset.card_range]
  have hle : (N + 1) / 2 ≤ f N := by
    rw [← hcard]
    exact (hf N).2 ⟨A, hsub, hno, rfl⟩
  have h1 : (N : ℝ) ≤ 2 * ((N + 1) / 2 : ℕ) := by
    exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
  have h2 : (((N + 1) / 2 : ℕ) : ℝ) ≤ f N := by exact_mod_cast hle
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/--
Stijn Cambie has observed that
$$f(N)\geq (5/8+o(1))N,$$
taking $A$ to be all odd integers $\leq N/4$ and all integers in $[N/2,N]$.
-/
@[category research solved, AMS 11]
theorem erdos_302.variants.lower_five_eighths (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((5 : ℝ) / 8 - ε) * N ≤ f N := by
  sorry

/--
Wouter van Doorn has proved [va25] that
$$f(N) \leq (9/10+o(1))N.$$
-/
@[category research solved, AMS 11]
theorem erdos_302.variants.upper_nine_tenths (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Kenta Kitamura (KitaKen1 on GitHub) has given a Lean proof
([erdos-302-upper-bound](https://github.com/KitaKen1/erdos-302-upper-bound)) that
$$f(N) \leq (0.8461739827964010+o(1))N.$$
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-302-upper-bound/blob/9447ceb/lean/Erdos302ReflectiveUpperFC.lean#L92-L99"]
theorem erdos_302.variants.upper_0_8461739827964010 (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8461739827964010 : ℝ) / 10000000000000000 + ε) * N := by
  sorry

end Erdos302
```

## Notes from a quick triage pass (unverified; ignore if unhelpful)
Erdos302.erdos_302.parts.i** - **18%**. The promising target is a convergent expression for the density constant by truncating *primitive ratios*. The Brown-R├Âdl coloring result cited in the question does not itself justify this truncation.
   - Up to interchanging \(b,c\), all triples have the form \(d uv,d u(u+v),d v(u+v)\) with \((u,v)=1\), by reducing the ratio \(b/c\). Discard \([1,\epsilon N]\); now \(u,v\) are comparable, with constants depending on \(\epsilon\).
   - With \(u,v\le K\), split integers by their part supported on primes \(>2K\). Each forbidden triple stays in one component. The finite component optima on smooth numbers give a limit by averaging over the rough parts, whose density for fixed \(K\) is elementary.
   - For a dyadic scale \(u,v\asymp U\), discard atypical integers having more than \((1+\eta)\log\log U\) prime factors up to \(U\), counted with multiplicity. Seek a uniform normal-order estimate for this deletion over all large \(U\).
   - **Key unproved estimate:** weight the remaining triple count by \(z^{3\Omega_{\le U}(d)+2\Omega_{\le U}(uv(u+v))}\), \(z=2/3\), compensating by \(z^{-3(1+\eta)\log\log U}\). A sieve for the three forms \(u,v,u+v\), plus the separate mean over \(d\), should give a summable saving over scales. Both the short-\(d\) range and uniform deletion must be justified to turn the truncated constants into an answer.

## Task
Resolve the target statement completely: give a rigorous proof or a rigorous disproof of it as posed.
You cannot run code or search the internet; this is one long session of pure mathematics. Use it fully.
If the Lean statement differs from the informal problem (mis-formalization, vacuous or trivial truth or falsity),
say so explicitly and treat the intended problem as well.
Do not claim more than you can prove: a false "solved" is worse than an honest partial result.

Output format (exactly):
VERDICT: SOLVED | PARTIAL | NO PROGRESS | STATEMENT ISSUE
CONFIDENCE: <0-100>   (your probability that the complete argument below is correct)
ANSWER: <one sentence: what is true>
Then the complete argument, every step checkable by a careful reader, with any gap flagged.
Then a section "Lean plan": the chain of lemmas in an order suitable for formalization in Lean 4 with Mathlib.
