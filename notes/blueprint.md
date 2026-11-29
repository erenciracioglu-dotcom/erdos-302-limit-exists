# Erdős Problem 302 — blueprint: the limit of f(N)/N exists

Status (29 November 2026): the Lean proof is complete; section 10 describes it as built. Sections 0-9 are the
plan as it was written before the Lean work (by Claude Fable 5.2) and are kept for the record; where they differ
from section 10, section 10 is right. Source of the argument: GPT-6.2 Astra, `notes/astra_answer.md`. This file
restates that answer in a form chosen for Lean (explicit checkpoints, no infinite Euler products) and records the
audit.

Earlier work: when this plan was written we did not know D. Khanukov's manuscript *A limiting density for the
distinct-variable Erdős Problem 302* (17 September 2026), which proves the same theorem along a similar plan and
has priority. See `README.md`.

## 0. Statement

f(N) = largest size of A ⊆ {1..N} with no distinct a, b, c ∈ A, 1/a = 1/b + 1/c.

**Theorem.** lim_{N→∞} f(N)/N exists.

Lean target (definitions of formal-conjectures, `FormalConjectures/ErdosProblems/302.lean`):

```lean
theorem erdos_302.variants.limit_exists (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 c)
```

The value of the limit is not determined (known: 5/8 ≤ c ≤ 0.8462 with Lean proofs; preprints claim more).
The proof shows c = inf_K c_K, where c_K is the limit for the problem restricted to the finitely many "patterns"
(u, v) with v < K; so every finite-pattern upper bound method converges to the truth.

## 1. Parameters (fixed once)

z = 2/3 (weight), η = 1/100 (tolerance), exponents α = 3/8, β = 2/3 (α + β = 25/24 > 1).
Scales: j ≥ 1 means v ∈ [2^j, 2^{j+1}). Groups: m ≥ 0 means j ∈ [2^m, 2^{m+1}).
Checkpoints X_m = 2^(2^(m+1)), thresholds τ_m = (1+η)·m·log 2.
Numerical facts used: log(3/2) ≤ 5/12 (from exp(5/12) ≥ 1 + 5/12 + (5/12)²/2 + (5/12)³/6 > 3/2), hence
κ := 3(1+η)·log(3/2) ≤ 1.2625;  3(1 − z²) = 5/3;  1 − z³ = 19/27;
5/3 − κ ≥ 0.404 > α + γ and 19/27 > β + γ with γ = 1/100.
λ := (1+η)·log(1+η) − η > 0 (from exp(y) < 1/(1−y), y = η/(1+η)).

## 2. Part A — triples

Trip a b c  :⟺ ∃ d u v, 0 < d, 0 < u, u < v, gcd(u,v) = 1, a = d·u·v, b = d·u·(u+v), c = d·v·(u+v).
TripLt K a b c :⟺ the same with v < K.
FreeAll A / FreeLt K A: no triple with a, b, c ∈ A.

* A1 (parametrization). For positive a, b, c with b < c: 1/a = 1/b + 1/c (in ℚ) ⟺ Trip a b c.
  (⇒) g = gcd(b,c), b = g·u, c = g·v; a·(u+v) = g·u·v; gcd(u+v, u·v) = 1, so (u+v) | g.  (⇐) computation.
* A2. For A ⊆ Icc 1 N: NoUnitFractionTriple A ⟺ FreeAll A. (If b > c swap b and c.)
* A3. mf P V := sup of |A| over A ⊆ V with P A (finite). f N = mf FreeAll (Icc 1 N) (from IsMaxNoTripleCard).
  g_K N := mf (FreeLt K) (Icc 1 N). Then f N ≤ g_K N ≤ N.
  API: mf monotone in V, attained (P ∅), mf ≤ card.

Checked numerically (parametrization against brute force, N ≤ 120): `notes/check_decomp.py`.

## 3. Part B — the truncated problem has a limit

Fix K ≥ 2, k := 2K. S := k-smooth numbers (`Nat.smoothNumbers k`), "rough" := coprime to every prime < k.
h(m) := mf (FreeLt K) (S ∩ Icc 1 m).

* B1. Every n ≥ 1 is uniquely s·r with s ∈ S, r rough; write sm n, rg n. For y ∈ S: rg(x·y) = rg x.
  In a TripLt K triple u, v, u+v < 2K are k-smooth, so rg a = rg b = rg c = rg d.
* B2 (decomposition). g_K(N) = Σ_{r rough, r ≤ N} h(⌊N/r⌋).
  (≤) split an optimal A by rg; (A ∩ class r)/r is FreeLt K inside S ∩ [1, N/r].
  (≥) union over r of r·(optimal set for N/r); a triple inside the union has one rough part r, divide by r (r | d).
  Checked numerically for K = 4, N ≤ 120.
* B3. h(m) ≤ #(S ∩ [1,m]) ≤ 2^{π(k)}·√m  (`Nat.smoothNumbersUpTo_card_le`).
* B4. For a < b: #{r ∈ (a, b] rough} = ρ·(b − a) ± Q, Q = primorial of primes < k, ρ = φ(Q)/Q
  (`Nat.filter_coprime_Ico_eq_totient`, `Nat.Ico_filter_coprime_le`).
* B5. For every ε > 0 there are a real A and N₀ with |g_K(N)/N − A| ≤ ε for N ≥ N₀.
  Proof: fix T. Terms with ⌊N/r⌋ ≥ T (i.e. r ≤ N/T): Σ ≤ Σ_{r ≤ N/T} C√(N/r) ≤ 2C·N/√T.
  Terms with ⌊N/r⌋ = m < T: h(m)·#{r rough: N/(m+1) < r ≤ N/m} = h(m)·(ρN/(m(m+1)) ± (Q+2)).
  So |g_K(N)/N − ρ Σ_{m<T} h(m)/(m(m+1))| ≤ 2C/√T + T²(Q+2)/N. Take T with 2C/√T ≤ ε/2, then N large.
  (No infinite series, no summation by parts.)

## 4. Part C — Mertens' second theorem with O(1) error (not in Mathlib v4.36)

P(n) := Σ_{p ≤ n} 1/p.  Goal: ∃ C, ∀ n ≥ 2, |P(n) − log log n| ≤ C.

* C1. Σ_{p ≤ n} (log p)/p ≤ log n + log 4.
  n·Σ (log p)/p − θ(n) ≤ Σ ⌊n/p⌋ log p ≤ log n! ≤ n log n; θ(n) ≤ n log 4 (`Chebyshev.theta_le_log4_mul_x`).
* C2. Σ_{p ≤ n} (log p)/(p−1) ≥ log n − 1.
  log n! = Σ v_p(n!) log p, v_p(n!) ≤ n/(p−1) (Legendre, `Nat.factorization_factorial`), n! ≥ (n/e)^n
  (`Real.pow_div_factorial_le_exp`).
* C3 (discrete Abel summation, weights 1/log k; `Finset.sum_range_by_parts`).
  If S(k) := Σ_{i ≤ k} a_i ≤ log k + C then Σ_{k=2}^{n} a_k/log k ≤ log log n + C';
  if S(k) ≥ log k − C then Σ_{k=2}^{n} a_k/log k ≥ log log n − C'.
  Telescoping inequalities, with a = log k, b = log(k+1), c = log(k+2):
  1 − a/b ≤ log(b/a) = log log(k+1) − log log k;   1 − a/b ≥ (c−b)/b ≥ log(c/b) = log log(k+2) − log log(k+1).
* C4. P(n) ≤ log log n + C₊ (C1 + C3);  Σ_{p ≤ n} 1/(p−1) ≥ log log n − C (C2 + C3) and
  Σ 1/(p(p−1)) ≤ 1, so P(n) ≥ log log n − C₋.

## 5. Part D — good integers

Ω_X(n) := Σ_{p ≤ X} v_p(n) (with multiplicity; completely additive on positive integers; monotone in X).
ω_Z(n) := #{p ≤ Z : p | n} ≤ Ω_Z(n).
Good_M(n) :⟺ ∀ m ≥ M, Ω_{X_m}(n) ≤ τ_m.

* D1 (moment). For 1 ≤ t < 2 and any finite set 𝒬 of primes: Σ_{n=1}^{N} t^{Ω_𝒬(n)} ≤ N·Π_{p∈𝒬} (1 + (t−1)/(p−t)).
  Induction on 𝒬: t^{v_p(n)} = 1 + (t−1) Σ_{k=1}^{v_p(n)} t^{k−1}, and Σ_{n ≤ N, p^k | n} t^{Ω_𝒬(n)} = G_𝒬(⌊N/p^k⌋)
  for p ∉ 𝒬. Holds for all N (no error terms) — this is why uniformity in N is free.
* D2. Π_{p ≤ X} (1 + (t−1)/(p−t)) ≤ C_t (log X)^{t−1}, X ≥ 2 (C4; Σ_p 1/(p−t) ≤ P(X) + 5 for t ≤ 1.01).
* D3. #{n ≤ N : ¬Good_M n} ≤ ε₁(M)·N with ε₁(M) = C·2^{−λM}/(1 − 2^{−λ}) → 0.
  Markov with t = 1+η: #{n ≤ N: Ω_{X_m}(n) > τ_m} ≤ N·t^{−τ_m}·C_t (2^{m+1} log 2)^{η} ≤ C N 2^{−λm}.
  Only m ≤ 2N matter for n ≤ N (Ω ≤ log₂ n).
* D4. If Good_M n, m ≥ M and 2^m ≤ j < 2^{m+1}, then Ω_{2^j}(n) ≤ τ_m ≤ (1+η) log j.

## 6. Part E — a weighted Brun sieve

* E1 (Bonferroni with weights). s finite, 0 ≤ x_i ≤ 1, e_k := Σ_{T ⊆ s, |T| = k} Π_{i∈T} x_i,
  A_n := Σ_{k<n} (−1)^k e_k, Π := Π_{i∈s} (1 − x_i). Then: n odd ⇒ Π ≤ A_n ≤ Π + e_n; n even ⇒ Π − e_n ≤ A_n ≤ Π.
  Induction on s: e_k(s ∪ {a}) = e_k(s) + x_a e_{k−1}(s), A_{n+1}(s ∪ {a}) = A_{n+1}(s) − x_a A_n(s); all n at once.
* E2 (abstract sieve). Ω finite, 𝒫 finite set of primes, events D_p ⊆ Ω, 0 ≤ w ≤ 1, 0 ≤ ν_p ≤ 1, n odd, and
  | #⋂_{p∈T} D_p − V·Π_{p∈T} ν_p | ≤ R for all T ⊆ 𝒫 with |T| < n. Then
  Σ_{ω∈Ω} (1−w)^{#{p∈𝒫: ω∈D_p}} ≤ V·(Π_{p∈𝒫}(1 − wν_p) + e_n(wν)) + R·#{T ⊆ 𝒫: |T| < n}.
* E3 (tail). e_n(y) ≤ Λ^n/n! with Λ = Σ y_i (induction on s), and Λ^n/n! ≤ e^{−n} when n ≥ e²Λ.
* E4 (1D). Ω = [1,D], D_p = {d : p | d}, V = D, ν_p = 1/p, R = 1 (#{d ≤ D: q | d} = ⌊D/q⌋).
* E5 (2D). Ω = [1,Y]², D_p = {(u,v): p | u·v·(u+v)}, V = Y², ν_p = (3p−2)/p², R = 2QY + Q², Q = Z^{n−1}.
  - period count: for a q-periodic predicate in both variables, the count on [1,Y]² lies between
    ⌊Y/q⌋²·|S| and (⌊Y/q⌋+1)²·|S|, |S| = count on [0,q)²;
  - |S_T| = Π_{p∈T} (3p−2) for q = ΠT: CRT bijection [0,pn)² ≅ [0,p)² × [0,n)² and induction on T;
  - single prime: on [0,p)²: u = 0 (p pairs), v = 0 ≠ u (p−1), u+v = p (p−1).
* E6 (products). Π_{p≤Z} (1 − w/p) ≤ C (log Z)^{−w};  Π_{p≤Z} (1 − wν_p) ≤ C (log Z)^{−3w};
  Σ_{p≤Z} ν_p ≤ 3 log log Z + C  (all from C4).
* E7 (packaged, by choosing Z = 2^i, n−1 = 2⌈log₂(s+1)⌉², i = ⌊s/(4(n−1))⌋ at scale s, small s trivial):
  for every γ > 0 there is C with, for all s ≥ 1 and all D, Y with D ≥ 2^s, Y ≥ 2^s, and some Z ≤ 2^s:
  (1D)  Σ_{d ≤ D} t^{ω_Z(d)} ≤ C·D·s^{−(1−t)+γ},        (2D)  Σ_{u,v ≤ Y} t^{ω_Z(uv(u+v))} ≤ C·Y²·s^{−3(1−t)+γ}.
  One abstract "parameter choice" lemma serves both.

## 7. Part F — few triples with three good vertices; pruning; conclusion

* F1. Fix M, J := 2^M. For j ≥ J let T_j(N) := #{(d,u,v): d ≥ 1, 1 ≤ u < v, 2^j ≤ v < 2^{j+1},
  d·v·(u+v) ≤ N, and d·u·v, d·u·(u+v), d·v·(u+v) all Good_M}. Then with D = ⌊N/4^j⌋ (T_j = 0 if D = 0),
  s = min(j, ⌊log₂ D⌋):
  T_j(N) ≤ z^{−3(1+η) log j} · Σ_{d ≤ D} (z³)^{ω_{Z₁}(d)} · Σ_{u,v ≤ 2^{j+1}} (z²)^{ω_{Z₂}(uv(u+v))}.
  Reason: Ω is additive, so Σ_{vertices} Ω_{2^j} = 3Ω(d) + 2(Ω(u)+Ω(v)+Ω(u+v)) ≥ 3ω_{Z₁}(d) + 2ω_{Z₂}(uv(u+v)),
  and the left side is ≤ 3(1+η) log j by D4.
* F2. T_j(N) ≤ C·N·j^{−α}·(1+s)^{−β}   (E7 with t = z², z³; κ ≤ 1.2625; D·4^j ≤ N).
* F3. Σ_{j ≥ J} T_j(N) ≤ ε₃(J)·N, ε₃(J) → 0.  (1+s)^{−β} ≤ (1+j)^{−β} + (1+s'_j)^{−β}, s'_j = ⌊log₂⌊N/4^j⌋⌋,
  the s'_j are distinct. First part: tail of Σ j^{−(α+β)}. Second part: Hölder with 1/p = 9/25, 1/q = 16/25
  (αp = βq = 25/24 > 1): ≤ (Σ_{j≥J} j^{−αp})^{1/p}·ζ(βq)^{1/q}. (`Real.inner_le_Lp_mul_Lq`, `Real.summable_nat_rpow_inv`.)
* F4 (pruning). K := 2^J. Take A ⊆ [1,N] optimal for FreeLt K. Remove the non-good elements (≤ ε₁(M)N), then for
  every remaining triple (necessarily v ≥ K, three good vertices) remove its vertex a (≤ Σ_{j≥J} T_j(N) elements).
  The rest is FreeAll. Hence 0 ≤ g_K(N) − f(N) ≤ (ε₁(M) + ε₃(2^M))·N for all N.
* F5 (conclusion). Given ε: choose M with ε₁ + ε₃ ≤ ε, then A and N₀ from B5 for K = 2^(2^M).
  For N ≥ N₀: |f(N)/N − A| ≤ 2ε. So f(N)/N is Cauchy, hence convergent.

## 8. Audit notes (Claude, 29 Nov 2026)

* Exponent bookkeeping re-derived: pair sum 3(1−z²) = 5/3, d sum 1−z³ = 19/27, compensation κ ≤ 1.2625;
  the true large-deviation exponent for "three good vertices" is ≈ 1.174 (optimal z ≈ 0.618), so the margin above 1
  is real but small (≈ 0.09 with the constants above). Dropping the factor for u+v (or treating it by Hölder)
  gives only ≈ 0.90 < 1: the two-dimensional sieve for u·v·(u+v) cannot be avoided.
* Sharp Mertens constants (coefficient 1 of log log) are needed on both sides; Chebyshev-type bounds are not enough.
* The moment bound D1 has no error term, the sieve errors are relative O(2^{-s/2}); everything is uniform in N.
* Changes against Astra's text: checkpoints 2^(2^(m+1)) instead of exp(exp(m+1)); Mertens via Mertens' first theorem and
  discrete Abel summation instead of Rankin's trick; B5 without summation by parts; F3 by Hölder.
* Open at the time of writing: (i) the comments and proof claims on erdosproblems.com/302 (earlier claims?),
  (ii) the Lean proof itself. Both are settled now: the Lean proof exists, and reading the proof claims led to
  Khanukov's manuscript (`README.md`).

## 9. Lean layout (planned), estimated 2500-3000 lines

S302/Basic.lean (A) · S302/MaxFree.lean (mf API) · S302/Rough.lean (B1, B4) · S302/Truncated.lean (B2, B3, B5) ·
S302/Mertens.lean (C) · S302/Omega.lean (D) · S302/Bonferroni.lean (E1-E3) · S302/Sieve1.lean (E4) ·
S302/Sieve2.lean (E5) · S302/SieveBounds.lean (E6, E7) · S302/Triples.lean (F1-F3) · S302/Main.lean (F4, F5).
Mathlib v4.36.0 (same toolchain as the 243 project).


## 10. The Lean proof as built (29 Nov 2026)

This repository (Lean v4.36.0, Mathlib v4.36.0): 14 library modules, 4278 lines, `lake build` clean,
no `sorry`; `#print axioms S302.erdos_302_limit_exists` = [propext, Classical.choice, Quot.sound].

```lean
theorem S302.erdos_302_limit_exists (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ∃ c : ℝ, Filter.Tendsto (fun N : ℕ => (f N : ℝ) / N) Filter.atTop (nhds c)
```

`NoUnitFractionTriple` and `IsMaxNoTripleCard` are character-for-character the definitions of
formal-conjectures `FormalConjectures/ErdosProblems/302.lean` (sha b6c57fd, read 29 Nov 2026). There,
`erdos_302.parts.i` (research open, question value) asks for the value of the limit; the theorem above is its
existence half and does not determine the value.

| Module | Lines | Content |
|---|---|---|
| Basic | 216 | A: triples `Trip`/`TripLt`, `FreeAll`/`FreeLt`, `mf`, `f_eq_mf` |
| Mertens | 359 | C: Mertens' second theorem with O(1) error, both sides |
| Omega | 444 | D: `OmegaLe`, moment bound, `Good`, `bad_count` |
| Bonferroni, Sieve | 251 + 151 | E1-E3: weighted Bonferroni, abstract Brun sieve, tail |
| Periodic | 269 | sums of periodic functions, coprime periods, boxes |
| Sieve1, Sieve2 | 101 + 262 | E4, E5: the two sieves; exact local count `3p - 2` |
| SieveBounds | 745 | E6, E7: `prod_sum_bounds`, parameters `Lg/nn/ii/ZZ`, `sieve1_scale`, `sieve2_scale` |
| Triples | 525 | F1-F3: `TS`, `fiber_bound`, `scale_sum_le`, `triples_count` |
| Prune | 99 | F4: `pruning` |
| Rough | 418 | B1-B2: `sm`, `rg`, `Q`, `mf_biUnion`, `mf_image`, `mf_decomp` |
| Truncated | 354 | B3-B5: `truncated_limit` |
| Main | 84 | F5: Cauchy argument, `erdos_302_limit_exists` |

Deviations from sections 3-7 (all simplifications):

* **E7 parameters.** `L = ⌊log₂ s⌋ + 1`, truncation level `n = 2L² + 1`, `i = ⌊s / (4n)⌋`, `Z = 2^i`. Then
  `Z^n ≤ W := 2^⌊s/4⌋`, `W⁴ ≤ 2^s`, `s ≤ 4W`, so the sieve error terms are `≤ 48 V / s²` in boxes of side `≥ 2^s`
  (`err1_le`, `err2_le`); `log Z ≥ s / (48 L²)` and `L⁶ ≤ C s^γ` (`Real.log_le_rpow_div`) give the main term;
  `e^{-n} ≤ 1/s²`; the tail condition `e² Λ ≤ n` holds once `L ≥ 12 + 4|C₁|`. Small `s`: trivial bound.
  One lemma `scale_bound (κ w γ C₁)` serves both sieves (κ = 1 and κ = 3).
* **F1.** The number of triples in the fibre `⌊log₂ v⌋ = j` is bounded with `D = ⌊N/4^j⌋`, `Y = 2^{j+1}`,
  `s_j = min(j, λ - 2j)`, `λ = ⌊log₂ N⌋` (so `2^{s_j} ≤ D`), weights `(8/27)^{ω_{Z(s_j)}(d)} (4/9)^{ω_{Z(j)}(uv(u+v))}`
  and the factor `exp(3.03 log j · log(3/2)) = j^{3.03 log 1.5}`; `log(3/2) ≤ 5/12` from `1 + x + x²/2 ≤ e^x`.
* **F3 without Hölder.** `j^{-3/8} = j^{-1/48} · j^{-17/48} ≤ J^{-1/48} · 2 (1+s_j)^{-17/48}` because `1 + s_j ≤ 2j`, and
  `17/48 + 2/3 = 49/48 > 1`; `(1+s_j)^{-49/48} ≤ (1+j)^{-49/48} + (1+λ-2j)^{-49/48}`; both `j ↦ 1+j` and
  `j ↦ 1+λ-2j` are injective on `j ≤ λ/2`, so each sum is `≤ ζ(49/48)`. Result: `#TS(M, N) ≤ C · (2^M)^{-1/48} · N`.
* **B5 with an actual limit.** `h(m) = mf (FreeLt K) (smooth ∩ [1, m])`, increments `H(n) = h(n) - h(n-1)`;
  `g(N) = Σ_{n ≤ N} H(n) · #{r ≤ N/n rough}` by exchanging the two sums (`Finset.sum_comm'`); the rough count is
  `ρ x ± φ` by periodicity; `h(N) ≤ 2^{π(k)} √N`; hence `g(N)/N = ρ · P(N) + O(1/√N)` with
  `P(N) = Σ_{n ≤ N} H(n)/n` monotone and bounded (`tendsto_atTop_ciSup`). No `ε`-`A` statement, no partial summation.
* **B2.** One general lemma `mf_biUnion` (classes labelled by a function `c`, "locality" hypothesis) and `mf_image`.
