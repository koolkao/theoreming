# Theoreming

Theoreming: reusable Lean 4 results gathered from our formalization projects.

Each component was first written as part of a larger proof; it is collected here unchanged
except for namespaces (and one new corollary, noted below).

Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only (`scripts/Axioms.lean`). No `sorry`.

```text
lake exe cache get
lake build
lake env lean scripts/Axioms.lean   # prints the axioms of the main results
```

To use it in another Lake project on the same Mathlib:

```toml
[[require]]
name = "theoreming"
git = "https://github.com/koolkao/theoreming"
rev = "v0.1.0"
```

Then `import Theoreming` (or a single module, e.g. `import Theoreming.Combinatorics.Menger`).
The project must use the same Lean and Mathlib versions. Reservoir (reservoir.lean-lang.org)
lists the package automatically once the repository has two GitHub stars.

## Components

| Module | Main declarations | What it proves | Origin |
| --- | --- | --- | --- |
| `ListColouring.Coefficient` | `coeff_eq_sum` | the coefficient of `∏ x_v^(k-1)` in a polynomial of degree `≤ |V|(k-1)` as a sum over a grid `∏ B_v` (an equal-size case of Schauz's formula, doi:10.37236/734) | [tao-circular-arc-lean](https://github.com/koolkao/tao-circular-arc-lean), doi:10.5281/zenodo.24628619 |
| `ListColouring.GraphPolynomial` | `exists_eval_ne_zero`, `isKChoosable_of_cover` | the graph-polynomial argument: a clique-like cover `Q v` of size `k` with a `k`-colouring injective on each `Q v` gives `k`-choosability (Combinatorial Nullstellensatz). `isKChoosable_of_cover` is new here | same |
| `Combinatorics.Menger` | `menger`, `menger_trim` | Menger's theorem, vertex form, set-to-set, finite simple graphs (Göring's proof, doi:10.1016/S0012-365X(00)00088-1) | Left to Solve PR [#7971](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7971) (Bondy's conjecture) |
| `Combinatorics.GreedyVectors` | `weber` | for any set function, the anticore lies in the rational convex hull of the greedy (marginal) vectors (Weber 1988, doi:10.1017/CBO9780511528446.008); constructive proof | [gillibert-fair-traversal-abelian](https://github.com/koolkao/gillibert-fair-traversal-abelian), doi:10.5281/zenodo.24605477 |
| `Combinatorics.CayleyHamiltonianCover` | `assemble`, `sum_count_edgesL` | paths in Cayley graphs as step lists; translation counting; a convex combination of Hamiltonian step lists with constant paired counts gives a family of Hamiltonian paths covering every edge equally often | same |
| `Probability.LittlewoodOfford` | `lo_interval`, `choose_half_sq` | Erdős's Littlewood–Offord bound via Sperner (doi:10.1090/S0002-9904-1945-08454-7) | Left to Solve PR [#8980](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8980) (Erdős 522) |
| `Probability.SignSums` | `hoeffding`, `hoeffding_abs`, `avg_schwartz` | Hoeffding's inequality for Rademacher sums by counting; the smoothed small-ball identity `E ψ(∑ b_i c_i) = ∫ 𝓕ψ(ξ) ∏ cos(2πξc_i) dξ` for Schwartz `ψ` | Left to Solve PR [#7746](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7746) (Erdős 525, Kashin) |
| `NumberTheory.DFTInjective` | `eq_zero_of_dft_cop` | DFT injectivity relative to a set `T` of primes exactly dividing `N`: vanishing off `T`-units plus vanishing Fourier coefficients at `T`-unit frequencies gives zero | [mo503314-two-primes](https://github.com/koolkao/mo503314-two-primes), doi:10.5281/zenodo.24613777 |
| `NumberTheory.GeneralizedCRT` | `exists_common_exponent`, `eq_of_cast_prime_eq` | CRT for pairwise compatible congruences with arbitrary moduli; equality in `ZMod N` (squarefree) from equality modulo each prime | same |
| `Matrix.MonomialCharpoly` | `charpoly_eq`, `charpoly_unit_case` | characteristic polynomials of products `A^a B^b` of diagonal and shift-monomial matrices (metacyclic monomial representations): equal multisets of exponents give equal characteristic polynomials | [cl-q53-isospectral-space-forms](https://github.com/koolkao/cl-q53-isospectral-space-forms), doi:10.5281/zenodo.24622335 |

Source commits: tao-circular-arc-lean `9caa3a4`, gillibert-fair-traversal-abelian `07c7251`,
mo503314-two-primes `af17d8e`, cl-q53-isospectral-space-forms `6006092` (Lean files identical to
`c98ec6f`); the three Left to Solve proofs as merged (all authored by `koolkao`).

## Provenance, licence, AI use

All code is our own, except the definition `IsKChoosable`, adapted from
google-deepmind/formal-conjectures (Apache-2.0; see `NOTICE`). The mathematics of each component
is credited in its module docstring. The Lean code was written by Claude Code agents (Anthropic's
Claude Opus 5.5) directed by Ming-Chih Kao, who is responsible for it. Licence: Apache-2.0
(`LICENSE`, `NOTICE`).

Cite: `CITATION.cff`. Zenodo: doi:10.5281/zenodo.24632672 (all versions); v0.1.0 is doi:10.5281/zenodo.24632673.
