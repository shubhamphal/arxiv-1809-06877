# Positive-Characteristic Counterexamples to Eventual Linearity of Projective Dimension for Symmetric Ideal Chains

Universe-polymorphic Lean 4 formalization and companion paper disproving Conjecture 1.3 of Dinh Van
Le, Uwe Nagel, Hop D. Nguyen, and Tim Römer, *Codimension and projective dimension up to symmetry*,
Math. Nachr. **293** (2020), no. 2, 346–362 ([arXiv:1809.06877](https://arxiv.org/abs/1809.06877)),
and Conjecture 1.1(i) of Dinh Van Le and Hop D. Nguyen, *On regularity and projective dimension of
invariant chains of monomial ideals*, Michigan Math. J. **76** (2026), no. 1, 25–46
([arXiv:2206.15141](https://arxiv.org/abs/2206.15141)).

For every field $K$, every $c \ge 2$, and every $n \ge 1$, writing $x_a = x_{0, a}$ and
$y_a = x_{1, a}$ in $R_{c, n} = K[x_{k, j} : 0 \le k < c,\ 0 \le j < n]$, the homogeneous quadratic
binomial ideal chain

$$I_n = \langle x_a x_b,\ y_a x_a,\ y_b(x_a - x_d) \ (b \ne a,\ b \ne d) \rangle \subsetneq R_{c, n}$$

is $\mathrm{Sym}$-invariant and $\mathrm{Inc}^i$-invariant for every $i \ge 0$, stabilizes at index
$3$ under $\mathrm{Sym}$ and $\mathrm{Inc}$ (and at index $i + 3$ under $\mathrm{Inc}^i$), and over
every field $K$ of prime characteristic $p \ge 2$ satisfies

$$\mathrm{pd}_{R_{c, n}}(R_{c, n} / I_n) = \begin{cases} 2n & \text{if } p \mid (n - 1), \\ 2n - 1 & \text{if } p \nmid (n - 1). \end{cases}$$

Thus $n \mapsto \mathrm{pd}_{R_{c, n}}(R_{c, n} / I_n)$ oscillates quasi-linearly with minimal
period $p$ and is never eventually linear. (The conjecture over fields of characteristic zero for
all $c \ge 1$, and for $c = 1$ in positive characteristic, remains open; see Section 4.1 of the
paper.)

## Contents

- `Arxiv180906877.lean` — standalone self-contained proof (2,155 lines, 13 Mathlib imports,
  no `sorry`, `decide`, `native_decide`, or custom axioms).
- `Challenge.lean` — target definitions and theorem specifications for kernel-level verification.
- `Solution.lean` — entry point re-exporting `Arxiv180906877`.
- `comparator.json` — configuration for `comparator` verification across all eight exported theorems
  using only `propext`, `Quot.sound`, and `Classical.choice`.
- `paper/arxiv_1809_06877.tex`, `paper/arxiv_1809_06877.pdf` — companion mathematical paper.
- `formalization.yaml` — machine-readable formalization metadata.

## Public Declarations

All public declarations live in namespace `Arxiv180906877` and are universe-polymorphic:

| Declaration | Paper | Role |
| :--- | :--- | :--- |
| `ChainRing`, `IsSymInvariant`, `IsIncInvariant`, `StabilizesInc`, `StabilizesSym` | Section 1.1 | Polynomial rings $R_{c, n}$ and $\mathrm{Sym}$ / $\mathrm{Inc}^i$ invariance and stabilization |
| `counterexampleChain` | Definition 1.2 | Homogeneous quadratic binomial ideal chain $(I_n)_{n \ge 0}$ |
| `isSymInvariant_counterexampleChain`, `isIncInvariant_counterexampleChain` | Proposition 1.3(1) | $\mathrm{Sym}$-invariance and $\mathrm{Inc}^i$-invariance for every $i \ge 0$ |
| `stabilizesInc_counterexampleChain`, `stabilizesSym_counterexampleChain` | Proposition 1.3(2) | Stabilization at index $i + 3$ under $\mathrm{Inc}^i$ and at index $3$ under $\mathrm{Sym}$ |
| `proper_counterexampleChain` | Proposition 1.3(3) | Properness $I_n \ne R_{c, n}$ for all $c, n$ |
| `projectiveDimension_counterexampleChain` | Theorem 1.4 | Exact period-$p$ formula for $\mathrm{pd}_{R_{c, n}}(R_{c, n} / I_n)$ for all $p$, $c \ge 2$, $n \ge 1$ |
| `not_eventuallyLinear_counterexampleChain` | Corollary 1.5 | Failure of eventual linearity over every field of prime characteristic $p$ and every $c \ge 2$ |
| `not_arxiv_1809_06877` | Corollary 1.5 | Universe-polymorphic disproof of Conjecture 1.3 of arXiv:1809.06877 |

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Mathlib `v4.35.0-rc2`:

```bash
lake exe cache get
lake build
```

## Authors and License

Shubham Milind Phal and Gemini (Google DeepMind). Licensed under Apache-2.0 (`LICENSE`).
