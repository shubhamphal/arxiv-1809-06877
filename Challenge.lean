module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Challenge Declarations for arXiv:1809.06877

Target definitions and theorem signatures for the disproof of Conjecture 1.3 of Le, Nagel, Nguyen,
and Roemer (*Math. Nachr.* **293** (2020), no. 2, 346-362, `arXiv:1809.06877`) and Conjecture
1.1(i) of Le and Nguyen (*Michigan Math. J.* **76** (2026), no. 1, 25-46, `arXiv:2206.15141`) on
eventual linearity of projective dimension along `Inc^i`- and `Sym`-invariant chains of
homogeneous polynomial ideals.
-/

universe u

namespace Arxiv180906877

@[expose] public section

/-- The `c x n` polynomial ring `K[x_{k, j} : 0 <= k < c, 0 <= j < n]`. -/
abbrev ChainRing (K : Type*) [Field K] (c n : ℕ) := MvPolynomial (Fin c × Fin n) K

/-- Invariance of an ideal chain under all injective column renamings (`Sym`-invariance). -/
def IsSymInvariant {K : Type*} [Field K] {c : ℕ}
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (f : Fin m → Fin n), Function.Injective f →
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin m => (j.1, f j.2)) :
          ChainRing K c m →ₐ[K] ChainRing K c n).toRingHom (I m) ≤ I n

/-- Invariance of an ideal chain under strictly increasing column renamings fixing the first `i`
columns (`Inc^i`-invariance, Le-Nagel-Nguyen-Roemer 2020). -/
def IsIncInvariant {K : Type*} [Field K] {c : ℕ} (i : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (f : Fin m → Fin n), StrictMono f →
      (∀ j : Fin m, j.val < i → (f j).val = j.val) →
        Ideal.map
          (MvPolynomial.rename (fun j : Fin c × Fin m => (j.1, f j.2)) :
            ChainRing K c m →ₐ[K] ChainRing K c n).toRingHom (I m) ≤ I n

/-- Stabilization (finite generation up to symmetry) of an ideal chain under `Inc^i` at `r`. -/
def StabilizesInc {K : Type*} [Field K] {c : ℕ} (i r : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ n : ℕ, r ≤ n →
    I n = ⨆ (f : {g : Fin r → Fin n //
        StrictMono g ∧ ∀ j : Fin r, j.val < i → (g j).val = j.val}),
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin r => (j.1, f.1 j.2)) :
          ChainRing K c r →ₐ[K] ChainRing K c n).toRingHom (I r)

/-- Stabilization (finite generation up to symmetry) of an ideal chain under `Sym` at index `r`. -/
def StabilizesSym {K : Type*} [Field K] {c : ℕ} (r : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ n : ℕ, r ≤ n →
    I n = ⨆ (f : {g : Fin r → Fin n // Function.Injective g}),
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin r => (j.1, f.1 j.2)) :
          ChainRing K c r →ₐ[K] ChainRing K c n).toRingHom (I r)

/-- The homogeneous quadratic binomial ideal chain
`I_n = < x_a x_b, y_a x_a, y_b (x_a - x_d) (b != a, b != d) >` in `ChainRing K c n`, where
`x_a = X_{(0, a)}` and `y_a = X_{(1, a)}` for `c >= 2` (and `I_n = bot` for `c < 2`). -/
noncomputable def counterexampleChain (K : Type*) [Field K] (c n : ℕ) :
    Ideal (ChainRing K c n) :=
  Ideal.span
    {g | ∃ r₀ r₁ : Fin c, r₀.val = 0 ∧ r₁.val = 1 ∧
      ((∃ a b : Fin n, g = MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, b)) ∨
       (∃ a : Fin n, g = MvPolynomial.X (r₁, a) * MvPolynomial.X (r₀, a)) ∨
       (∃ b a d : Fin n, b ≠ a ∧ b ≠ d ∧
         g = MvPolynomial.X (r₁, b) * (MvPolynomial.X (r₀, a) - MvPolynomial.X (r₀, d))))}

/-- `counterexampleChain K c` is `Sym`-invariant (invariant under all injective column maps). -/
theorem isSymInvariant_counterexampleChain (K : Type*) [Field K] (c : ℕ) :
    IsSymInvariant (counterexampleChain K c) :=
  sorry

/-- `counterexampleChain K c` is `Inc^i`-invariant for every shift parameter `i : ℕ`. -/
theorem isIncInvariant_counterexampleChain (K : Type*) [Field K] (c i : ℕ) :
    IsIncInvariant i (counterexampleChain K c) :=
  sorry

/-- `counterexampleChain K c` is finitely generated up to `Inc^i`-symmetry, stabilizing at index
`i + 3` for every `i : ℕ` (and in particular at index `3` for `Inc = Inc^0`). -/
theorem stabilizesInc_counterexampleChain (K : Type*) [Field K] (c i : ℕ) :
    StabilizesInc i (i + 3) (counterexampleChain K c) :=
  sorry

/-- `counterexampleChain K c` stabilizes under the full symmetric monoid `Sym` at index `3`. -/
theorem stabilizesSym_counterexampleChain (K : Type*) [Field K] (c : ℕ) :
    StabilizesSym 3 (counterexampleChain K c) :=
  sorry

/-- Every ideal `counterexampleChain K c n` is proper (`I_n ≠ ⊤`). -/
theorem proper_counterexampleChain (K : Type*) [Field K] (c n : ℕ) :
    counterexampleChain K c n ≠ ⊤ :=
  sorry

/-- Exact period-`p` quasi-linear projective dimension of `counterexampleChain K c n`. -/
theorem projectiveDimension_counterexampleChain (K : Type u) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    CategoryTheory.projectiveDimension
      (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ counterexampleChain K c n)) =
        (((if p ∣ n - 1 then 2 * n else 2 * n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  sorry

/-- Over every field `K` of every prime characteristic `p` and for every `c >= 2`, the projective
dimension along `counterexampleChain K c` is not eventually linear. -/
theorem not_eventuallyLinear_counterexampleChain (K : Type u) [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {c : ℕ} (hc : 2 ≤ c) :
    ¬ ∃ (a b : ℤ) (N : ℕ), 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∃ d : ℕ,
        CategoryTheory.projectiveDimension
          (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ counterexampleChain K c n)) =
            ((d : ℕ∞) : WithBot ℕ∞) ∧
        (d : ℤ) = a * (n : ℤ) + b :=
  sorry

/-- Disproof of Conjecture 1.3 of Le, Nagel, Nguyen, and Roemer (2020) and Conjecture 1.1(i) of
Le and Nguyen (2026). -/
theorem not_arxiv_1809_06877 :
    ¬ (∀ (K : Type u) [Field K] (c i : ℕ), 0 < c →
        ∀ I : (n : ℕ) → Ideal (ChainRing K c n),
          IsIncInvariant i I → (∀ n : ℕ, 0 < n → I n ≠ ⊤) →
            ∃ (a b : ℤ) (N : ℕ), 0 < N ∧
              ∀ n : ℕ, N ≤ n → ∃ d : ℕ,
                CategoryTheory.projectiveDimension
                  (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ I n)) =
                    ((d : ℕ∞) : WithBot ℕ∞) ∧
                (d : ℤ) = a * (n : ℤ) + b) :=
  sorry

end

end Arxiv180906877
