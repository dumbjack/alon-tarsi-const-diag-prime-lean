# Zappa's Extension of the Alon–Tarsi Conjecture for Prime Orders

Lean 4 formalization of `EvenOddLatinSquares.alon_tarsi.variants.const_diag_prime` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/EvenOddLatinSquares.lean).

## Theorem

For every prime $p$, the number of even Latin squares of order $p$ with a constant main diagonal differs from the number of odd Latin squares of order $p$ with a constant main diagonal (Drisko 1998; Zappa 1997):

```lean
theorem EvenOddLatinSquares.alon_tarsi.variants.const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1}
```

## Proof Overview

- **$p = 2$**: Both constant-diagonal Latin squares of order $2$ are even, so the even count is positive while the odd count is $0$.
- **Odd prime $p$**:
  1. Permuting symbols by a transposition $\mathrm{swap}(c, 0)$ preserves the sign of a Latin square, reducing the constant-diagonal counts to $p$ times the unipotent ($L_{i,i} = 0$) counts of each sign.
  2. Simultaneous cyclic shift $(i, j) \mapsto (i + k, j + k)$ defines a sign-preserving action of the $p$-group $\mathbb{Z}/p\mathbb{Z}$ on unipotent Latin squares of each sign.
  3. By the $p$-group fixed-point congruence, the even and odd unipotent counts are congruent modulo $p$ to their respective fixed-point counts.
  4. The fixed points are precisely the $(p - 1)!$ circulant unipotent squares $L_f(i, j) = f(j - i)$ ($f \in S_p$, $f(0) = 0$), all of which have the same sign $\mathrm{sgn}(i \mapsto -i)$. Since $p \nmid (p - 1)!$, the even and odd counts cannot coincide.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only (`Solution.lean` has 0 `sorry` and 0 warnings)

## References

- A. A. Drisko (1998), *Proof of the Alon–Tarsi conjecture for $n = 2^r p$*, Electron. J. Combin. 5, R28.
- P. Zappa (1997), *The Cayley determinant of the determinant tensor and the Alon–Tarsi conjecture*, [Adv. in Appl. Math. 19, 31–44](https://doi.org/10.1006/aama.1996.0522).
- D. S. Stones, I. M. Wanless (2012), *How not to prove the Alon–Tarsi conjecture*, [Nagoya Math. J. 205, 1–24](https://doi.org/10.1215/00277630-1543769).

## Author

洪浩淼 (Hong Haomiao)

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
