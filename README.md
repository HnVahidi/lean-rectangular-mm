# Rectangular matrix multiplication in Lean

A Lean 4 formalization of **[Rectangular Matrix Multiplication in the Low-Bandwidth Model](https://arxiv.org/abs/2606.04652)** by Chetan Gupta, Jukka Suomela, and Hossein Vahidi.

[Paper PDF](paper/paper.pdf) · [arXiv (earlier preprint)](https://arxiv.org/abs/2606.04652)

For multiplying an $n \times d$ matrix by a $d \times n$ matrix, the upper and lower bounds match at $\Theta(d\sqrt n)$ when $d \le \sqrt n$, under the paper’s polynomial-alphabet assumptions.

## Abstract

We study rectangular matrix multiplication in the low-bandwidth model of distributed computing. There are $n$ computers; initially the input matrices are distributed evenly between computers, and in each communication round every computer can send and receive at most one $O(\log n)$-bit message. Eventually each computer must output its designated part of the product matrix.

While prior work has focused primarily on square $n \times n$ multiplication under various sparsity assumptions, we study *rectangular* instances with no sparsity assumption. We denote by $\langle a,b,c\rangle$ the task of multiplying an $a\times b$ matrix by a $b\times c$ matrix in this model. We concentrate on two natural aspect ratios, $\langle n,d,n\rangle$ and $\langle d,n,d\rangle$, for $d \le n$, and we study how the round complexity depends on $n$ and $d$.

When $d \to n$, both $\langle n,d,n\rangle$ and $\langle d,n,d\rangle$ approach $\langle n,n,n\rangle$, which is the usual task of multiplying square matrices. If we consider multiplication over semirings, the current best upper bound in that case is $O(n^{4/3})$ rounds, and there is a trivial unconditional lower bound of $\Omega(n)$.

We show that for $\langle d,n,d\rangle$, we can achieve the complexity of $\tilde O(d^{4/3})$, which seems like a natural generalization of the upper bound $\tilde O(n^{4/3})$ when $d=n$. However, the case of $\langle n,d,n\rangle$ is fundamentally different, and also exhibits a phase transition. We show that for $d \le \sqrt{n}$, the complexity of $\langle n,d,n\rangle$ is $\Theta(d \sqrt{n})$; we have matching upper and lower bounds. However, the behavior is genuinely different in the region $d \ge \sqrt{n}$, where the upper bound is $O(d^{2/3} n^{2/3})$.

## Read the proofs

- [Paper results and their Lean statements](docs/coverage.md).
- [Challenge.lean](Challenge.lean): selected statements and model definitions.
- [RectangularMM/](RectangularMM/): supporting proofs, imported by [Solution.lean](Solution.lean).

## Build and verify

With [Elan](https://github.com/leanprover/elan) and Python 3 installed, run from the repository root on Linux or WSL:

```sh
python3 scripts/cache_mathlib.py
lake build
```

The project pins its Lean version and dependencies. See the [verification guide](docs/verification.md) for the axiom audit and independent proof checks.

## Citation and licence

Cite the paper for the mathematical results and the [archived release](https://doi.org/10.5281/zenodo.24771112) for this version of the formalization. The [all-versions DOI](https://doi.org/10.5281/zenodo.24771111) links to the latest archive. Citation metadata is provided in [CITATION.cff](CITATION.cff).

Code and project documentation outside `paper/` use [Apache-2.0](LICENSE), subject to the [third-party notices](docs/THIRD_PARTY.md). The manuscript has [separate rights](paper/LICENSE).

The formalization was developed with AI assistance, recorded in [formalization.yaml](formalization.yaml).
