# Exact values for three and four parallel GHZ games

[Hexagon 2612.10441](https://hexagonmath.org/2612.10441) · [interactive page](https://onlytheorems.com/paper/ghz-four-rounds)

In n parallel rounds of the GHZ game, three players receive x, y and x + y, where x and y are random strings of n bits. Each answers with n bits. They win if in every round the sum of the three answers is x OR y. How many of the 4ⁿ question pairs (x, y) can classical players win?

| Rounds | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| Question pairs | 4 | 16 | 64 | 256 |
| All strategies | 3 | 10 | 31 | 106 |
| One designated player has degree at most two | 3 | 10 | 31 | 100 |
| All three players have degree at most two | 3 | 10 | 30 | 100 |

The degree is that of the answer bits as polynomials over the field with two elements in the question bits.

So four is the first number of rounds for which every optimal strategy needs degree at least three from all three players. Julius Chandler ([Zenodo](https://doi.org/10.5281/zenodo.24700092), Section 3) proved that this happens for 277 rounds and left the first such number open. The paper does not show that it happens for every number from four on, and says nothing new about the decay rate of the winning probability.

The value 10 for two rounds is also in Chandler's paper. With a constant first player the game is the parallel CHSH game, for which 10/16 and 31/64 were known ([Cleve, Slofstra, Unger and Upadhyay](https://arxiv.org/abs/quant-ph/0608146) and [Araújo, Hirsch and Quintino](https://doi.org/10.22331/q-2020-10-28-353)).

The paper: [PDF](paper/main.pdf), [source](paper/main.tex).

## Programs

The upper bounds are exhaustive computations. The paper explains what is enumerated and why this covers all strategies. The programs in `check/` need only a C++17 compiler and no input data.

- `small.cpp`: up to three rounds, by plain enumeration
- `four.cpp`: at most 106 wins in four rounds
- `four2.cpp`: the same, second program
- `quadratic.cpp`: at most 100 wins in four rounds if one player has degree at most two
- `quadratic2.cpp`: the same, second program, also for two and three rounds

The two programs of each pair share the reductions proved in the paper, but no code. To run them all and compare with the stored results in `check/output`:

```sh
sh check/all.sh
```

This takes about half an hour on a laptop, most of it for `quadratic2.cpp`. The last run is only a test: with target 100 instead of 101 the program finds a strategy with 100 wins.

## Lean

[GHZ.lean](lean/GHZ.lean) states the game for functions on bit vectors and proves that the strategies in the paper for three and four rounds win exactly 31, 30, 106 and 100 pairs (`thirtyOne`, `thirty`, `hundredSix`, `hundred`), with the degrees claimed for those with 31, 30 and 100. **Lean does not check the upper bounds.**

The files were built on 28 December 2026 with Lean 4.33.1 and Mathlib v4.33.1. The compiled file was then replayed in Lean's kernel with `leanchecker`, without errors. To build them yourself:

```sh
cd lean
lake exe cache get
lake build
```

`Audit.lean` prints the axioms behind the theorems. They are `propext`, `Classical.choice` and `Quot.sound`, the standard three, as recorded in [audit-output.txt](lean/audit-output.txt).

## Who did what

AI systems run by Mack Grenfell found and wrote the mathematics. GPT-6.3 Astra, in Codex, found the values and the method and wrote `four.cpp`, `four2.cpp`, `quadratic.cpp` and the first Lean proofs. Claude Opus 5.6 compared these programs line by line with the argument and ran them again, wrote `small.cpp` and `quadratic2.cpp`, extended the Lean file, and wrote the paper.

No person has checked the proofs or the programs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence. The paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
