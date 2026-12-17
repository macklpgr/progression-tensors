# Five orders for progression tensors

Mack Grenfell, 17 December 2026. The [manuscript](paper/main.pdf) is built from [main.tex](paper/main.tex).

For progression tensors on a finite abelian group, a nonzero diagonal forces full slice rank at lengths five and above. The support may omit any nonconstant progressions. Five is the least length for which ordinary order certificates work on every such group. The paper also gives bounds for arbitrary subsets of the progression relation, including tensors with no diagonal. Throughout, the fractional matching number refers to the actual support in the given coordinates.

| Length | Group and coefficient field | Result |
| --- | --- | --- |
| At least 5 | Every finite abelian group, every field | Slice rank at least the fractional matching number. |
| 4 | Every Sylow subgroup at primes at least 23 cyclic, every field | Same bound, using rational certificates for prime quotients through 19. |
| 4 | Two copies of Z/23, every field including characteristic 23 | Same bound from an integer inequality for restriction ranks. A nonzero diagonal forces slice rank 529. |
| 4 | Any finite abelian group, characteristic zero or prime to the group order | Same bound by the weighted-basis proof. |
| 4 | Any finite abelian group, positive characteristic at most 19 | Same bound, using certificates when needed. |
| 3 | Cyclic over any field, or any finite abelian group whose order is invertible in the field | The minimum slice rank with nonzero diagonal is the size of the doubling image. |

Together these results give the four-term matching bound for all finite abelian groups of order below 841 over every field. Three copies of Z/23 in characteristic 23 remain undecided here. Karingula and Lovett prove full rank on every finite abelian group when every progression has a nonzero entry. Blasiak, Church, Cohn, Grochow and Umans previously proved full rank of the cyclic group multiplication tensor in every characteristic. See the manuscript for the precise comparisons.

## Authorship and verification

This research, manuscript and software were primarily AI-generated. Claude Opus developed the five orders and the initial averaging and window arguments. Claude Fable developed the certificate approach and Lean proofs. OpenAI Codex developed the fractional matching and coefficient field arguments, the tables at 17 and 19, and the integer proof at 23. No human review is claimed.

The six Lean files establish the main deterministic result, including the optimal universal length for ordinary orders. The counting lemma and Sections 4–6 have written proofs. The nonexistence searches and the certificate identities use exact computer checks. The programs below check those finite statements and test examples of the other arguments.

## Reproduction

Run the following from the project root with Python 3.10 or later and a C++17 compiler.

```sh
python3 -B verify.py
```

This command runs the finite checks listed below, compiles the search in a temporary directory, checks the exact counts for Proposition 10 and verifies positive witnesses independently. Set `CXX` to an alternative compiler executable if needed. The Python programs use only the standard library. They need no network, optimisation solver or floating-point tolerance. Keep Python assertions enabled.

For individual checks, each of the first two commands requires all eight prime files exactly once. The checks for 23 read their own fixed table.

```sh
python3 -B critical/verify.py critical/cert_*.txt
python3 -B fraccheck/fraccert.py critical/cert_*.txt
python3 -B fraccheck/controls.py
python3 -B checks/submodular23.py
python3 -B checks/expand23.py
python3 -B checks/controls23.py
python3 -B checks/windows.py
python3 -B checks/lifting.py
python3 -B checks/flags.py
python3 -B checks/flows.py
python3 -B checks/check.py
```

Use the following commands with a C++17 compiler for the search in Proposition 10 and its controls.

```sh
c++ -O2 -std=c++17 -o search checks/search.cpp
./search 5 4 1 0      # NONE (535 nodes)
./search 11 4 1 1     # NONE (5161592 nodes)
./search 7 4 1 0      # NONE (22121 nodes)
./search 7 5 1 0      # FOUND and checked
./search 8 4 0 0      # FOUND and checked
```

To rebuild the PDF, run the following with pdfLaTeX and the packages named in the preamble, including mathpazo.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The [Lean build](formal/README.md) is separate. With Lean 4.24.0 and the pinned Mathlib build available, run `python3 -B formal/replay.py` to compile all six modules in a fresh directory and check the 47 axiom reports.

## Reading the rational certificates

Each table starts with `p N`. A line `order i w y0 ... y(N-1)` has position 1 to 4, exact probability w and an order from least to greatest. A line `box w a b c d` has an exact probability followed by four subset masks, with bit j representing residue j. Orders are randomised by uniform affine permutations. A sampled box is dilated simultaneously in all four components and translated to the chosen anchor.

The two checkers use different representations. The first tests boxes at zero and compares mass by dilation class. The second explicitly expands all maps and compares each subset marginal at each anchor with the suffix law. It clears denominators and intersects bit sets indexed by all start-step pairs. Exactly one pair must survive. Equal transformed boxes are merged before this check.

| Prime | Listed orders across all positions | Listed boxes | Transformed draws | Distinct boxes |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 2 | 4 | 4 |
| 3 | 4 | 3 | 18 | 12 |
| 5 | 4 | 5 | 100 | 70 |
| 7 | 4 | 7 | 294 | 259 |
| 11 | 37 | 173 | 19,030 | 18,975 |
| 13 | 38 | 245 | 38,220 | 38,220 |
| 17 | 280 | 466 | 126,752 | 125,936 |
| 19 | 1,852 | 2,284 | 781,128 | 779,760 |
| **All** | **2,223** | **3,185** | **965,546** | **963,236** |

The final two tables came from flows on affine equivalence classes, as described in Section 5. Only the explicit rational tables are needed to check the theorem. Floating-point optimisation was used for discovery only.

## The integer certificate at 23

[Theorem 14](paper/main.pdf#page=9) works on H × Z/23 for finite cyclic H whenever the fractional matching number is at most 1,016. For the square the maximum is 529. Fixing any one isolating box gives a cover of the entire support with integer total cost. Thus the cost is at least the ceiling m of the matching number before any averaging. A weighted identity for affine averages of restriction ranks gives a lower bound strictly above (1015/1016)m for positive m. Rounding slice rank up then gives at least m. This proof does not construct an order law at 23.

The first line of [submodular23.txt](critical/submodular23.txt) gives D. Each subsequent row has a positive integer weight w. Subsets are decimal bit masks, and x and y are individual residues.

* Each of the 333 rows of the form `B w a b c d` contributes w times the sum over the four components C of F(C) − F(C ∖ {0}). Each product must isolate the zero progression.
* The single `M w A x` row contributes w [F(A) − F(A ∖ {x})].
* Each of the 53 rows of the form `S w A x y` contributes w [F(A ∖ {x}) + F(A ∖ {y}) − F(A) − F(A ∖ {x,y})].

The sum is D [F(Q) − F(∅)]. Writing W for the total B weight, both programs verify 1016 × 4W > 1015 × 23D by integer arithmetic. The [first check](checks/submodular23.py) uses the least bit mask in each affine class. The [second](checks/expand23.py) tests 29,304 transformed products at zero and expands the translations for each position. No numerical tolerance enters either proof check.

The coefficient system was found by searching for a nonnegative combination of box differences, monotonicity and submodularity with the same coefficients as F(Q) − F(∅) on affine classes. The objective was to maximise the sum of box weights. Exact elimination on the selected columns gave the displayed integer identity after clearing denominators. Verification only requires the supplied table.

## Other checks

| File | Evidence |
| --- | --- |
| `checks/check.py` | Checks the odd orders through 301, 20 subgroup chains, 11 products, bit reversal through order 128 and six noncyclic two-groups. It exhausts the four orders on Z/3, small boxes in Lemma 8, and the searches on Z/5 and Z/7. It also tests the cut orders of Section 7 and Borst's examples. The optional `--quick` flag omits some cases. |
| `checks/search.cpp` | Enumerates all completions consistent with the top-down pruning rule and optional prime-order normalisation and size bound. The last two flags require a prime modulus when enabled. |
| `checks/windows.py` | Exhausts small binary subspaces for moduli 2–4 and arities 3 and 4. Checks window offsets, displacements and matching examples through modulus 13. |
| `checks/lifting.py` | Tests the three-term factorisation through modulus 64. For 320 choices of directional subspaces over the binary field, computes possible support points by linear dependence in a tensor product of quotient spaces. It checks both the averaged costs and the costs for every fixed isolating box on five product groups, including the integrality of the total in the fixed case. |
| `checks/flags.py` | Checks triangular bases for all 1,008 binary basis and coordinate order pairs in dimension three, the cyclic character projections over the four-element field and the order couplings at every four-term progression on Z/3. |
| `checks/flows.py` | Recovers the rational flows on affine classes from 117 box orbits at 17 and 571 at 19. Checks the symmetries and conservation independently of the order lists. |
| `checks/controls23.py` | Both verifiers must accept the identity with reversed rows and doubled weights, reject 13 corruptions each and refuse imports with assertions disabled. |
| `fraccheck/controls.py` | Checks table structure, hand-built examples, symmetries, changed marginals, malformed input and other adversarial mutations. |

These finite tests supplement the arguments. The exact tables, the submodular identity and the exhaustive nonexistence searches are the computer-assisted parts of the manuscript.
