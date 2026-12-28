# The curling number conjecture

**Revised proof.** Reading the same sequence of visits from both stations
removes the return-window search in H2. The proof of termination now spans
37,050 lines in 22 Lean modules, down from 39,781 lines in the
[earlier version](https://github.com/Qwert-ly/curling-number-conjecture/tree/abc72ff1627b3b726e5c64650cf8eeeaf1e658a9).
See the [verification record](docs/VERIFICATION.md) for the scope of the checks.

[中文导览](README.zh-CN.md) · [Proof guide](docs/PROOF_OVERVIEW.md) · [Statement audit](docs/STATEMENT.md) · [R3 source map](docs/R3_MAP.md) · [Verification](docs/VERIFICATION.md)

**Every nonempty finite word of integers eventually produces a 1 under
curling-number extension.** This repository contains a standalone Lean 4
proof of Conjecture 1 of [Chaffin and Sloane](https://arxiv.org/abs/0912.2382)
and four companion results. The development uses Lean 4.37.1 and a pinned
Mathlib revision. Its review status is **self-assessed**.

At each move look for a suffix consisting of identical adjacent copies of
one nonempty block. Try every possible block length, take the greatest
number of copies and append that number as one integer. A 1 in the seed
does not end the experiment.

| Seed | First few outputs | Move writing the first 1 |
| --- | --- | ---: |
| `1 1` | `2 1` | 2 |
| `2 3 2 3` | `2 2 2 3 1` | 5 |
| `2 3 2 2 2 3 2` | `1` | 1 |
| `2 3 2 2 2 3 2 3` | `2 2 2 3 2 …` | 59 |

The last row attains the largest possible wait for **any eight integers**.
Even the first entry still matters at move 56. Removing it changes the
answer from 3 to 2.

## Read the argument

The [English guide](docs/PROOF_OVERVIEW.md) starts at that disagreement.
On an infinite orbit avoiding 1, two matching histories that diverge must
exhibit a repetition reaching outside their common ending. The proof
uses those repetitions twice. A descent in the size of a circular word
bounds the length of certain recurring markers. A maximal pair of markers
then lets us encode a journey by a return count. One branch forces a
periodic pattern. In another, assigning each late return a distinct
source forces arbitrarily long intervals with short arrows in both
directions. Local determinism then forces a forbidden cube.

The [R3 map](docs/R3_MAP.md) connects the four reductions and eleven
leaf proofs in the historical submission to the present modules. This
revision prepares all seeds in one step. It keeps the initial history and
uses the largest recurrent output only when choosing the first pair of markers.
In the double-switch case [reading the same visits from both
stations](Curling/Certificates.lean#L272) forces an involution. The only
late triples with a central 1 are `011`, `110` and `212`. The two
[assignments to earlier visits](Curling/Conservation.lean#L44) now share
a counting argument. This removes the 36-return enumeration.
The isolated-marker and one-switch arguments share an
[overlap lemma](docs/PROOF_OVERVIEW.md#a-common-overlap-argument-for-h1-and-h2)
that locates a repeated label with a unique position in the cycle.

Chinese readers can open the [illustrated article](docs/article.zh-CN.html)
or the [interactive experiments](docs/index.html) in a local browser.
Both work offline. The [2,327-entry circle](data/circle_2327.txt) shows
why requiring a square at every position is too weak.

### Two shorter arguments for readers

In the double-switch case, the same visits `CAACACAAC` read as `212` from
C and `0110` from A. The [counting proof](Curling/SymbolicEnd.lean#L47)
produces a ticket `0 Y 1 Y 1 Y 0` for a late stay. A
[short overlap argument](Curling/SymbolicStays.lean#L31) shows why the
first zero cannot pay for two different stays. The
[crossing lemma](Curling/WidthWitness.lean#L31) adds one more arrow at
a time across a common cut. These supplementary proofs are independent
of the build of `Solution`.

## Check the formal statements

Read [Challenge.lean](Challenge.lean) first. It defines the rule and
states all five claims independently of the solution. [Solution.lean](Solution.lean)
imports only [the completed development](Curling.lean). Comparator checks
the declarations named in [comparator.json](comparator.json).

| Declaration | Claim |
| --- | --- |
| `Curling.termination` | Some stage has curling number 1. |
| `Curling.recurrence` | Stages with curling number 1 are unbounded. |
| `Curling.finiteTrace` | Up to the first 1 inclusive, any finite trace has a same-length representative over $2,\ldots,n+1$. |
| `Curling.uniform` | For fixed seed length $n$, one finite bound works for every seed. |
| `Curling.eight` | At length eight the greatest wait is 58 completed extensions, with an explicit witness. |

The last four results are distinct from the original conjecture.
The eight-entry proof is independent of the general termination theorem.
No formula for the largest wait at general length is asserted.

## Reproduce the checks

With [Elan](https://github.com/leanprover/elan), Git and Python 3 installed,
run these commands at the repository root. On systems where Python 3 is
named `python3`, use that command in place of `python`.

```sh
python scripts/cache.py
lake build Solution
python scripts/audit.py
python scripts/check_statement.py
python scripts/check_examples.py
python scripts/check_circle.py
python scripts/check_return_windows.py
python scripts/check_cycle_symmetries.py
lake env lean scripts/Window35.lean
lake env lean scripts/Coverage.lean
```

On Linux with bubblewrap, run `python3 scripts/comparator.py` to compare
all five targets using Lean, NanoDa and con-ron. The
[Actions summary](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain)
for each successful run lists the claims, the kernel verdicts and the sandbox
flag reported by Comparator. [Verification details](docs/VERIFICATION.md)
distinguish a clean build, axiom inspection, kernel replay, the local
Windows comparison and the Linux sandbox check. The five intentional
statement holes in `Challenge.lean` are isolated from the proofs.

## Credit and scope

Qwert-ly directed this AI-assisted formalization. The Formal Conjectures
authors supplied the starting definitions and statement. The earlier version's cropping argument
built on work by @para1lel. See [production and sources](docs/DISCOVERY.md),
[formalization.yaml](formalization.yaml) and [CITATION.cff](CITATION.cff).
The project is distributed under [Apache-2.0](LICENSE).

This development follows the
[Palomar submission guidelines](https://palomar-registry.org/how-to-submit).
It carries no claim of registry acceptance, independent human review or
priority.
