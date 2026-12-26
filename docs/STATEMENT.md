# Statement audit

[Guide](PROOF_OVERVIEW.md) · [Verification](VERIFICATION.md) · [Independent statement](../Challenge.lean) · [Proof interface](../Solution.lean)

## The two sources

The mathematical target is Conjecture 1 in [Benjamin Chaffin and
N. J. A. Sloane, *The Curling Number Conjecture*](https://arxiv.org/pdf/0912.2382#page=1).
The formal reference is the [Formal Conjectures source at revision
`9097e2f`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean).

For a word $W$, write $W=XY^r$ with $Y$ nonempty. The prefix $X$ can be
empty and $Y$ can itself be a power. Maximize $r$ over all such choices.
Each extension appends that maximum as one entry. The question concerns
whether the value 1 is ever *computed*.

| Mathematical detail | Lean expression | Boundary case |
| --- | --- | --- |
| Finite list of any integers | `List ℤ` | Negative, zero and multi-digit integers each occupy one place. |
| Nonempty start | `L ≠ []` | The empty word is outside the claim. |
| Repetition reaches the right edge | `S = X ++ (List.replicate k Y).flatten` | An internal power need not contribute. |
| One or more entries per copy | `Y ≠ []` | The prefix `X` is unrestricted. |
| Greatest possible exponent | `sSup` on `ℕ` | One copy is available, and no exponent exceeds the length. |
| Time zero | `S L 0 = L` | No extension has been made. |
| Append one integer | `[Int.ofNat (k (S L n))]` | A result of 10 is appended as a single integer. |
| Eventual hit | `∃ m, k (S L m) = 1` | A 1 already present in `L` has no special effect. |

For nonempty words, the supremum in the definition is an attained
maximum. The lower bound uses the entire word as $Y$. The upper bound
comes from $|Y|\ge1$. The declarations `one_le_k`, `k_le_length` and
`k_attained` in [Basic.lean](../Curling/Basic.lean) prove these facts.
Allowing $r=0$ in the Lean set cannot affect this maximum.

## The off-by-one test

For the least witnessing stage $m$, there are $m$ outputs before the
first 1. The first 1 is written on move $m+1$. Some conventions in the
literature record the former as the tail length.

| Seed | Outputs through the first 1 | $m$ | Move |
| --- | --- | ---: | ---: |
| `[2]` | `[1]` | 0 | 1 |
| `[1,1]` | `[2,1]` | 1 | 2 |
| `[-5,0,10]` | `[1]` | 0 | 1 |
| `[2,3,2,3]` | `[2,2,2,3,1]` | 4 | 5 |
| `[2,3,2,2,2,3,2]` | `[1]` | 0 | 1 |
| `[2,3,2,2,2,3,2,3]` | `[2,2,2,3,2,…,3,3,2,1]` | 58 | 59 |

## What was compared

[Challenge.lean](../Challenge.lean) and [Basic.lean](../Curling/Basic.lean)
both reproduce the bodies and signatures of `k` and `S`. The proof
retains the original namespace `Arxiv.«0912.2382»` and theorem header in
[Termination.lean](../Curling/Termination.lean). The two source definitions
and this header were compared directly with the pinned file, using LF
line endings. Imports, metadata attributes, module visibility and some
auxiliary proofs have changed. The upstream placeholder is never imported.

[The source check](../scripts/check_statement.py) compares these source
fragments with fixed fingerprints. An optional argument performs an
additional direct comparison with a local copy of the pinned file.

```sh
python scripts/check_statement.py /path/to/CurlingNumberConjecture.lean
```

[Verify.lean](../Verify.lean) type-checks a direct application at the
original type and lists the resulting axioms. Comparator separately
checks the elaborated declarations named in [comparator.json](../comparator.json)
against an independently compiled statement module. Agreement of the two
Lean modules still leaves the mathematical reading of the paper to the
reader. The table above makes that reading explicit.

## Scope of the four additions

* **Recurrence.** For every cutoff $N$ there is an $m\ge N$ with
  $k(S_m)=1$. Here the recursion continues after the first 1.
* **Finite trace.** Assume only that the outputs at stages $i<t$ avoid 1.
  Some seed of the same length $n$ over $\{2,\ldots,n+1\}$ has the same
  outputs for every $i\le t$. The representative may depend on $t$.
  This does not identify the entire infinite continuations of arbitrary
  seeds by renaming their entries.
* **Uniformity.** For each $n$ there is a finite upper bound on the first
  hitting stage for all nonempty seeds of length $n$. The statement at
  $n=0$ is vacuous. No rate of growth is specified.
* **Length eight.** Every eight-integer seed hits by stage 58. The displayed
  witness hits at 58 and avoids 1 at every earlier stage. The Lean proof
  quantifies over all integer seeds. The separate Python enumeration only
  ranges over the two letters 2 and 3.

The optional demonstrations also explore continuation after the first 1
and a 2,327-entry auxiliary circle. Neither an infinite-tail identity nor
a theorem about that particular circle appears among the five Comparator
targets.
