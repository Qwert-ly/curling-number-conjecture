# Sources, development and credit

[Statement](STATEMENT.md) · [R3 map](R3_MAP.md) · [Formal metadata](../formalization.yaml)

## Mathematical background

[Chaffin and Sloane](https://arxiv.org/abs/0912.2382) asked whether every
nonempty finite initial word eventually yields curling number 1.
The [later paper by Chaffin, Linderman, Sloane and Wilks](https://arxiv.org/abs/1212.6102)
studies, among other things, the longest waits for seeds over the alphabet
$\{2,3\}$. These two questions have different quantifiers. Searching the
binary seeds at a given length alone gives no upper bound for seeds with
arbitrary integer entries. The finite-trace theorem and the independent
eight-entry certificate make this distinction visible in the formal claims.

The [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean)
supplied the integer-list formulation, basic lemmas and target.
The [cropping argument contributed by @para1lel](https://github.com/lefttosolve2/open-math-agents/pull/222059)
was used in the earlier standalone version to discard an old prefix once
an exceptional letter could no longer participate in a repeated ending.
That contribution is part of the history of this work. The revised
[preparation](../Curling/Orbit.lean#L535) retains the entire prefix.

## How the argument developed

An apparent shortcut was to require a short square at each cut of a
circular word and to prohibit short cubes. The [example circle](../data/circle_2327.txt)
meets those requirements while failing to justify the 3s it contains.
It gives a concrete reason to keep track of *which output* a cut
must produce. The circular argument used in the proof consequently
retains the rule for 3s and higher values and a record of copies seen
on the actual orbit.

The decisive reduction uses a maximal pair of recurrent hard words.
Maximality makes journeys ending at a given marker comparable by suffix.
This permits the passage from integer entries to return lengths and counts.
Two tools then become available. Repeating a coded journey three times
can contradict a generated 2. In certain mixed cases the positions of the
cubes justifying 3s can also be counted by an injective source map.
[The guide](PROOF_OVERVIEW.md) explains which branches use each tool.

## Which version is here?

Qwert-ly's earlier standalone Mathlib development combined an R2 outer
decomposition with the recurrent-marker proof. The R3 submission presents
the marker argument as a [tree of reductions and branch proofs](R3_MAP.md).
The original R3 record uses Lean 4.33.1. This repository ports the
standalone development to Lean 4.37.1 and splits the shared mathematics
into reusable modules. It includes separate files for the finite-alphabet
argument and the sharp eight-entry result.

The original double-switch calculation looked for two incompatible
patterns in the same 65 returns. A first revision used recurrence to
find them at different visits, with windows of at most 36 returns.
The current argument reads each tape from both stations. An
[involution on the neighbors of a 1](../Curling/Certificates.lean#L272)
allows [both sets of sources to be counted together](../Curling/Conservation.lean#L44).
The [periodic example](../scripts/Window35.lean) preserves a test of
the earlier window method outside the solution.

This choice keeps the build independent of the submission platform and
avoids repeating support lemmas across sibling files. The two presentations
share the mathematical argument. The repository does not offer a formal
equivalence between the source trees. The [Left to Solve record](https://lefttosolve.com/p/Arxiv.0912.2382.curling_number_conjecture)
concerns the earlier submission. Its review state is separate from this port.

## People, tools and limitations

Qwert-ly is the author and responsible maintainer recorded for this
development. This is a public handle. The project used AI assistance for
mathematical exploration, candidate constructions, case analysis, Lean
proofs, integration, checks and exposition. The historical
[R3 submission](https://github.com/lefttosolve2/open-math-agents/pull/353848)
identifies Codex and GPT-6.3 Astra. Codex prepared this standalone port,
including the module boundaries, toolchain migration, guides and local
verification. Gemini contributed editorial suggestions for the Chinese
outreach material.

There is no reliable attribution of individual mathematical steps to a
particular agent, or an aggregate record of the original sessions' cost.
The technical checks establish the formal statements under the listed
axioms. The status of this port is self-assessed. No independent human
review, priority determination or Palomar decision is reported here.

The [license](../LICENSE), [notices](../NOTICE) and [citation record](../CITATION.cff)
travel with the source. When citing a result, name the exact revision and
the Lean declaration used.
