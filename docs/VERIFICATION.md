# Reproduce and interpret the checks

[Statement audit](STATEMENT.md) · [Proof guide](PROOF_OVERVIEW.md) · [Project metadata](../formalization.yaml)

## Revision using both station counts

For Linux verification, select the run for the exact commit under
[GitHub Actions](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain).
The historical results for [the earlier version](https://github.com/Qwert-ly/curling-number-conjecture/tree/abc72ff1627b3b726e5c64650cf8eeeaf1e658a9)
apply to that version only.

The challenge, exported statements, toolchain, manifest and Comparator
configuration are unchanged.

On 27 December 2026 the Windows build of `Solution` and `Challenge`
passed. The audit reported exactly `propext`, `Classical.choice` and
`Quot.sound` for the original theorem and all five exports.
The full replay with `lake env leanchecker --fresh --verbose Solution`
succeeded. A local **unsandboxed** Comparator run accepted the
statements and axioms of all five claims. Lean, NanoDa and con-ron
each accepted the export. The temporary configuration pointed to
the bundled executables using forward slashes for the Windows
installation of `which`. This check has the same trust limitations as
the [earlier Windows comparison](#windows-results-for-the-published-baseline).

| Local comparison | Core source lines | Declarations accepted by con-ron |
| --- | ---: | ---: |
| Published baseline `abc72ff` | 39,781 | 20,564 |
| First 36-return revision `9716ee3` | 39,229 | 20,434 |
| Shared first-rise and cycle arguments `9a6c232` | 38,583 | 20,201 |
| Common overlap lemma for H1 and H2 `a98e1e2` | 38,289 | 20,047 |
| Shared short-square argument in both H1 turn patterns `5327063` | 38,261 | 20,046 |
| Two-station involution and common descent | 37,050 | 19,652 |

The source column counts physical lines in the transitive imports of
`Curling.Termination`, including that file. This gives the same count as
the earlier convention of omitting `Uniform.lean` and `Eight.lean`
from the proof directory in the earlier release. The current count
excludes the three supplementary modules below. The declaration count covers
the Comparator export for all five targets.

The current double-switch argument uses
[reflection](../Curling/Certificates.lean#L272) and
[an assignment on the common tape](../Curling/Conservation.lean#L44).
The two earlier window calculations remain reproducible as separate
tests. Run `python scripts/check_return_windows.py` to reproduce the eight
exclusions and compare the periodic 35-return example with the original
64- and 65-return tests. Run `lake env lean scripts/Window35.lean` to
check the periodic example against the old finite predicates preserved
in that file. The test also checks half-turn symmetry, the change of
starting marker and two complementary pairs of rigid words.

Run `python scripts/check_cycle_symmetries.py` to compare all rotations
and reflections of the six short cycles up to bijective renaming.
It prints the shortest block length that identifies every phase in
each word and enumerates the internal copy equalities with a shift
different from the period. The extra clipping and order restrictions
are handled in Lean.

Run `lake env lean scripts/Coverage.lean` to check the
[sharp distance bound](../scripts/Coverage.lean#L18) and a family
attaining equality for every shift $p\ge2$ and both clip flags, even
under the finite H1 order test. The file also checks four small examples
against [the overlap lemma](../Curling/Returns.lean#L1027). It
tests the boundary at index zero, an internal comparison missing one
position, a word that violates the condition on three equal labels,
and a five-step cycle with two ambiguous labels.
These are local tests of return records. The main proof obtains the
condition on triples from the actual H1 and H2 codes. It does not import
the examples.

### Optional proofs of two steps in the argument

```sh
lake build Curling.SymbolicEnd Curling.WidthWitness
```

[SymbolicEnd](../Curling/SymbolicEnd.lean#L47) extracts the count
pattern used in [SymbolicStays](../Curling/SymbolicStays.lean#L31).
This replaces the end of the double-switch argument once both maxima
are two. [WidthWitness](../Curling/WidthWitness.lean#L31) gives a direct
induction on the number of arrows sharing a cut. The five exported
proofs do not import these files, so the Comparator results above do
not cover these supplementary lemmas.

## GitHub Actions

Open the [workflow runs on main](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain)
and select the commit you want to inspect. The [workflow](../.github/workflows/ci.yml)
builds the proof, inspects the axiom dependencies, then runs the
[comparison helper](../scripts/comparator.py) with bubblewrap on Ubuntu.
The Windows checks below are independent of this workflow.

The helper reads Comparator's JSON report. It requires `sandboxed: true`,
an accepted verdict, successful statement and axiom checks, and successful
replay by all three named kernels. It lists those results and the five
theorem names in the job log and the GitHub Actions summary. The earlier
[initial run](https://github.com/Qwert-ly/curling-number-conjecture/actions/runs/51937516972)
uses Comparator's plain-text log.

## Windows results for the published baseline

Checked on **26 December 2026** on Windows x86-64. The Lean release is
[4.37.1](../lean-toolchain). The [manifest](../lake-manifest.json) pins
nine Git dependencies, including [Mathlib at `58f6e1a`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
Mathlib and this package specify the same toolchain.

| Check | Observation |
| --- | --- |
| Project build | `lake build Solution Challenge` succeeded in the working tree and in a second directory with no prior project build products. |
| Clean replay | `lake env leanchecker --fresh --verbose Solution` exited successfully in the second directory. |
| Comparison | The toolchain's `lake comparator` accepted all five targets in a local **unsandboxed** run. Lean, con-ron and NanoDa each accepted the solution. The con-ron report counted 20,564 declarations. |
| Axiom dependencies | The original theorem and all five exported claims each reported exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Source alignment | Direct comparison with pinned Formal Conjectures passed for the two definitions and the original theorem header. |
| Source layout | The template scanner and registry source inspector accepted all 27 Lean files. The longest file has 4,311 physical lines. |
| Metadata | The v0.4 schema and the registry metadata loader accepted `formalization.yaml`. The five alignment entries match the Comparator list. |
| Finite calculations | Both example scripts passed, including all 510 binary seeds of lengths 1 through 8 and all proper cube periods of the 2,327-entry circle. |

The clean directory received the Lean sources, Lake files, toolchain and
Comparator configuration. The dependencies were checked out afresh at
the recorded commits from local Git objects. The public Mathlib cache
was reused. No project `.olean` files were copied. All Lean inputs, the
manifest, the Lake file and `comparator.json` were compared byte for byte
between the two directories. The build requires no Left to Solve checkout,
privately generated modules or local path dependencies.

**Trust boundary.** The Windows comparison used the explicit
`--inadvisably-no-sandbox` diagnostic mode on this local development, with
the two bundled external checkers registered in a temporary configuration.
Windows lacks the Linux bubblewrap sandbox used by the template. This run
provides evidence about the exported proof on a trusted local checkout.
Do not use that mode to judge an untrusted submission. This repository
has not been submitted to Palomar.

## Build from the source archive

Extract into a new directory. Install Git, [Elan](https://github.com/leanprover/elan)
and Python 3. Commands here use `python` for Python 3. On Linux it is often
named `python3`. Run at the root containing `lakefile.toml`.

```sh
lean --version
python scripts/check-lean-sources.py
python scripts/check_statement.py
python scripts/cache.py
lake build Solution
python scripts/audit.py
lake env leanchecker --fresh --verbose Solution
```

The first invocation installs the pinned toolchain if needed. The cache
helper requests only the Mathlib imports and their dependencies. It is
an optimization. The ordinary Lake build also works by building missing
dependencies from source. Leave the committed manifest in place. For
machines with limited memory set `LEAN_NUM_THREADS=1` before building.

The [audit script](../scripts/audit.py) runs `lake env lean Verify.lean`
and rejects a missing declaration or an unexpected axiom. The full
replay checks the imported declarations again in a fresh environment.
It may take several minutes without progress output.

## Compare with the independent statement

Use Linux with bubblewrap installed and usable by an unprivileged account.
From the prepared checkout run

```sh
lake build Challenge
python3 scripts/comparator.py
```

The five warnings from `Challenge.lean` are expected. Each proposition is
stated with a placeholder so the statement module builds independently.
Both definitions are fully specified, so `definition_names` is empty.
The proof import graph has no edge to `Challenge`. The zero in
`status.sorry_count` describes the completed solution.

[The Linux helper](../scripts/comparator.py) reads [comparator.json](../comparator.json)
and writes a temporary copy naming the toolchain's NanoDa and con-ron
executables. It leaves the submitted configuration untouched. This
follows the [template check](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh).
Palomar controls the actual verifier and checker revisions on its own
infrastructure. A local template run cannot confer registry status.

## Finite examples and optional reading material

```sh
python scripts/check_examples.py
python scripts/check_circle.py
```

Both scripts use the Python standard library. The first tests the two
different fifth outputs, the 62- versus 63-entry comparison and a finite
prefix of the continued sequences. The second treats the data as circular
even when a repetition crosses the end of the file. For each shift $p$,
a cube is equivalent to $2p$ consecutive matches at shift $p$.
Neither script is imported or invoked by the proof.

Open [the Chinese article](article.zh-CN.html) and [the laboratory](index.html)
in a browser. The illustrated article and all twelve chapters were
tested locally at viewport widths of 340, 390 and 1,250 pixels.

## Reference versions for repository checks

The preparation used the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md),
[template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6),
[registry scripts](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts)
and [metadata schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
at the linked revisions. The source inspector and metadata loader ran
directly. Selected standalone validator functions also checked the
toolchain version, manifest, license filename and Comparator configuration.
The license text matches the template exactly. The complete Linux registry
pipeline, including its own license detector and resource limits, was not
executed.
