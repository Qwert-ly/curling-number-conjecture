# From the R3 submission to the standalone development

[Proof guide](PROOF_OVERVIEW.md) · [Statement](STATEMENT.md) · [Build and checks](VERIFICATION.md)

The public R3 submission has four reductions and eleven leaves. Its links below
point to one [pinned source tree](https://github.com/lefttosolve2/open-math-agents/tree/a2c16eac643f9bcab9eb4544c8f51408513e2aea).
The right column leads to the corresponding argument in this repository. Some
nodes combine several local lemmas. A link marks the natural place to enter
the argument, without asserting a line-for-line translation.

## What changed at the entrance

The [older standalone proof](https://github.com/Qwert-ly/curling-number-conjecture/blob/abc72ff1627b3b726e5c64650cf8eeeaf1e658a9/Curling/Restart.lean)
had two outer hypotheses. **R2.H1** treated binary seeds. **R2.H2**
bounded escaping orbits by 3 eventually. Cropping connected them.
This revision uses [one preparation](../Curling/Orbit.lean#L535).
It retains the entire history and starts observing just after a late
generated 2. The recurrent maximum selects the initial pair of markers.

**R3.H1** and **R3.H2** still describe the possible orders of those
markers. H1 allows a marker to recur infinitely often
while never occurring twice in succession sufficiently late. H2 has repeated
visits in both directions arbitrarily late.

```text
Nonempty integer seed, assumed to avoid 1
  Start just after a late 2, with the whole history
  ├── M = 3 → binary marker argument
  └── M ≥ 4 → markers 32 and 42
                 │
       maximal recurrent pair A,C
                 │
       ┌─────────┴───────────────────┐
    R3.H1                         R3.H2
    one isolated                  both repeat
    ├── z = m                     ├── stay, stay
    ├── z < v = m  (4 leaves)     ├── one switch, upper exit
    └── z < v < m                 ├── one switch, low exit
        ├── b = m                 └── switch, switch
        └── b < z
```

## All fifteen nodes

| Pinned R3 file | Task | Closest local entry |
| --- | --- | --- |
| [**R3**](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/reductions/Arxiv.0912.2382.curling_number_conjecture.R3.lean) | Produce the maximal pair and split on repeated visits. | [`Protocol · Actual.protocol`](../Curling/Protocol.lean#L303) |
| [**R3.H1.R1**](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/reductions/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.lean) | Organize the isolated row by the first rise and the exit from a double visit. | [`Cycles · Isolated.Layout.interior`](../Curling/Cycles.lean#L69) |
| [R3.H1.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H1.lean) | The preferred return has maximum length, $z=m$. | [`Maximum · Stream.noMaximum`](../Curling/Maximum.lean#L66) |
| [**R3.H1.R1.H2.R1**](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/reductions/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H2.R1.lean) | The first rise goes straight to $m$. Split the terminal-pair case. | [`Maximum · noLast`](../Curling/Maximum.lean#L3336) |
| [R3.H1.R1.H2.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H2.R1.H1.lean) | Force an irregular label for a terminal pair. | [`Maximum · lastIrr`](../Curling/Maximum.lean#L278) |
| [R3.H1.R1.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H2.R1.H2.lean) | Exclude a jump from below $z$ back to $z$. | [`Maximum · noLowJump`](../Curling/Maximum.lean#L371) |
| [R3.H1.R1.H2.R1.H3](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H2.R1.H3.lean) | Eliminate the intermediate configuration. | [`Maximum · Stream.noMiddleCase`](../Curling/Maximum.lean#L3288) |
| [R3.H1.R1.H2.R1.H4](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H2.R1.H4.lean) | Eliminate the steep configuration. | [`Maximum · noSteep`](../Curling/Maximum.lean#L3323) |
| [R3.H1.R1.H3](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H3.lean) | After an interior rise, the target is $m$. Force six returns backwards. | [`Cycles · noSix`](../Curling/Cycles.lean#L1726) |
| [R3.H1.R1.H4](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H1.R1.H4.lean) | After an interior rise, the target is below $z$. Force seven returns forwards. | [`Cycles · noSevenEnd`](../Curling/Cycles.lean#L1182) |
| [**R3.H2.R1**](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/reductions/Arxiv.0912.2382.curling_number_conjecture.R3.H2.R1.lean) | Classify the two preferences. Equal and mixed cases exhaust the possibilities. | [`Certificates · Both.impossible`](../Curling/Certificates.lean#L486) |
| [R3.H2.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H2.R1.H1.lean) | Both cannot prefer staying. At least one direction switches. | [`Switch · one_switch`](../Curling/Switch.lean#L86) |
| [R3.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H2.R1.H2.lean) | One switch, upper exit. | [`Mixed · UpperCase.impossible`](../Curling/Mixed.lean#L4111) |
| [R3.H2.R1.H3](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H2.R1.H3.lean) | One switch, low exit. Includes the two continuations. | [`Cycles · Both.oneSwitch`](../Curling/Cycles.lean#L55) |
| [R3.H2.R1.H4](https://github.com/lefttosolve2/open-math-agents/blob/a2c16eac643f9bcab9eb4544c8f51408513e2aea/proofs/Arxiv.0912.2382.curling_number_conjecture.R3.H2.R1.H4.lean) | Two switches. Count from both stations, recover a neighbor by the involution and assign each late stay a source at the same station. | [`Certificates · noSwitchPair`](../Curling/Certificates.lean#L473) |

## Following the imports

For the order used by the formalizer, read the following groups from left to right.
The [proof guide](PROOF_OVERVIEW.md) takes a shorter route through these files.

| Mathematical task | Source modules |
| --- | --- |
| Definitions and elementary bounds | [Basic](../Curling/Basic.lean) |
| Periods, circles and descent | [Periods](../Curling/Periods.lean) · [Wheel](../Curling/Wheel.lean) · [Descent](../Curling/Descent.lean) |
| Markers, widths and the binary entry case | [Markers](../Curling/Markers.lean) · [Binary](../Curling/Binary.lean) |
| Actual orbits and the case split | [Orbit](../Curling/Orbit.lean) · [Protocol](../Curling/Protocol.lean) |
| Return words, payments and preferred continuations | [Returns](../Curling/Returns.lean) · [Traces](../Curling/Traces.lean) · [Routes](../Curling/Routes.lean) · [FirstRise](../Curling/FirstRise.lean) |
| Maximal, intermediate and projected configurations | [Maximum](../Curling/Maximum.lean) · [Intermediate](../Curling/Intermediate.lean) · [Projection](../Curling/Projection.lean) |
| Preferences and the mixed cases | [Switch](../Curling/Switch.lean) · [Mixed](../Curling/Mixed.lean) |
| Forced cycles and preference symmetry | [Cycles](../Curling/Cycles.lean) |
| Doubled markers, source counting and the final contradiction | [RunOverlap](../Curling/RunOverlap.lean) · [Conservation](../Curling/Conservation.lean) · [Certificates](../Curling/Certificates.lean) |
| Conclude the conjecture and restart | [Termination](../Curling/Termination.lean) |
| Finite traces and a length-dependent bound | [Uniform](../Curling/Uniform.lean) |
| Separate proof for eight entries, branching at Orbit | [Eight](../Curling/Eight.lean) |

The build reads no R3 files over the network. The crosswalk is for comparison
with the historical submission. [Solution](../Solution.lean) closes all five
targets using only the local modules and the pinned Mathlib environment.
