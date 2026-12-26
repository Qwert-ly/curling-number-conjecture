# Why a curling number of one must appear

[Statement and indexing](STATEMENT.md) · [The fifteen R3 nodes](R3_MAP.md) · [Checking the proof](VERIFICATION.md)

**Theorem.** Start with any nonempty finite word of integers. At each move,
find the greatest number of consecutive copies of a nonempty block at the
right edge and append that number. Some move appends 1.

The difficulty is that the first entry can still decide a move long after
it was written. The proof uses that difficulty. When two long matching
histories produce different answers, one of them must contain a large
repetition. Its size and position constrain where another disagreement
can occur. Eventually these constraints contradict each other.

The proof has two changes of scale. First we read the original entries,
then we read journeys between particular recurring words. In one difficult
case we finally count where those journeys get their earlier copies.

| What to track | Question | Where it leads |
| --- | --- | --- |
| Integer entries | How far back must a disagreement reach? | A long cube on the side that writes 3 (§§1–2). |
| Recurring words | How large can a word be if every ending square copies it intact? | Descent on a circle, then a maximal pair of markers (§§3–4). |
| Journeys | Can each marker be visited twice in succession? | Forced cycles in H1 and preference comparisons in H2 (§§5–6). |
| Sources of copies | How many assignments can span the same cut? | Two incompatible counts (§7). |

The guide works out several steps in full. Links lead to the interval
comparisons, case splits and finite certificates in Lean.

## 1. How far to the left must we look?

A **cut** is the space immediately before the next entry. A square at a
cut is an ending $UU$, a cube is $UUU$, and the period of this witness
is $|U|$. Other witnesses may have different periods. Write

$$
k(W)=\max\{r\ge 1\mid W=XY^r,\quad Y\ne\varnothing\}.
$$

The prefix $X$ may be empty. For example, the last two entries of
`2322 2322 2322` give a square of period 1. The three displayed groups give
a cube of period 4. No four copies fit, so the next entry is 3.

Only the seed is freely chosen. The vertical bar below separates the seed
from four outputs. Try computing the fifth output in each line.

```text
    2323 | 2223    → 1
23222323 | 2223    → 2
```

The two endings agree for eight places. In the second line the entire
word is `232223 232223`. In the first, checking periods 1 through 4
exhausts all possible squares. That is the whole difference.

The longer seed gives a more striking example on move 56. After 55 moves
the word is exactly three copies of a 21-entry block.

```text
232223232223222322322
232223232223222322322
232223232223222322322
```

Hide its first entry. The remaining 62 entries admit squares of periods
1, 3 and 21, and no cube. Restore it and the answer changes from 2 to 3.
The next four outputs are `3, 3, 2, 1`. Thus there are 58 moves **before**
the first 1. Move 59 writes it. [The example checker](../scripts/check_examples.py)
recomputes these displays from the two seeds.

A single example only rules out certain short memory limits. For the
proof, assume there is a seed that escapes forever. We will learn what
a disagreement costs on that hypothetical infinite word.

## 2. What can recur on an escaping word?

### There is a finite alphabet

Every output is at least 2. If an output had never appeared before, the
new final letter would have no earlier copy. The very next cut would have
no square and would produce 1. By induction every output belongs to the
finite seed alphabet. Write $M$ for the largest value occurring infinitely
often and pass far enough along the word that all outputs lie in $[2,M]$.

### A 2 must keep returning

Suppose that from some stage on every cut ends in a cube. Call the length
at that stage $L$ and let $p_i$ be the least period of a cube at the cut
$i$ steps later. The key comparison is

$$
p_i \le p_{i-p_i}\qquad\text{whenever }p_i\le i.
$$

To see the mechanism, step left by one copy of length $p=p_i$. If a
shorter cube of period $q<p$ ended there, its comparisons could be
transported to the original cut. When $3q\le 2p$, the shorter cube lies
entirely in the first two copies and simply translates right by $p$.
For a longer overlap, keep each comparison that already lies to the
left of the earlier cut. For the others, subtract $p$ from **both**
positions, compare them there, then move both back. The proof of [`descent`](../Curling/Orbit.lean#L182) handles the endpoints. Minimality of $p$
then gives the inequality.

Now step backwards until $p_j>j$. The three copies fit into $L+j$
places, so $3p_j\le L+j$ and $2p_j<L$. This bounds every $p_i$.
Choose the largest period $d$ that still occurs arbitrarily late.
At a sufficiently late occurrence of $d$, the previous cut $d$ steps
back must also have least period $d$. The inequality gives the lower bound
and all larger periods have disappeared. Each step back adds one more
copy to the same periodic ending. Start late enough and we get more than
$M$ copies, a contradiction. This proves [`two`](../Curling/Orbit.lean#L229).

There is also a uniform bound on the gaps between late 2s. Just after
a 2 is appended there must be a square. Its midpoint has a 2 immediately
to its left. The whole gap of non-2s immediately before the final 2 fits
in the last half, so it occurs one period earlier too. Repeating the
argument pushes a putative very long gap back into a fixed finite
initial segment. The same argument works for each recurrent letter
([`gap`](../Curling/Orbit.lean#L286)).

The curling number can rise by at most one in a move. Removing the last
entry from $r$ copies leaves $r-1$ full copies of a cyclic rotation at
the end. Hence every integer between 2 and $M$ recurs. Choose $B$ large
enough that every sufficiently late length-$B$ window sees them all.

### Where the seed ends matters

Four copies cannot contain a **generated** 2. Write the repeated block
as `ab2c`, allowing the letters here to stand for pieces. Just before the
corresponding 2 in the last copy one reads

```text
ab  [2cab] [2cab] [2cab]  | 2c
```

The rule would have required at least 3. If the specified 2 was in an
earlier copy, the corresponding one in the last copy is later and is
also generated. Nothing prevents a freely chosen seed from containing
four copies.

Consequently, two late cuts sharing their last $B$ entries agree on
every test that could force 4 or more. Such a test cannot cross their
most recent 2. At a disagreement the outputs are therefore **2 and 3**.
If the common ending has length $h$, every cube on the 3 side has
period $p$ with $3p>h$, or it would be visible on both sides.
See [`LocalRule.mismatch`](../Curling/Periods.lean#L222) and [`Actual.mismatch`](../Curling/Descent.lean#L104).

## 3. Finding blocks that a square must copy intact

Call a word of length $\ell$ **hard** if at every occurrence, every
square ending there has period at least $\ell$. Hardness concerns the
position of the midpoint of a square. The last half has room for the
entire word, so an identical copy ends at the midpoint.

Take `332`. A period-1 square would require equal last entries. A
period-2 square would require the first and last entries of `332` to
agree. Both fail. Even without seeing the preceding context, we know
that every ending square copies all of `332`. Also two occurrences of a
hard word cannot overlap. At separation $d<\ell$, their final $d$
entries would themselves form an ending square of period $d$.

We need the weaker hypothesis **eventually hard**, meaning the condition
holds at every sufficiently late occurrence. The threshold may depend
on the word. A first-occurrence argument now fails. The first copy
could have appeared before the threshold, when a short square was allowed.
The crucial result is a *single* upper bound for the lengths of all
recurrent, eventually hard words,

$$
K=\max\{100B,(M-1)^{300B}\}.
$$

Here $K$ bounds the size of a marker on an assumed infinite escape.
It gives no estimate of the wait for 1. See [`EventuallyHard`](../Curling/Markers.lean#L236),
[`cutoff`](../Curling/Wheel.lean#L971) and [`Actual.eventual_boundDirect`](../Curling/Protocol.lean#L121).


### Why the proof goes round a circle

Suppose we are given a recurrent word $U$ longer than $K$. The aim is
to find a late occurrence with a square of period **less** than $|U|$.
There are three distinct tasks.

**Get an observed circle.** Take a late occurrence of $U$ with a long
left context. For a fixed context length there are finitely many contexts,
so sufficiently late ones occur again. Follow two such occurrences to
their first disagreement. Permanent agreement would give a periodic
tail and hence arbitrarily large powers, contrary to the bound on
outputs. The 3 side has a cube covering the shared ending. Starting with
a context of length at least three times the length we want to keep
gives room for that ending inside a single turn.

One cannot simply join the two ends of an arbitrary block. The proof
chooses an earliest suitable covering cube. If a 3 inside the last turn
lacked its required shorter witness, the missing witness would supply an
earlier candidate. This is the point of [`Actual.lift`](../Curling/Descent.lean#L64).
The resulting circle has least circumference $Q$ and three consecutive
turns witnessed on the line. Its rule tests repetitions of period
strictly less than $Q$. A whole turn would make every position
automatically periodic.

**Check the seam.** A square on the original line might extend left of
the three copies. At first it is unclear whether every circular cut has
a square of period less than $Q$. Call a cut without one a *hole*.
The inherited rule already controls cubes and higher powers. The proof
uses the locations where shifted copies disagree, the bounded gaps
between 2s and the actual observations on the line to exclude a hole
on a sufficiently large circle. The technical comparison is
[`observed_holeless`](../Curling/Wheel.lean#L546). Its application, [`History.closed`](../Curling/Wheel.lean#L981),
requires both the circular rule and the evidence that this circle
occurred. This is where the large cutoff is used.

**Descend in circumference.** Assume $U$ remains hard on this circle.
An ending square copies $U$ intact. Follow the two copies to their
first disagreement in the circular word. They must differ because the
shift is less than its least period $Q$. The matching segment now
forces a cube on one side. If that cube had period less than $|U|$,
its overlap with $U$, possibly after shifting one turn, would already
exhibit a forbidden short square. This is [`Hard.period`](../Curling/Descent.lean#L150).

Extract a smaller circle from this cube. The construction carries along
an occurrence of $U$, and any shorter square on the new circle would
transfer back through the three copies. Thus hardness persists and the
new circumference $Q'$ satisfies

$$
|U|\le Q'<Q.
$$

This is [`Hard.descend`](../Curling/Descent.lean#L157). Continuing would give a strictly
decreasing sequence of positive integers. So there was a short square
after all. Finally [`Actual.late_completion`](../Curling/Protocol.lean#L85) transports such
a square back to the line **beyond any prescribed cutoff**. That last
quantifier is exactly what rules out eventual hardness.

### A useful failed shortcut

The [2,327-entry circle](../data/circle_2327.txt) has a square of period
at most 28 at every cut. It has no cube of period less than one circuit.
The very first cut precedes a 3. Its shortest square has period 19, with
root `2332232232322332232`, but there is no admissible cube to justify
that 3. This concrete word separates “a square everywhere” from the
generation rule. [Check all cuts and all periods](../scripts/check_circle.py).
The example plays no part in the Lean proof.

## 4. Turning maximality into a code for journeys

We need two recurrent hard words $A,C$ ending in 2, with all occurrences
of the two kinds disjoint. Call them **markers**. If values at least 4
keep returning, the argument produces `32` and `42`. In the binary case a
separate analysis of short patterns supplies a pair. See
[`Actual.wide_pair`](../Curling/Protocol.lean#L242) and [`Actual.binary_start`](../Curling/Protocol.lean#L341).

In the binary argument, suppose the required pair never occurs. Six
possible beginnings can then be ruled out by extending a recurrent word
until it contains a factor that supplies the missing pair. Four of these
calculations end at letter 67. They read [one cycle of 21 checks](../Curling/Binary.lean#L463)
from two different starting points and stop at letter 65. A cube of
period 21 forces a 3 at letter 66. The [recurrence argument for 2](../Curling/Binary.lean#L155)
then shows that the 67-letter word ending in 2 occurs arbitrarily late.

The distinction matters. The factor `3323` in one short case would
produce 1 as a seed on its own. Here it occurs inside a longer history
in which only 2 and 3 are being written. [`follow_checked`](../Curling/Binary.lean#L210)
proves that each specified extension recurs. An extension by 2 need
only occur arbitrarily late, even if other occurrences have a different
continuation.

### Which entries need to be binary?

The tempting way to use the binary case is to erase an old prefix through
the last exceptional letter. There is a simpler choice. Keep every entry.
After the last output greater than $M$, choose a stage $z$ at which the
rule outputs 2. Take as our new seed the entire word $T=S_{z+1}$.
At stage $i$ from $T$ we see exactly $S_{z+1+i}$. In particular the new
orbit has the same witnesses, even ones reaching back into the old seed.

There are two different bounds in play. Some global upper bound on
outputs suffices to prove that 2 keeps returning. The recurrent maximum
$M$ controls which letters must appear in every sufficiently long window.
They need not agree. The generalized [window lemma](../Curling/Orbit.lean#L338)
uses the first bound to find a 2, then a later $M$. Since an output
can rise by at most one, every intermediate value appears between them.
The gap lemma makes the window uniform.

In particular there is a recent generated 2 before every new decision,
starting with the 2 at stage $z$. A power forcing 4 or more cannot
cross this 2. The [short-witness argument](../Curling/Orbit.lean#L390)
therefore controls the high outputs without imposing any condition on
the letters of $T$. Also $M\ge3$, since three consecutive 2s force at
least 3. This gives [one preparation for every seed](../Curling/Orbit.lean#L535).
Only the [choice of the first marker pair](../Curling/Termination.lean#L34)
distinguishes $M=3$ from $M\ge4$.

There is one more issue with early exceptions. The proof moves the
origin past the exceptional occurrences of words of length at most $2K$.
There are only finitely many such words. Moving the origin must preserve
the square and cube tests on the subsequent history, including tests
that used to straddle the origin. This is proved by
[`Actual.recropDirect`](../Curling/Protocol.lean#L43) and [`Actual.stableDirect`](../Curling/Protocol.lean#L135).
It lets us compare a pair with competitors whose hardness and separation
have only been established sufficiently late.

Choose a pair maximizing $|A|+|C|$. The bound from Section 3 makes this
possible. Now read from an $A$ through the **first** following $C$,
including both markers. Keep only journeys recurring arbitrarily late.

1. Each journey is hard. If an ending square had period shorter than
   the journey, hardness of $C$ would put a full $C$ at its midpoint.
   It would either overlap the initial $A$ or be an earlier arrival.
2. Two overlapping journeys in this direction must end at the same
   $C$. With distinct endpoints the earlier $C$ causes the same
   obstruction for the other journey.
3. Thus any two journeys which are not suffixes of one another could
   never overlap. They would be a new pair of hard words with larger
   total length. That contradicts maximality.

The conclusion, [`BestPair.chain`](../Curling/Markers.lean#L139), is stronger than a bound
on journey lengths. Align all their right ends and the shorter ones
are literally endings of the longer ones.

```text
A  u  A  v  A  w  C
      A  v  A  w  C
            A  w  C
```

Here $u,v,w$ denote fixed pieces of the original word. Counting the
remaining visits to $A$ determines which suffix we are reading.
The same argument runs from $C$ to $A$. We can now reason about
counts and lengths, with a way to recover actual equalities of words.

Read the successive markers while ignoring the intervening letters.
In **H1**, one marker, say $C$, never occurs twice in a row sufficiently
late. It still occurs infinitely often. In **H2**, both $AA$ and $CC$
occur arbitrarily late. The formal split is [`Actual.protocol`](../Curling/Protocol.lean#L318).
These are the station cases of [R3](R3_MAP.md).

### A common overlap argument for H1 and H2

In either case we sometimes know the beginning of a periodic pattern of
return labels, with one exceptional symbol at position zero. Suppose the
proposed period is $h$. How much of the pattern could a competing copy
with a different period $p$ cover?

Consider this example with $h=3$. We have read eight labels, including
the exceptional $X$. The last three we see are $A,A,B$.

```text
index   0   1 2 3   4 5 6   7
label   X | B A A | B A A | B
```

The label $A$ occupies two places in each cycle. The $B$ at position 7
has only one possible place. Its partner at position 4 fixes the phase.
The general argument explains why a comparison staying inside the
periodic part must find such a label.

Write $d_0,\ldots,d_{n-1}$ for the visible prefix. The
[comparison conditions](../Curling/Returns.lean#L944) have $p\ge2$,
$r\in\{0,1\}$ and $2p\le n+r$. The flag $r$ accounts for a clipped
copy. We know $d_i=d_{i+p}$ whenever
$n+1+r\le i+3p$ and $i+p<n$. In both [H1](../Curling/Traces.lean#L1242)
and [H2](../Curling/Projection.lean#L376) the actual return code is
cube-free. In particular, three consecutive labels cannot all be equal.

Assume $3\le h$, $n\le3h$, and that every label except possibly one,
$W$, fixes the phase. More precisely, for $0<i<i+p<n$, a match
$d_i=d_{i+p}\ne W$ implies $h\mid p$.

* **Internal comparison.** If $3p\le n+r$, each of the last three
  positions has a [partner](../Curling/Returns.lean#L1013) at distance
  $p$ with both indices positive. Use the partner on the right if it
  fits. Otherwise use the one on the left. At least one of the three
  labels differs from $W$, so $h\mid p$. Since $0<2p\le3h+1<4h$,
  we get $p=h$.
* **Comparison reaching the start.** If $3p>n+r$, the copy equation
  at zero gives $d_0=d_p$. When $d_0$ is unique this is impossible.
  In general the exception matters. The prefix $A,B,A$ with $p=2$ and
  $r=1$ compares only the two $A$'s. It leaves the $B$ uncovered.

Thus [`Test.cover`](../Curling/Returns.lean#L1027) gives a sharp
[last-position rule](../Curling/Returns.lean#L1051) when $d_0\ne d_p$
and $n<3h$. Then $3h\le n+r$ forces $n=3h-1$ and $r=1$. The
[Lean examples](../scripts/Coverage.lean) check both prefixes above
and show why the prohibition on three equal labels is needed.

In H1 this removes the separate case analysis for [two placements of
the low labels](../Curling/Traces.lean#L2720) in groups of three.
In H2 the [six-letter](../Curling/Mixed.lean#L458),
[seven-letter](../Curling/Mixed.lean#L3180) and [variable-length](../Curling/Mixed.lean#L2941)
patterns use the same argument.

**Why only one exceptional label?** In `X | A B A B C | A B A B` the
cycle has length five. The last four labels allow a clipped comparison
at distance two. Neither $A$ nor $B$ fixes the phase, and the comparison
misses $C$. The [partner argument](../Curling/Returns.lean#L1013) still
applies when we can identify a particular position inside the overlap.
This example only concerns the local comparison conditions.

### What survives a change of labels?

Here are three of the short cycles, written from a label $R$ that
occurs once per turn. Letters in each row record only equality.
The seventh letter $D$ is present only in the longer version.

| Case | Cycle | Equal neighbouring pairs, including the join |
| --- | --- | ---: |
| [H1, high turn](../Curling/Maximum.lean#L2176) | `R A B A B A [D]` | 0 |
| [H1, final turn](../Curling/Cycles.lean#L1414) | `R A B A B B [D]` | 1 |
| [H2, one switch](../Curling/Mixed.lean#L458) | `R A A B A A [D]` | 2 |

The last column is invariant under rotations, reflections and bijective
renaming. This separates the three patterns even before order comes
into play. The two H1 rows share a useful feature. While $A$ and $B$
are both ambiguous, the last $R$ is never more than seven places
from the exclusive endpoint $n$.

Consider an internal comparison before three full turns. If its shift
$p$ is at least three, the compared positions cover the final
$3p-1-r\ge7$ letters. This includes that $R$, and a partner of $R$
forces $p=h$. Equivalently, if $p\ne h$ and the last $R$ is at $k$,
then $k+3p\le n+r\le k+8$. Hence $p=2$ and the final four letters
must be $U,V,U,V$. This is [`Test.shortSquare`](../Curling/Maximum.lean#L2024).

The first row admits `ABAB` and `BABA`. Its clipping rule rules out
both clipped copies, leaving $n-k=6$ and $r=0$. The second row admits
only `ABAB`, leaving $n-k=5$ and $r=1$. The third admits neither.
The [small enumeration](../scripts/check_cycle_symmetries.py) checks
the copy equalities over every phase before imposing the extra clipping
rules. The Lean proofs derive the bounds directly.

**How sharp is seven?** Write $g=n-k$, counting the label at $k$
itself. A [general bound](../scripts/Coverage.lean#L18) for a shift
other than $h$ is $3p\le g+r$. Thus $g\le4$ excludes every such
shift, while $g\le7$ leaves at most $p=2$. At $g=8$ the prefix
`5 | 1 3 4 2 3 4 2 3` admits $p=3$ and $r=1$. The last seven
letters miss the unique 1 by one place.

In fact [equality is attainable](../scripts/Coverage.lean#L51) for
every $p\ge2$ and either flag, even with the H1 inequality in §5
imposed on the entire visible prefix. Take $h=3p-r$, put $p+2$ at
position 0 and 1 at position 1, then use $2+((i-1)\bmod p)$ at
positions $2$ through $h$. Repeat positions 1 through $h$ cyclically.
The comparison starts at 2, so it just misses the 1.

To check the inequality, suppose a triple comparison of shift $q$
starts at $a$ and agrees except possibly at its first letter.
It cannot start at 0, since the 1 would have to repeat inside the turn.
Equality at $a+1$ and $a+q+1$ implies $q\ge p$ by the distinct residues.
The bound $a+3q\le h+1$ now forces $a=1$. The initial 1 is strictly
smaller than the compared letter, as required. This construction concerns
finite comparison tests only. It makes no claim of realizability as a
curling orbit.

## 5. H1 — one marker is isolated

**Task.** Exclude every infinite sequence of return lengths between
consecutive visits to $C$.

Since $C$ is isolated, the first stretch from each $C$ to the next $A$
is fixed. Move all measuring cuts forward by the same amount, to just
before the final 2 of that $A$. Distances between cuts are unchanged.
Now a shorter return is a suffix of a longer return. Write $s,a$ for
single length labels and $X$ for any finite list of labels, possibly empty.
The following inequality is the useful form of the prohibition.

$$
\boxed{\quad s\,X\ \ a\,X\ \ a\,X\quad\Longrightarrow\quad s<a.\quad}
$$

Indeed, if $s\ge a$, trim the excess from the beginning of the first
return. The three groups then spell three identical blocks in the
original word, ending just before a generated 2. This is impossible.
The [choice of cuts](../Curling/Returns.lean#L129) is essential to the
[inequality](../Curling/Traces.lean#L842).
A cube in a compressed description would mean little if it ended at
the wrong place in the original word.

The inequality also explains why we cannot reverse all the arguments
above. With $X$ empty, `1 2 2 3` passes the test, whereas its reversal
`3 2 2 1` would require $3<2$.

**A two-length exercise.** Suppose the only late labels are $S<L$.
There is no $SS$, since any preceding label would violate the
inequality with $X$ empty. There is no $LLL$. An occurrence of $SLS$
would have to be flanked by $L$ on both sides. Including one earlier
label gives $s\,L\ S\,L\ S\,L$, impossible with $a=S$ and $X=L$.
Thus every late window of three labels has exactly one $S$. Sliding
the window one place forces the incoming and outgoing labels to be
equal. The tail has period three and soon contains a cube.

**What changes for many lengths?** The actual proof has to *derive*
a short cycle. It compares continuations in the original integer word.
Let $m$ be the greatest recurrent return length and let $z$ be the
length selected by the lexicographically first recurrent return.
These are different orderings. In particular, nothing says that $z$
is the smallest integer label.

The proof excludes $z=m$. Starting with a recurrent $m,z$ and
following the preferred continuation exposes a first rise to $v>z$.
To compare two competing continuations, we need an occurrence of $v$
past a given cutoff. [Recurrence of $v$](../Curling/Maximum.lean#L1261)
gives just that, whether $v=m$ or $v<m$. We can therefore [locate the
first differing piece](../Curling/Maximum.lean#L856) and [trace the
intermediate labels](../Curling/FirstRise.lean#L189) in one argument.

The case $v=m$ takes four separate arguments about terminal pairs,
lower jumps and intermediate or steep configurations. They use
comparisons of rotations and of copies cut by a return boundary.
See [`firstRise`](../Curling/Routes.lean#L2410), [`noLast`](../Curling/Maximum.lean#L3334) and the
[four subsidiary cases](R3_MAP.md).

This leaves $z<v<m$. At a doubled $v$ the relevant next label $b$
can only be $m$ or a fixed value below $z$ ([`finalTwo`](../Curling/Cycles.lean#L772)).
Further comparisons force one of two repetitions.

```text
b = m      look backwards from m      [m z v z v v] m
b < z      look forwards from m       [m z v z v v b] m
```

The brackets mark one whole return to the label $m$. They cover six
or seven **journeys**, each of which may contain many integers. In
the backward case start at an occurrence of $m$ late enough for three
backward steps. In the forward case just iterate. Three identical
groups violate the boxed inequality with $s=a$.

Why do the periods six and seven admit a common proof? Write $P$ for
the period and number the positions from zero. Allow one exceptional
initial label. The periodic part starts at position 1, and its first $m$
is at position $d$. Suppose the observed word first differs from the
predicted one at position $n$. The [comparison of overlapping copies](../Curling/Cycles.lean#L1414)
leaves two possibilities for a competing copy of period at least two.
A clipped copy of period two can reach the second $v$ in the final $vv$,
which the [local transition rule](../Curling/Cycles.lean#L1264) handles.
The boundary case has $n=3P-1$ and $d=P-2$. Then position $n-1$ is
$d+2P$, an $m$. In precisely these cases we already know that $m$
must be followed by $z$, so [the supposed difference vanishes](../Curling/Cycles.lean#L1532).
This accounts for both offsets, 4 and 5, in the same calculation.

See [`noSix`](../Curling/Cycles.lean#L1747), [`noSevenEnd`](../Curling/Cycles.lean#L1203) and the short assembly
[`Isolated.no_isolated`](../Curling/Termination.lean#L18).


## 6. H2 — both markers can repeat

**Task.** Exclude every possible ordering of the two continuations in
each direction, even though neither direction has a fixed first trip.

From an occurrence of $A$ the next marker could be another $A$ or a $C$.
Compare the actual words along those trips. At their first disagreement
one side writes 2 and the other 3. Call the side writing 2 *preferred*.
The proof shows that the preference is consistent sufficiently late.
Do the same starting at $C$. Preferences describe the order of words
seen on a hypothetical orbit. A given seed still determines every move.

| Preference after $A$ | Preference after $C$ | What rules it out |
| --- | --- | --- |
| Stay | Stay | Comparing the repeated visits forces at least one switch ([`one_switch`](../Curling/Switch.lean#L86)). |
| Switch | Stay | The one-switch argument splits into upper and low exits ([`Both.oneSwitch`](../Curling/Cycles.lean#L55)). |
| Stay | Switch | Exchange $A$ and $C$ in the preceding argument. |
| Switch | Switch | Compare the maximum run lengths in the two directions ([`noSwitchPair`](../Curling/Certificates.lean#L1943)). |

There are four leaves in the H2 submission. Symmetry identifies the two
mixed rows of this table, then the upper and low exits receive separate
proofs.

Here is one example of how the proof avoids checking similar words
separately. In a case with unequal run bounds, [six short lists of run
lengths](../Curling/Projection.lean#L2456) have the form $2^a\,1\,2^4\,m$
with $0\le a\le5$ and $m>2$. Here powers denote repetition. Could the
first $q$ entries agree with the next $q$, as far as both lists extend,
for an even $q$ between 4 and the length minus one? For $q=4$ the lone
1 would match a 2. For $q\ge6$ the final $m$ would match an initial 2.
This rules out every such comparison in all six lists.

### When both prefer switching

Focus on the subcase in which both maximum run lengths are two.
Encode a return from $A$ to $A$ by how many $C$ markers intervene.
For instance, `2 1 0` spells `A C C A C A A`. Zero means that two visits to
$A$ are consecutive. The two run bounds keep this alphabet to $0,1,2$.

**Why we can start again.** Suppose a finite word of counts occurs arbitrarily
late. It has at least one next count that also occurs arbitrarily late
after it. Among those continuations, choose one of least price in the
ordering already proved for the return words. Repeat until the word has
36 counts. The [extension lemma](../Curling/Certificates.lean#L1833)
checks the price condition only on the newly chosen counts. It would be
incorrect to require a previously observed seed to have made those choices.

Every factor of the resulting word also occurs arbitrarily late. Choose
one such factor and repeat the argument. We lose the old context when
we do this. In particular, two successive windows need not be parts of
one longer observed stretch. That is enough because the
[overlap theorem](../Curling/Certificates.lean#L1457) concerns two
**recurrent** rigid words. It never asks them to occur side by side.

**Eight possibilities.** A count of 2 recurs. Starting there, the
[kernel check](../Curling/Certificates.lean#L1309) proves that every word
selected by the procedure belongs to [this list](../Curling/Certificates.lean#L1299).
The table gives the next seed, in list order. A shift keeps just the last
35 counts and applies the extension lemma again.

| Initial candidate | Recurrent factor | Shifts after growing the factor to 36 | Reason for rejection |
| --- | --- | ---: | --- |
| 1, 2 | `020`, `02120` | 2 | Two incompatible rigid words |
| 3, 4 | `010` | 1 | The last 35 counts have no legal continuation |
| 5, 7 | `012` | 0 | No continuation reaches 36 |
| 6, 8 | `201102`, `202` | 1 | Two incompatible rigid words |

For example, in candidate 1 the first rigid word has 30 marker letters.
It starts one letter into the spelling of 15 counts beginning at
zero-based position 12. Restart at `020`, at position 23. Extend it and
shift twice. The last window supplies a rigid word of 35 letters, starting
one letter into the spelling of 17 counts at position 19. Each possible
overlap in either order forces some position to be both $A$ and $C$.
This would give a pair of markers with larger total length than the
maximal pair. [The Lean proof](../Curling/Certificates.lean#L1858)
checks both coordinates and all eight exclusions.

Candidates 1, 2, 6 and 8 use just one pair of rigid words up to an
exchange of $A$ and $C$. The [two pairs](../Curling/Certificates.lean#L1490)
are bitwise complements at lengths 30 and 35, including leading zeros.
Their positions in the corresponding windows still need separate checks.

**What the bound measures.** The original calculation used one window of
65 returns. At 64 two candidates still pass its overlap test. The revised
argument uses several windows, each of length at most 36. This measures
the longest history needed in this branch. It gives no bound on the number
of moves until a 1 appears or on the total number of checks.

A useful test case is the periodic repetition of `212120110110`.
Up through length 35, every phase satisfies the order test, every
shorter factor admits a legal next count on the cycle, and the ten rigid
words found across the windows are mutually compatible. At 36 each phase
contains a cube. A [separate Lean check](../scripts/Window35.lean) and
an [independent Python check](../scripts/check_return_windows.py)
reproduce these observations. This is a limitation of those local tests.
The periodic word is an artificial sequence of counts, with no claim
that an actual orbit realizes it.

Would the same test detect it sooner when run from the other marker?
Expand each count $j$ to $AC^j$. One full turn, split at its midpoint,
reads

```text
A C C A C A C C A C A C
C A A C A C A A C A C A
```

Moving twelve letters forward exchanges the markers. Counting the $A$'s
between successive $C$'s from the first $C$ gives `011011021212`,
a left rotation of the original counts by five. Both
[identities](../scripts/Window35.lean#L47) hold exactly. Applying
the same count tests independently in both directions at every phase
therefore gives the same windows. This leaves open the possibility of
a stronger condition involving both directions at once.

### When only one direction prefers switching

Two low-exit arguments follow the same path after different initial
segments. Write $W$ and $D$ for the labels of returns with two and one
intervening markers, respectively. Five of the seven moves follow from
the path and the common low-exit hypotheses. Each argument only has
to show that $WD$ leads to $W$ and $DWW$ returns to the start of the
path. [These seven moves](../Curling/Switch.lean#L1897) then
[determine the next label](../Curling/Switch.lean#L1820) at every phase.

Here the hard part is to account for disagreements that may reach into
an arbitrarily remote past. A 3 at a fork requires a cube. Following a
copy of the fork backwards can identify an earlier return. There are
two things to prove before we can count these earlier returns. A cube
can start partway through a return, and two apparent explanations
might try to use the same earlier return.

For example, one low-exit configuration has four types of return from
$A$ to $A$. In this configuration `J, D, W, N` record respectively
$0,1,2,3$ intervening $C$ markers. The `J` and `D` cases require an
earlier source. The other two can serve as their own sources.
The enforced adjacency of `D` and `N` is one of the extra constraints
used in proving that these assignments do not collide. See
[`sourceJ`](../Curling/Switch.lean#L2162), [`sourceD`](../Curling/Switch.lean#L2191), [`Bill.unique`](../Curling/Switch.lean#L2052) and
[`four`](../Curling/Mixed.lean#L3764). Different subcases require different comparisons.
The following counting lemma explains why this effort pays off.

## 7. Counting arrows across one cut

The setting now involves just a sequence $x_0,x_1,\ldots$ on $s$
symbols and a source map $f$. The concrete proof must establish all
three hypotheses on a tail starting at $N$.

* No nonempty block occurs three times consecutively on that tail.
* For $t\ge N$ we have $0\le f(t)\le t$. Distinct targets have distinct
  sources. A self-assignment is permitted.
* For each $d$ there is a $k$ with the following property. At two
  positions at least $N+k$, if both source distances are at most $d$
  and their previous $k$ symbols agree, the current symbols agree.

The first condition follows by decoding repeated journeys and aligning
their end with a generated 2. The third is a conditional statement
about pairs of short arrows. The observer need not know the length of
an arrow from its preceding symbols. See [`Coding.noCube`](../Curling/Returns.lean#L892),
[`Flow`](../Curling/Markers.lean#L607) and [`LocalRule`](../Curling/Markers.lean#L758).

Draw the arrow $f(t)\longrightarrow t$. Put a vertical line just before $a\ge N$.

**At most $N$ arrows cross the line.** There are $a$ possible sources
on the left. The $a-N$ targets from $N$ to $a-1$ already use that many
distinct sources there. This leaves at most $N$ for all targets on
the right. In particular an arrow pointing to itself uses one place
without crossing anything. This is [`cut_bound`](../Curling/Markers.lean#L610).

**Long arrows must end in every sufficiently long interval.**
Fix $d$, take $k$ from the third condition and set $D=s^k$. Suppose
all arrows ending in an interval of length

$$
L(d)=k+3D+1
$$

have length at most $d$. Among the first $D+1$ consecutive windows
of length $k$, two are equal. Their separation $p$ lies between 1
and $D$. The short-arrow rule forces the next two symbols to agree,
then the next two, and so on while both positions remain in the
interval. If the first two windows start at offsets $i<j\le D$,
then $i+3p=j+2p\le3D$. There is room for a cube. This proves
[`long_of_local`](../Curling/Markers.lean#L761).

**Make the crossings simultaneous.** Arbitrarily long arrows alone
would not be enough. They could be disjoint. Take $N+1$ adjacent
intervals of length $L(d)$ and select a long arrow ending in each.
At most $N$ cross the left boundary of the union. One arrow therefore
lies wholly inside and has at least $d$ positions strictly between its
endpoints.

Set $R_0=1$ and $R_{j+1}=(N+1)L(R_j)$. Start with a late interval of
length $R_{N+1}$. The preceding construction gives an internal arrow
whose interior contains an interval of length $R_N$. Repeat inside
it. After $N+1$ steps a line through the innermost interval intersects
all $N+1$ arrows, contradicting the upper bound.
This is [`finite_width`](../Curling/Markers.lean#L726).

That contradiction closes the configurations admitting such a source
map. The other return arguments complete the case split.
[Termination.lean](../Curling/Termination.lean) is short enough to read
in full. It assembles the isolated and repeating cases, applies the two
ways of obtaining a starting pair, and returns to the original integer list.

## 8. What else follows?

**Arbitrarily late ones.** Restart at the word present after $N$ moves.
The theorem supplies a stage $j$ for that word. Determinism gives a 1
at stage $N+j$ of the original orbit. This works even when the seed
already contains 1. See [`curling_number_one_often`](../Curling/Termination.lean#L50).

**A uniform bound for each seed length.** Fix $n>0$. There are infinitely
many integer seeds, and replacing their entries by arbitrary new names
can change the dynamics. A seed letter equal to a future output must
still compare equal to that output. The finite-trace argument finds
enough names while preserving those comparisons.

For an output $r\ge2$ before the first 1, let $E(r)$ count distinct
seed letters outside $[2,r-1]$. Then

$$
r+E(r)\le n+1.
$$

If the last copy of a witnessing block starts in the seed, the first
letters of all $r$ copies lie there and are equal. At most $n-r+1$
distinct seed letters remain possible. Otherwise the last copy starts
at an earlier output $q$. The preceding $r-1$ copies show $q\ge r-1$,
and $q$ is itself a seed letter because the orbit has survived. The
function $u+E(u)$ is nondecreasing, and its values at $q$ and $q+1$
coincide because $q$ is removed from the count. Induction now gives
the inequality. This is [`budget`](../Curling/Uniform.lean#L141).

Keep the values from 2 through the largest output already appended.
Use the remaining names up to $n+1$ injectively for the other seed
letters. If no output has been appended, assign distinct names starting at 2.
The inequality guarantees enough names in the other cases. All equality tests
through the chosen cut are preserved ([`finite_trace`](../Curling/Uniform.lean#L306)).
There are at most $n^n$ candidate words on this alphabet. Take the
largest first hitting time on this finite family. If any integer seed
survived longer, its matching representative would survive longer
too. See [`uniform_by_length`](../Curling/Uniform.lean#L406).

**The sharp eight-entry bound.** The separate search in
[`length8`](../Curling/Eight.lean#L439) builds equality classes for the seed and tracks which
classes agree with actual outputs. The proof checks that the search
covers every eight-integer seed. It does not assume termination for
arbitrary lengths. The witness in [`first_at_58`](../Curling/Eight.lean#L550) realizes the
bound. Thus the long wait in Section 1 is as long as possible for
eight entries, even with negative or arbitrarily large integers.

For the exact scope of the five machine-checked statements, see
[the statement audit](STATEMENT.md). For the difference between the
original R3 files and the modular build, see [the source map](R3_MAP.md).
