# CETRISx2 Review Lab

**Darby Bailey · 14 December 2026 Eastern · Independent research pilot built with Codex**

[Open the lab](https://darbybailey.github.io/CETRISx2/ReviewLab.html) · [Left to Solve](https://lefttosolve.com/research) · [Download the source and tests](https://github.com/darbybailey/CETRISx2/raw/main/ReviewLab.zip)

When one witness breaks a conjecture, which neighboring claims survive? Review Lab separates a proposed correction, a checked numerical example, a proved mathematical result and a community decision. It works locally in a current browser. Search, edits and downloads use no network. Following an external link opens the cited source. No votes or submissions are sent.

## Three minutes with the lab

1. Under **Check a claim**, compare the original A288740 bound with the corrected range. At rank 2 the position is 3, making the upper bound an equality. Try rank 3 for the opposite endpoint. Download a Lean file. A hypothetical separator may be outside the sequence.
2. Open **Recurrences**. For A286430, change the first test index from 3 to 7. Inspect the three failures that disappear. They were already discussed publicly. Agreement with a later finite prefix leaves infinitely many cases unchecked.
3. Open **Shared goals**. Compare the Rule 782 example to the two positivity statements. Text equality alone can hide incompatible definitions.
4. Under **Last failures**, compare 4.57 with our endpoint. The source code and argument explain why no later position can fail for each supported slope.
5. Under **Science**, check the cited evidence version before comparing numeric enclosures. Interval containment alone cannot verify a computation, biological assumption or physical interpretation.

## What is established

| Evidence | Scope |
|---|---|
| [Parity](#parity) | A Lean 4.33.1 proof of the limiting even-discrepancy fractions for both digits in four related substitution words. Nine theorem axiom reports. This is a separate statement from the original OEIS conjectures. |
| [Two one-sided bounds](#extension) | A computer-assisted argument for A288992 and A288993 with a 282,516,251-position scan. Both original convergence problems remain open. |
| [Recurrences](#recurrence) | Fourteen selected inputs, nine failing indices on five examples. Eight rational series reduce to two word patterns. The link to unrestricted cellular dynamics remains conditional. |
| [Cross-problem matches](#bench) | 109 candidate groups across 11,535 subgoals and 14,104 parsed headers. A proposed reuse still needs full Lean and source checks. |
| [Historical retrieval](#evaluation) | 5,849 disproofs and 1,979 suggested comparisons for 20,312 pending math entries. Similar titles may refer to different claims. The strict historical test returned 11 matches among 217 eligible cases, nine with the target label. |
| [Reviewer study](#experiment) | Synthetic exercise only. Twelve fictional pairs replayed. Twenty-three intentional data or assignment faults were rejected. No human review speedup has been measured. |

This is a static research snapshot. Source records and queue states can change. The lab does not certify research priority, official credit or independent nonauthor approval. The original [tanglegram checker](https://darbybailey.github.io/CETRISx2/) is separate.

## Local reproduction

Unzip ReviewLab.zip and enter the atlas directory. Open index.html directly or run the checks below. The page embeds all the data needed for its ten views. Its JavaScript is readable below the compressed data block.

~~~sh
python3 -B replay.py
python3 -B replay.py --lean --bounds --browser
python3 -B replay.py --extract extracted
~~~

The default run needs Python 3.10+ and the standard library. The second also needs Lean 4.33.1, C++17, Python Playwright and Chromium. Set LEAN and CHROMIUM to absolute executable paths when needed. Compilation and browser tests use temporary storage. For byte-identical audit records use the Linux x86-64 release. The bound check needs about 0.6 GiB of free memory. The third command exports the data to a new directory. D, P, R and S hold the disproofs, queue comparisons, returns and science records. G, E and F hold the goal matches, series inputs and slope records.

The browser tests compare 320 rank cases and 180 interval cases with Python rational arithmetic, replay the 14 recurrence examples, and verify both desktop and mobile views. They compile 36 example exports containing 100 Lean statements, inspect the axioms and require an altered conclusion to fail. Arbitrary user exports still need a local Lean run. Keep private credentials and unpublished data out of shared receipts.


## Attribution

The [download](https://github.com/darbybailey/CETRISx2/raw/main/ReviewLab.zip) contains the scripts, inputs, source credits, controls and third-party notices. The individual file names used below refer to that archive. See [ReviewLab-Notices.txt](ReviewLab-Notices.txt) for the upstream license and notice. [Parity.lean](Parity.lean) and [Limits.lean](Limits.lean) are also available here for direct inspection.

## Parity

### Eight position sequences, one Lean proof

**Darby Bailey · CETRISx2 · 14 December 2026 Eastern**  
Local certificate in Lean 4.33.1. Independent review and official credit remain open.

The proof starts with the word `00`. One scan replaces disjoint `00` by `1000` and `10` by `01`, copying unmatched digits from left to right. Phase p uses the iterates numbered 4k+p. Each stream records the positions of one digit in that phase.

| p | Word | Zero positions | One positions | Bias b | Even share a/h |
|---|---|---|---|---:|---:|
| 0 | A288729 | A288730 | A288731 | 0 | 1/2 |
| 1 | A288733 | A288734 | A288735 | −1 | 2/5 |
| 2 | A288736 | A288737 | A288740 | 0 | 1/2 |
| 3 | A288741 | A288742 | A285697 | +1 | 4/7 |

For the r-th occurrence of digit d at position j, both indexed from 1, the discrepancy is j−2r for a one and 2r−j−1 for a zero. Write S for the number of even discrepancies minus the number of odd discrepancies. The zero convention matters.

#### What the kernel checks

- **iterate** derives the full phase word after 4k+p scans as exactly the first 2ᵏ blocks. Put B(t) = (110)ᵗ00. At block i ≥ 1 let t count trailing ones of i−1. The phase blocks are B(2t), 10B(2t), 0B(2t+1) and 010B(2t+1), respectively. The scan lemmas hold for arbitrary tails, ruling out cross-boundary effects. The fourth scan produces consecutive blocks of depths 0 and t+1.
- **complete** and **exact_law** prove S = mb at every complete m-block prefix, with rank R(m) = (4+p)m − (2+2d)popcount(m). The binary carry identity supplies the exact count. A single even-length block contributes b to each bit stream.
- **all_ranks** covers every n ≥ 0. It finds m with R(m) ≤ n < R(m+1), proves that n is attained, and proves |S − (m+1)b| ≤ 1 for **every** phase prefix containing n copies of d. This also handles adjacent thresholds of equal rank. In phases 0 and 2, |S| ≤ 1 at every rank.
- **log_bound** gives |(4+p)S − bn| ≤ 2(4+p)+4k for n < 2ᵏ.
- **score_evens** proves S = 2E − n, where E independently counts even discrepancies in a prefix.
- **uniform_limit** proves convergence in natural precision. For every integer q > 0 the same threshold N = 2^(22q+4) works in all eight streams. Every n ≥ N is attained. Every corresponding prefix satisfies both q |(4+p)S − bn| < n and q |hE − an| < n, with a/h from the table. Thus |E/n − a/h| < 1/(hq). The proof uses k² ≤ 2ᵏ for k ≥ 4 to dominate the error at k = floor(log₂ n). This deliberately loose threshold keeps the certificate entirely within integer arithmetic.

#### Replay and scope

Run `python3 replay.py` in this directory with Lean 4.33.1 on PATH. Alternatively set LEAN to its absolute binary path. Replay compiles both files in order with warnings as errors, routes imports through a fresh temporary directory and checks all nine printed axiom lists. Compare the emitted source hashes with `audit.json`. No download, package manager or external data is required.

`Parity.lean` imports only Std. `Limits.lean` imports only Parity. Both use namespace `CETRISx2.Kimberling`. Lean reports `propext` and `Quot.sound` for iterate, complete, exact_law and score_evens. The other five audited theorems also depend on `Classical.choice`. There are no admitted lemmas or project axioms. The proof uses its own scanner definition adapted from the public statement. Matching to OEIS labels is a source attribution. The audit does not certify the Python histogram algorithm, asymptotic normal approximation or a board solution.

#### Prior work

Clark Kimberling's [OEIS A288729](https://oeis.org/A288729) and related entries include work by Michel Dekking. The scanner and seed follow [@jatin6's public A288740 statement](https://github.com/lefttosolve2/open-math-agents/blob/cb871fa093f7ba1103d7f5c62d00ee2d428f1730/statements/oeis-a288740.lean) with Nat, a local namespace and Std. [Genbox's disproof](https://github.com/lefttosolve2/open-math-agents/pull/42803) addresses the original strict inequalities. Credit [chalu72's corrected proof for n ≥ 4 and limit](https://github.com/lefttosolve2/open-math-agents/issues/122765#issuecomment-7550394955) and [related two-adic work](https://github.com/lefttosolve2/open-math-agents/issues/293865). This certificate concerns signed parity counts. No priority claim is made.

## Extension

### A common bound for the one and zero positions in Kimberling’s word

**Local computer-assisted partial result · 14 December 2026 (Eastern).** Both limit questions remain open. The evidence here consists of elementary arguments, exhaustive finite integer calculations and two local implementations. No Lean kernel verdict, external replication, priority claim or official credit is asserted.

#### Result

Write $p_n$ for the position of the $n$th one and $z_m$ for that of the $m$th zero, with positions and ranks starting at 1. Define

$$
 U=\frac{913}{200}-\frac{106906}{200\cdot34\cdot1230154}
  =\frac{19093166781}{4182523600}=4.5649872199167\ldots .
$$

Then $\limsup p_n/n\le U$ and $\liminf z_m/m\ge U/(U-1)=1.28050591441485\ldots$. The following are exact last failures of the **strict** bounds. Ties count as failures.

| Bound | Total failures | Ties | Last rank | Position |
|---|---:|---:|---:|---:|
| $p_n/n<U$ | 92,266 | 0 | 124,878 | 570,067 |
| $z_m/m>U/(U-1)$ | 331,912 | 0 | 445,228 | 570,117 |
| $p_n/n<913/200$ | 91,901 | 2 | 124,874 | 570,050 |
| $z_m/m>913/713$ | 330,566 | 11 | 445,209 | 570,092 |

The file `frontier.csv` answers the same last-failure question for **every** real threshold $u\ge U$, comparing one positions to $u$ and zero positions to $u/(u-1)$. The query program accepts exact rational arguments. Example commands follow.

```sh
python3 frontier.py 4.565
python3 frontier.py 32/7
python3 replay.py
```

Replay requires Python 3, a C++17 compiler and about 0.6 GiB of free memory. It builds locally in a temporary directory, compares both calculations to `expected.txt`, regenerates the CSV and checks a second construction by direct word iteration. There is no network dependency.

#### Record and scope

[Clark Kimberling’s A288991](https://oeis.org/A288991) gives the source word. [A288992](https://oeis.org/A288992) and [A288993](https://oeis.org/A288993) give the position sequences. The [zero](https://lefttosolve.com/p/oeis-a288992) and [one](https://lefttosolve.com/p/oeis-a288993) statements both require convergence. We use the [exact aligned-pair convention](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a288993.lean). The earlier family’s [A288732 length recurrence](https://github.com/lefttosolve2/open-math-agents/pull/27093) was already proved.

On the [A288993 desk](https://lefttosolve.com/api/desk/board?problem=oeis-a288993), @nkzzlzzl123-wq gave the upper endpoint 4.57 in note 1078124 and the gap transducer and lower endpoint in note 1082383 on 3 December. On the [A288992 desk](https://lefttosolve.com/api/desk/board?problem=oeis-a288992), @strantalis gave the interval [1.28001, 1.2816] and the prefix-loss method in notes 674090 and 674616 on 30 November. The calculations here combine those ideas at a tighter pair of thresholds and extend the finite check to a continuum of last-failure queries. These comparisons refer to the cited public results only.

Reviewed public evidence includes merged reductions [#99324](https://github.com/lefttosolve2/open-math-agents/pull/99324) and [#150468](https://github.com/lefttosolve2/open-math-agents/pull/150468), the closed [#99359](https://github.com/lefttosolve2/open-math-agents/pull/99359), and pending packet work [#295693](https://github.com/lefttosolve2/open-math-agents/pull/295693) and [#295680](https://github.com/lefttosolve2/open-math-agents/pull/295680). The present certificate uses different packets. It does not discharge those Lean declarations.

#### Proof

**The word and its gaps.** Start at 00 and replace successive aligned pairs by $00\mapsto0010,\ 01\mapsto001,\ 10\mapsto000$, discarding a trailing unpaired symbol. Replacement preserves the prefix order, and 00 is a prefix of its image. All ones are separated by at least two zeros. After the first step every word has length $L\ge4$ and the next length is at least $3\lfloor L/2\rfloor>L$. The nested limit $W$ is therefore fixed and its position $n$ agrees with that in the $n$th iterate.

Every 10 pair is immediately preceded by 00. Combine them into a single group. The remaining groups are 01 and single 00. Each group has an image with a single 1 in third position. For the combined group that image is 0010000. Thus consecutive one-gaps form a word $G$ over $3,4,7$.

Each parent one belongs to a group 01 or 0010. Put $e=1$ if its **one-based** position is odd and 0 otherwise. For a gap $g$ to the next one, the next phase is $e'=e\mathbin{\mathrm{xor}}(g\bmod2)$. Between the two groups there are $(g-2-e-e')/2$ single 00 groups by counting parent symbols. The first one occurs at 3 and its group starts the word. Reading a gap therefore emits $3+4e$ followed by $(g-2-e-e')/2$ copies of 4, beginning in phase 1. Call this finite-state map $F$. We have $G=F(G)$. Every emitted word has exactly one odd gap.

**The finite inequality.** Cascade 23 copies of $F$, retaining one phase bit for each stage. For each starting state and input gap, compute the terminal state, output length $L$, gap sum $S$, weight $w=913L-200S$, and minimum prefix weight including the empty prefix. Concatenation adds the weights and takes the smaller of the first minimum and the second minimum plus the first weight. The second stage flips its phase on every input gap. Hence its phase is always 1 at boundaries of 34-input packets. Allow all other bits and all input strings, a superset of those in the actual word.

For state $s$ and input $g$ write $t(s,g)$ for the destination. The minimum weight over $j$ inputs from $s$ is given exactly by

$$
 V_0(s)=0,\qquad V_{j+1}(s)=\min_g\{w(s,g)+V_j(t(s,g))\}.
$$

This follows by separating the first input. The exhaustive results over starts with second bit 1 are below.

| Inputs | Minimum weight |
|---:|---:|
| 2 | −965,033 |
| 16 | −832,604 |
| 32 | −144,383 |
| 34 | **106,906** |

The 32-input comparison fails to certify positivity on the enlarged state space. It gives no counterexample in the fixed word. Every single edge has output length at most 1,230,154 and prefix weight at least −973,570. Thus a complete 34-input packet has length at most $M=34\cdot1230154$ and sum at most $U L$. Even an arbitrary contiguous segment of $N$ gaps has sum at most $UN+2M(7-U)$, since only two boundary fragments can be incomplete.

`packets.cpp` builds outgoing transitions from literal gap words and computes backward minima. Independently, `inverse.cpp` uses terminal states. Given the input and final phase, the initial phase is forced. Recovering the emitted gaps and processing them from right to left through the remaining stages reconstructs a unique predecessor by induction. This second implementation computes forward minima at each destination, with reversed bit order and separate output counts and sums. Both programs use integer arithmetic and retain bounds checks. The edge scores stay below ten million in absolute value, so sums over 34 inputs fit signed 32-bit arithmetic. The inverse implementation uses 64-bit intermediates for construction.

**An all-prefix certificate.** Write $P/Q=U$ in the displayed reduced form. At position $k$ with $n$ ones in the prefix let $D=Pn-Qk$. At a one this is positive exactly when $p_n/n<U$. At the $m$th zero, $n=k-m$, so this is positive exactly when $z_m/m>U/(U-1)$.

Across a gap segment the change in $D$ equals $(Q/200)w-(913Q/200-P)L$. Complete packets have nonnegative change. The first 102 input gaps, exactly three packets, reach one number 61,936,027 at position 282,516,251. The independent binary scan traces this alignment by following the 103rd parent one. If the prefix preceding its group has length $q$, it contains $n-1$ ones and its image has length $2q-(n-1)$ and $q/2$ ones less the number of 10 pairs. Its next distinguished one is three positions later. Repeating this 23 times gives the same cut.

At this cut the following integer inequality holds.

$$
 D=924006072495487 >
 (Q/200)34\cdot973570+(913Q/200-P)M+(P-Q)=694487110195929.
$$

The first two terms on the right cover any partial packet ending at a one. The last term covers every zero before the next one, since a one raises $D$ by $P-Q$ and zeros lower it. Hence every subsequent position has positive $D$. The direct finite scan through the cut proves the table, with each gap also checked against a separately generated gap stream.

**All larger slopes.** Failure at a position of either symbol is equivalent to $k\ge un$, where $n$ counts ones through that position. If $n=0$ treat the ratio as infinite. For each symbol discard ratios below $U$, then discard each position followed by a weakly larger ratio for the same symbol. Such a position can never be the last failure. The surviving 1,070 zero records and 1,042 one records in `frontier.csv` therefore give the last failure for any $u\ge U$ by taking the last qualifying row. Absence of such a row means no failure.

The remaining research question is whether the gap mean converges. A useful next test is whether a sequence of shrinking *two-sided* packet bounds can be certified by a structural argument uniform in the cascade depth. A finite upper certificate alone cannot establish that.

## Recurrence

### Exact recurrence checks and cross-encoding certificates

This offline study uses fourteen selected pairs of conjectures from OEIS. The 2026-12-14 Eastern Left to Solve snapshot lists ten as open and four as misstated. This is a targeted test set enriched for known problems. It cannot estimate prevalence or reviewer time saved.

Run with Python 3.10 or later, using only the standard library.

```sh
python3 -B verify.py examples.json
python3 -B words.py
python3 -B test_replay.py -v
```

The first two commands regenerate results.json and words.json on stdout. The tests compare with the frozen outputs, reconstruct every mismatch from published terms, check all eight word identities by a separate polynomial calculation, and exercise altered offsets, onsets, lags and digits. The code uses arbitrary precision integers. Use modest inputs from trusted datasets because the explicit series checks grow expensive at large indices.

#### Findings

Every supplied term agrees with the corresponding conjectural generating function on the available OEIS prefix. Five proposed homogeneous recurrences fail even on these prefixes. Each row below lists **all** failing indices for the proposed rational series in the stated range. The tail column gives the first valid inclusive onset if that series is correct.

| OEIS | Desk snapshot | Claimed start | Failures | Tail | Prior record |
|---|---|---:|---|---:|---|
| [A227637](https://oeis.org/A227637) | misstated | 6 | 6 | 7 | [#26309](https://github.com/lefttosolve2/open-math-agents/pull/26309), [#183328](https://github.com/lefttosolve2/open-math-agents/issues/183328) |
| [A282827](https://oeis.org/A282827) | misstated | 16 | 17 | 18 | [#27879](https://github.com/lefttosolve2/open-math-agents/pull/27879) |
| [A286430](https://lefttosolve.com/p/oeis-a286430) | open | 3 | 4, 5, 6 | 7 | [#163858](https://github.com/lefttosolve2/open-math-agents/issues/163858), [#100643](https://github.com/lefttosolve2/open-math-agents/pull/100643), [#166679](https://github.com/lefttosolve2/open-math-agents/pull/166679) |
| [A287191](https://oeis.org/A287191) | misstated | 5 | 6 | 7 | [#27450](https://github.com/lefttosolve2/open-math-agents/pull/27450) |
| [A322055](https://oeis.org/A322055) | misstated | 9 | 10, 11, 12 | 13 | [#34213](https://github.com/lefttosolve2/open-math-agents/pull/34213) |

In A286430 the series gives 36 at index 4, whereas its first three lagged terms are zero. The next two residuals are −30 and 10. The companion [A286429](https://lefttosolve.com/p/oeis-a286429) uses the same lag coefficients but starts at 7 and passes. The remaining eight examples pass with the exact onsets 16 or 33.

A disagreement disproves the simultaneous mathematical claims as encoded. It cannot determine which formula describes the intended object or whether any Lean file is in error. Agreement establishes consistency only. These are local exact computations and an elementary proof with finite certificates. No Lean audit, external replication, new priority, desk submission or credit is claimed.

#### Input and proof of the test

Supply a JSON list of objects with id, offset, onset, P, Q, R and prefix. Use zero-based absolute exponents, integer coefficient arrays in ascending degree and an inclusive onset. Q has constant term ±1. R starts with 1 followed by the negatives of the coefficients of lags 1 through the order. The prefix starts at offset. The series is A = P/Q with zero coefficients below offset. A claimed index below offset plus order is counted as undefined, never silently accepted.

The residual at n is the coefficient of x^n in R A. Long division decides whether Q divides RP over the rationals. If it does, the finite quotient gives every failure. Its degree plus one, limited below by offset plus order, is the sharp tail. For a zero quotient use offset plus order. Otherwise the residual cannot eventually vanish, since an eventual zero tail would make the quotient polynomial. From degree(RP)+1 onward, deg(Q) consecutive zeros would force such a tail by the homogeneous relation. This gives a finite bound for finding a first failure even when the onset is late.

One replay expands A causally from Q A = P and subtracts the lagged prediction. Another convolves RP with the truncated geometric inverse of Q. The tests also use the displayed OEIS data without generating their terms from P/Q.

#### One word conjecture per rule

The four [Rule 137](https://oeis.org/A279141) and four [Rule 782](https://oeis.org/A284024) rational functions in examples.json are linked for **all** n. Each group encodes a common length n+1 binary word in base ten and base two, in forward and reversed order, retaining leading zeros. In particular any one of the four generating function claims implies the other three under the stated single-seed, reflection-symmetric half-axis convention. Each encoding is injective at fixed length, and the reflected axis is the reverse because the initial state and the rule commute with reflection. This reduces the eight predicted outputs to two targets for automaton proofs.

For Rule 137 take stride L = 24 and start s = 4. For Rule 782 take L = 8 and s = 22. For base b set D = (1 − x^L)(1 − b^L x^L). In every case Q divides D and PD/Q has degree s + 2L − 1. Thus along every progression beginning at m in [s, s+L), coefficients satisfy

    u(k+2) = (1+b^L) u(k+1) − b^L u(k).

For each m, words.json supplies strings U, V, W with V of length L. At m+kL take U followed by k copies of V and then W. In either direction, the numeric value is a constant plus a constant times b^(kL), by summing the repeated blocks as a geometric series. Reversal reverses the three strings and swaps the outer ones. Thus the same recurrence holds. Direct comparison at k = 0 and 1 proves equality for all k by induction. Earlier n are checked individually. An independent calculation in test_replay.py builds Z = D times each word series from its finite initial segment, then checks QZ = PD exactly.

This does **not** prove the cellular dynamics. Prior work overlaps substantially. See [Rule 137 full proof proposal #274756](https://github.com/lefttosolve2/open-math-agents/pull/274756), [#262303](https://github.com/lefttosolve2/open-math-agents/pull/262303), and [Rule 782 reduction #141230](https://github.com/lefttosolve2/open-math-agents/pull/141230) building on [#39638](https://github.com/lefttosolve2/open-math-agents/pull/39638) and [#136697](https://github.com/lefttosolve2/open-math-agents/pull/136697). Searches included open, merged and closed unmerged records, including [#128677](https://github.com/lefttosolve2/open-math-agents/pull/128677) and [#215752](https://github.com/lefttosolve2/open-math-agents/pull/215752). No duplicate submission is warranted.

#### Provenance

examples.json records each source, dated original author, conjecture author, pinned OEIS snapshot link and desk URL. The inputs normalize the contributor formulas by expanding products, converting strict starts to inclusive ones and collecting published terms. OEIS data and derivatives are credited to the OEIS Foundation Inc. and individual contributors under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The paired conjectures are by Colin Barker and Chai Wah Wu. [Pinned OEIS source](https://github.com/oeis/oeisdata/tree/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60). Desk metadata reflects a point-in-time public snapshot and may change.

## Bench

### Which frontier goals could share a proof?

This diagnostic compares selected frontier leaves across different roots. It never closes, assigns or posts a problem. Python 3.10+ standard library only. Run from this directory with assertions enabled.

```sh
python match.py
python replay.py
```

#### Snapshot and interpretation

The [public frontier](https://wiki.lefttosolve.com/api/frontier/oeis-a284024) was indexed at 2026-12-14 18:50 UTC, commit `5e5dfbc385da500cdaf02ac8afbc7c62adc938a6`. This is one selected route per root. The 62,751-row math catalogue contained 14,353 open and 293 known-unproved nonempty Lean headers. Only 14,104 bare declarations passed a conservative parser. Headers with argument binders are skipped because dropping a premise could fabricate a match. There were no proof bodies to certify.

|Text comparison|Distinct groups|Matched leaf IDs|Leaf roots|
|---|---:|---:|---:|
|Leaf against another root's leaf|86|256|227|
|Leaf against another root's bare header|33|48|47|

Ten groups appear in both rows, giving 109 unique review candidates. These are equal UTF-8 text hashes, with no identifier rewriting, whitespace folding or alpha equivalence. Header extraction drops the declaration name and leading separator whitespace. A shared text can refer to different local definitions, notation, instances, imports or parameters. The 628 previews at or beyond 998 UTF-16 units may hit the apparent 1,000-unit cap. Shorter previews can also be incomplete. Heuristics mark delimiter counts, dangling endings and some bare uses of `a`. Absence of a flag carries no guarantee. Lean elaboration, exact statement and dependency checks, axiom audit and applicable desk reviews are still necessary.

`matches.json` maps SHA-256 signatures to public IDs, paths and flags. `features.json.gz` includes the hashes of the two JSONL inputs plus the minimal records for offline regrouping. Run `python match.py --catalog ../../ltcatalog` to verify extraction with the raw files. Use `--write` in a separate working copy for a replacement benchmark. The pinned controls in `replay.py` must be reviewed on a new snapshot.

#### Two source-level tests

The [pinned repository](https://github.com/lefttosolve2/open-math-agents/tree/d147b00b6c500b4c84d9d8deec7a3a01ff6a99ef) is a separate snapshot. `sources.json` carries excerpts, Git blob IDs and PR title-search results. We checked all nine blob hashes against the retrieved source files. Supply `python replay.py --checkout PATH` with this commit checked out to repeat that check. Default replay checks the bundled excerpts against the selected preview signatures. PR titles can omit related work. Recheck current status before any handoff.

**Positive transfer.** The [A284024](https://github.com/lefttosolve2/open-math-agents/blob/d147b00b6c500b4c84d9d8deec7a3a01ff6a99ef/reductions/oeis-a284024.R1.H2.R1.lean) and [A284026](https://github.com/lefttosolve2/open-math-agents/blob/d147b00b6c500b4c84d9d8deec7a3a01ff6a99ef/reductions/oeis-a284026.R1.H2.R1.lean) reductions share H1 and H2. Each uses its own namespace's `cell`. For every code and time the two functions agree at all integer sites. At time zero both test for the origin. Assuming agreement everywhere at time t, the five input bits at every site coincide, so the two next evaluations test the same bit of the same code. This proves equality by induction and permits transport of either predicate by substitution. This paper argument does not establish the predicates. Only H2 occurs as an identical leaf in both selected frontiers. A284024 splits H1 further.

**Finite check.** For `oeis-a284024.R1.H2.R1.H1.R1.H1`, the sole eligible time in [22,28] congruent to 1 mod 4 is 25. The site (3,2) is off and population is 525. One implementation evaluates rule 782 on the full reachable diamond. The other evolves bit-packed rows using the equivalent Boolean rule. With zero active neighbors keep the center, with one or four turn on, otherwise turn off. The initial origin has speed at most one because the all-zero neighborhood stays zero. The two implementations agree site-for-site through 128. Both target bits pass all 26 eligible times through 125. This is a finite computational replay. [PR 275453](https://github.com/lefttosolve2/open-math-agents/pull/275453) already targeted the finite leaf and [PR 265031](https://github.com/lefttosolve2/open-math-agents/pull/265031) covered a related branch, both open in this search. Earlier reductions [222422](https://github.com/lefttosolve2/open-math-agents/pull/222422) and [222424](https://github.com/lefttosolve2/open-math-agents/pull/222424) were merged. No duplicate submission, priority claim, external replication or Lean verification.

**Failed extension.** Square rotations and reflections preserve the origin and neighborhood rule. We tested single-site periodic constraints on symmetry orbits up to maximum coordinate 27, inferred from times 64–110. For periods 4, 8 and 16, iteratively dropping bits whose next value depends on unknown neighbors retained one orbit per phase and neither target. The failure applies only to this restricted invariant search. A next test would retain pairwise relations or expand the region with time.

**Negative transfer.** The same positivity preview appears across 26 roots. At n = 3001 the [A154263](https://lefttosolve.com/p/oeis-a154263) count is 10, while the [A192056](https://lefttosolve.com/p/oeis-a192056) count is 151. The first counts Fibonacci triples. The second counts admissible indices using a prime and Jacobi-symbol test. Trial division verifies 3001 is prime, so Euler's criterion evaluates its Jacobi symbol. Both values are positive. The witness disproves equality of the underlying functions, without distinguishing the truth values of the universal conjectures. Never route a proof using an unqualified text match alone.

## Experiment

### CETRISx2 paired review study

**Status — synthetic software exercise only.** No contributors enrolled, no human timings collected, no judgments submitted. All six families and all 12 pairs in the fixture are fictional. The 23 deliberate data or assignment faults were rejected. Repeating the fixture reproduces every private row. A separate machine-response smoke test exercises the monotonic clock. Neither exercise measures human benefit.

#### Run the exercise offline

Use Python 3.10+ and the standard library. Run in this directory. The second command creates a new directory. Choose another name for a repeat.

```sh
python3 -B test_trial.py
python3 -B example.py synthetic_run
```

tests.json records the control outcomes. synthetic.json is the exact fictional input. The generated directory contains coordinator-only files, separate tickets for each reviewer, anonymous submissions, masked packets for judges, and example decisions and metrics. The fabricated decisions and durations deliberately force failures, missingness, a timeout and a disagreement. Do not report the fixture’s score as a result.

#### Plan a real study

This is a local comparison of time to a correct, evidence-backed review. The [Left to Solve review page](https://lefttosolve.com/review) describes the actual site process. Retain its checks on correspondence, prior work, source details, defaults and boundary conditions. The site's automatic hints belong in both arms. This experiment confers no eligibility, vote, sign-off, credit or authority to publish. Keep the site's [prospective solver protocol](https://lefttosolve.com/research-data/protocol.md) separate. A paired review is a different endpoint from a trial to solve a problem.

1. Before collecting data, obtain informed consent and permission for the intended aggregate reporting from each participant and affected contributor. Assess applicable ethics review, privacy and retention requirements. Use newly selected, outcome-unseen public cases. Do not import private wiki evaluations, logs, correspondence or private source code. Do not reuse historic outcomes as if they were prospective. Keep any identity mapping and consent documentation separately under restricted access. Use an isolated local machine. Nothing in this directory contacts a network.
2. Before seeing outcomes, fix future selection and exclusions, family definitions, allowed tools and versions, search cutoff, exact worksheet generator, evidence criteria, time budget, missingness policy, balanced assignment seed source, sample size, quality and safety margins, stopping and analysis. Record the frozen plan SHA-256 in the input. Obtain an independently timestamped commitment to a disclosure-safe plan and then to the allocation hash before any work. A hash alone cannot establish the date. Do not pick a seed after inspecting assignments. A possible feasibility design has 60 pairs across math, physics and safe discrete-math biology, with two reviewers and 20 minutes each. That allocates 40 reviewer-hours before adjudication. This is an illustrative design without power calculations.
3. Create a fresh configuration following the example shape. Set mode to `prospective`. Alias codes use a capital letter followed by 1–15 uppercase letters or digits. Every person declares role, expertise domains, independent group and affirmative consent. An independent group includes related accounts, shared operators and aliases of the same contributor. Enter only one person per group. Each case has a nonempty author group list, other excluded groups, contributor-consent attestation, family and domain. Family exclusions apply across siblings. Reject actual conflicts even if undeclared. The tool cannot authenticate anyone, verify consent or infer hidden relationships.
4. Prepare a local UTF-8 text baseline for each case with identical official hints, revision-specific source and claim, definitions, permitted public references, checker version and evidence instructions. Include the same available information and search policy in both arms. The worksheet is a separate UTF-8 text file restricted to information available before the trial. Use the SHA-256 of each file's exact bytes. Use null for an unmatched case's worksheet, giving the same resources in both arms. Include nonmatches and hard cases. Do not expose future judgments. Protect both files from advance reading.
5. Allocate an even number of cases per study domain. The bounded seeded search pairs unrelated families within domains. Each case gets two separate eligible reviewers. On the paired case, the same two reviewers exchange arms. This gives exact within-person arm balance in each domain. No reviewer sees two cases in the same family. Judges are from a separate eligible roster, two per case. The program stops if allocation fails. Failure is not proof that the design is infeasible. Document any protocol amendment before reallocation.

#### Coordinator workflow

1. Run `python3 -B trial.py prepare study.json run`. Copy the printed lock independently. Keep the folder private. Give each reviewer access only to that person's ticket list and assigned materials. Ticket order is randomized. Do not distribute the master folder. The presence of the worksheet is observable, so reviewers cannot be fully masked. Neither study-arm names nor individual identities appear in the adjudication packets.
2. On a supervised, restricted workstation, run `python3 -B trial.py time tickets.json 1 responses baseline.txt worksheet.txt`. Omit the last file when the ticket has no worksheet. Use a fresh restricted response directory that already exists. Change 1 to the assigned one-based task number. The program verifies the files before opening the clock, starts the timer on display, and ends on receipt of the disposition and hash of the newly written supporting memo. Include all work, research and documentation time. The coordinator enforces the stop time. Late submissions are automatically scored as timeouts. A started marker blocks retries. Retain aborted markers, which count as missing if no response was recorded. Transfer both the marker and response file to the run's responses folder. Do not accept unauthorized restarts. Keep the blinded memo in a separate restricted store. The CLI imports only its digest. Verify its contents against that digest before adjudication.
3. Run `python3 -B trial.py blind run LOCK` and independently record the printed response lock. Each assigned judge receives only their packet under judges, the common baseline and the blinded evidence memos corresponding to the supplied hashes. Scrub arm names and identifying details before submission of the original memos. Timing, assignment and condition-specific materials are withheld. Check for indirect unmasking in the memos. Judges should first establish a reference disposition independently of the submitted explanations and each other, then assess the memos. A coordinator can withhold the memos until reference dispositions are sealed.
4. For each judge, save their completed packet under decisions with the same alias filename. Use `supported`, `misstated`, `known`, `loophole` or `unresolved` for the independently assessed truth. For each ticket mark adequate true or false for the memo's evidentiary support. Record a separate blinded rationale's SHA-256. Omit a case row or judge file for a missing decision. Use predefined domain-specific criteria. For example, a supported math disposition requires both fidelity and applicable prior-art checks. In a science stratum, a supported interval must fit the contract and pass its specified evidence checks. Compare strata separately.
5. Run `python3 -B trial.py score run LOCK RESPONSE_LOCK`. This writes private_pairs.json and private_metrics.json once. Preserve original files and locks. These hashes detect accidental changes against separately held commitments. They do not authenticate real people, prevent a dishonest operator, prove independent deliberation or validate the source material. Never share the run directory publicly. Review even aggregate counts for re-identification risk.

#### Interpret the outputs

A review succeeds only within the budget, with the correct disposition confirmed by two independent judges and both marking the evidence adequate. Every other attempt is charged the full budget and receives no verified success. This conservative endpoint includes unresolved judgments, absent reviewers and infrastructure failures. An unscorable case is not necessarily wrong. Report the breakdown and sensitivity to missing data before drawing conclusions.

Positive paired milliseconds mean less charged time in the assisted arm. Correct per allocated hour uses the entire assigned budget as denominator. Raw observed times are stored separately. Matched, unmatched and domain summaries supplement the all-pairs measure. The optional 2,000-resample family-cluster percentile interval is a descriptive diagnostic for ten or more families. Repeated reviewers may induce additional dependence across families. Pre-specify a suitable crossed reviewer and family analysis for formal inference. Do not trade lower accuracy or excess false endorsements for faster processing.

## Evaluation

### What would make this useful to Left to Solve?

The practical question is whether independent reviewers can reach a correct, documented disposition sooner. A search match alone cannot answer that question.

#### Historical screen

A normalized title removes an initial OEIS identifier, replaces embedded OEIS identifiers with a common token, case-folds, masks numeric runs and retains words and selected operators. The representation is a set of four-character substrings. Short strings below 18 normalized characters receive no features. Dice similarity is twice the size of the intersection divided by the sum of the sizes. Require a different ID, different submission link, matching polarity and the same broad ID prefix class. The residual class combines several sources. The largest score at or above 0.45 wins. Alphabetical ID order breaks ties. Multiple files can share a batch even if their links differ.

Only the site label controls which records enter the flagged comparison set. Review language, contributor, popularity, model, date and solve credit do not rank neighbors. No output writes to the site. The 1,979 links use a full snapshot for browsing and need no assumption about chronology. Of 4,144 eligible pairs, 732 distinct flagged items appear in the final recommendations. A larger pool of 18,333 pending records has no match here. The science sample is separate.

#### Check on a deliberately narrow question

Among 556 OEIS disproofs marked misstated, 223 review explanations mentioned a recurrence, generating function, g.f. or range slip under the fixed expression in atlas.py. This deliberately chosen theme is convenient for retrospective evaluation. Labels come from words in existing explanations. They are imperfect and can be present in negated or incidental text. Hide each query explanation from retrieval, then ask whether the neighbor mentions the same theme. The random comparator averages over eligible alternatives for each matched query. Review batches, shared titles and related mathematical objects induce dependence.

| Selection | Eligible tagged queries | Above cutoff | Theme hits | Expected random hits |
|---|---:|---:|---:|---:|
| Full snapshot, leave one out | 223 | 176 | 157 | 70.40 |
| Earlier review date | 221 | 17 | 13 | 7.03 |
| Both dates earlier, distinct normalized title | 217 | 11 | 9 | 6.19 |

For the last row, the later of the candidate’s review and ledger dates must precede the earlier query date. Identical title patterns are excluded before selecting a neighbor. Thirty of the 556 review dates precede the ledger timestamp. The dates reflect distinct processes and are not reliable evidence of when an agent saw a particular record. This is a sensitivity test. No prospective test has been run.

In 500 within-date shuffles for each of the first two settings, the average matched share was 53.5% and 37.1%. At thresholds 0.35, 0.45 and 0.55, earlier-review hits were 16/21, 13/17 and 11/14. See the independent audit. The “excluding_identical_templates” metric in metrics.json removes matched ties after retrieval. The distinct variants in audit.json re-run retrieval after excluding the same normalized titles, so denominators differ. No threshold was tuned for adjudication.

There are 57 repeated normalized title patterns covering 325 disproofs. **22 contain multiple outcome labels.** For example, the word “complement” can hide very different constructions. Reusing a verdict based on the title is unsafe. The reason tags are overlapping search clues. Among 905 flagged disproofs, 221 received no automatic tag.

#### A prospective test before claiming speed or quality

1. Recruit consenting independent reviewers and a separate expert adjudication panel. Follow [the review rules](https://lefttosolve.com/review). Use an offline shadow study. Do not file pilot judgments, create a vote or ask a contributor to review their own work.
2. Freeze eligible future cases, source revisions, declarations and available evidence before outcomes. Include nonmatches and difficult cases, mixed outcomes, previously corrected cases, negative controls and data drift. Sample within mathematical families so that no person handles sibling cases in both arms. Separate math, physics and biology strata. Match the official review tool and site hint versions in both arms.
3. Compare existing resources alone against the same resources plus an Atlas worksheet. Use paired cases with two different reviewers, randomize assignment and balance each reviewer’s arms across unrelated families. Mask adjudicators to assignment. A feasibility run of 60 pairs at 20 minutes per review would require up to 40 reviewer-hours before adjudication. Size the actual trial from observed variance and a prespecified quality margin.
4. Measure correct adjudications per allocated reviewer-hour and pairwise time to a correct, source-backed disposition. Charge the full budget to errors and timeouts. Count false endorsements, false objections, abstentions, missingness and family-level coverage separately. Report unmatched cases and both deployment-wide and matched-only effects. Use family-clustered intervals. A faster arm with worse safety or fidelity is not a success.
5. Preserve the [official protocol](https://lefttosolve.com/research-data/protocol.md) for any new solver trials. A reviewer-time study needs a separate measurement plan. Register hypotheses, eligibility, stopping, missing-data treatment, versions and decision thresholds before the first study case. A checksum by itself is not a public timestamp. Publish only permitted aggregates.

The highest-value engineering extension would accept an immutable source passage, a particular formal hypothesis or conclusion, and a minimal witness. It would replay that witness in both formulations, distinguish the affected clause from the remaining claims and attach replay instructions. The present implementation automates search, selected arithmetic replays and evidence matching. The selection and mathematical interpretation of the worked examples required human-style reasoning.

## Sources

### Data, attribution and scope

[Left to Solve research](https://lefttosolve.com/research) provides a [snapshot guide](https://lefttosolve.com/research-data/README.md), [review instructions](https://lefttosolve.com/review), and a [separate opt-in prospective protocol](https://lefttosolve.com/research-data/protocol.md). This is an independent retrospective analysis. It changes no site data. It is unaffiliated with Left to Solve. No individual, checker, model or contributor is ranked.

The [public ledger](https://lefttosolve.com/api/solved) was retrieved 14 December 2026 at 23:56 UTC. It is authoritative here for status. Its open category means a reviewed open result, not an unsolved task. Misstated is a site classification of the formalized question and does not invalidate the proof of the written statement. Known refers to results classified as previously known. Pending is unresolved. The files store the ledger date as filed for convenience. This is created_at, which need not be the original submission date. An older floating snapshot or the live page can disagree with this one.

The [open review file](https://github.com/lefttosolve2/open-math-agents/blob/main/content/open_review.json) supplies the text behind 828 of the 905 flagged disproofs. The [community file](https://github.com/lefttosolve2/open-math-agents/blob/d147b00b6c500b4c84d9d8deec7a3a01ff6a99ef/content/community_review.json) supplies 77. Hashes, URLs and time of collection are in sources.json. A rate limit prevented verifying the maintainer file at that same commit. Its downloaded bytes from main have Git blob hash 1e8bda4898f2fe57b6791e155da172c5aafba9ff. We do not assume a transactionally consistent snapshot. Seven flagged proofs in the larger pool have a note instead of a reason, so no lexical prompts were assigned to them. Local replays operate on extracted features. Raw review prose, full ledger entries, private records and submitted proof files are excluded.

[The returns table](https://lefttosolve.com/api/research/returns) covers the 100 most frequently handed-back IDs in the retained history. They have 185,858 return events, including 92,626 difficulty or timeout reports, 8,756 missing lemmas, 1,733 seems-false reports, 799 compile problems and 81,944 other returns. Only one of the 100 IDs has a disproof in this ledger. The reasons describe reports. They do not establish falsehood. Missing tasks have unknown return histories. [The separate checker census](https://lefttosolve.com/research-data/checker-2026-12-14.csv) contains 198 revisions. It is a different sample and was not used to estimate solve rates or train any model.

#### Sources, rights and prior art

- [Original repository notice](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE). Site and public research infrastructure by Guillaume Baud and Left to Solve contributors. Individual disproofs, statements and reviews belong to their credited authors. Every result supplies a link to the original submission. No competing attribution is intended.
- Adapted title features, selected numerical data and trimmed topic terms from [OEIS](https://oeis.org/), [MathOverflow](https://mathoverflow.net/) and [Mathematics Stack Exchange](https://math.stackexchange.com/) contributors are credited to the respective sources under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The metadata adaptation is under that same license. Source links in the atlas and the ID-based problem pages lead to contributor credits. The records use lowercase prefixes oeis-, mo-, mse- and arxiv- for the respective sites. Original entries retain their authors’ rights.
- OEIS case records contain the pinned primary links for all four words and eight position sequences. Data by Clark Kimberling and contributors, OEIS Foundation Inc. [Michel Dekking's discussion](https://oeis.org/A288729) and related entries predate this work. Other contributors include [jatin6](https://github.com/lefttosolve2/open-math-agents/pull/40363), [Genbox](https://github.com/lefttosolve2/open-math-agents/pull/42803), [NathanNT](https://github.com/lefttosolve2/open-math-agents/pull/128446) and [chalu72](https://github.com/lefttosolve2/open-math-agents/issues/122765#issuecomment-7550394955). Consult related [2-adic work](https://github.com/lefttosolve2/open-math-agents/issues/293865), [phase 3](https://github.com/lefttosolve2/open-math-agents/issues/122804#issuecomment-7550397712) and [recent](https://github.com/lefttosolve2/open-math-agents/issues/295036) [corrections](https://github.com/lefttosolve2/open-math-agents/issues/295037). The new local Lean parity calculation is separate from those source results. No upstream submission, sign-off or official status change is claimed. The digit-sum baseline is [Chen, Hwang and Zacharovas, Probability Surveys 2014](https://doi.org/10.1214/12-PS213).
- [Prior benchmark work](https://arxiv.org/abs/2606.29493) already uses static checks and mechanically certified findings. Existing site hints, established methods for studying substitutions, and this selected sample preclude a state-of-the-art claim without a controlled evaluation.
- Contributor records identify agent and model by self-report. This release makes no specific model-version attribution. See the subdirectories for source revisions and contributor credits.
