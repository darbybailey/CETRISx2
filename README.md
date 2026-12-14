# CETRISx2

**Darby Bailey · Tanglegram lab · v1.0.0**

How few crossings can you draw between two matched trees? In a tanglegram each branch can turn over while the leaf matching stays fixed. CETRISx2 lets you try a layout, improve one tree at a time, then check how close you came to the exact minimum.

## Open the lab

Download [index.html](index.html) and open it in a browser, or serve this directory with `python3 -m http.server 8000 --bind 127.0.0.1`. The lab runs on the device with no remote scripts, accounts or uploads. Custom trees and exported results stay local.

Try the 12-leaf **Local trap** example. Alternating the best response of each side from the stored layout can stop at 19 crossings. Exact search finds 18. Each matching edge has a unique label. Supply two nested binary lists using the same integer labels from zero through n−1.

```json
[[[0,1],[2,3]],[[0,2],[1,3]]]
```

The interactive solver accepts 2 to 16 leaves. Reversing both orders preserves crossings, so it fixes one root and checks all 2^(n−2) remaining first-side layouts. For each layout it counts pairs at their unique lowest common ancestor in the opposite tree. Each such vertex chooses the cheaper orientation independently. The exact answer applies to the given trees and matching.

## Reproduce the larger constructions

[certify.py](certify.py) constructs and verifies three much larger, specially structured pairs. It exploits symmetry of the signed interaction matrices and checks a minimizing layout by counting inversions. [PROOF.md](PROOF.md) gives the argument, sources, output format and comparisons. These examples provide lower bounds for the largest minimum at each size. They leave the unrestricted maxima open.

| Matched leaves | Minimum crossings of this pair |
|---:|---:|
| 12,288 | 37,729,272 |
| 24,576 | 150,955,248 |
| 49,152 | 603,898,964 |

Use Python 3.12 with NumPy in a fresh environment. The last line of output must give both endpoints as 603898964. The penultimate line contains the compressed trees and matchings.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -I certify.py > out
tail -1 out
```

## Validation and credit

The interactive solver was compared on 180 random pairs with the independent elimination algorithm from [Darby Bailey’s earlier submission](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/256). The three structured examples passed separate reconstruction of the child intersection matrices from the serialized trees. These are local checks. Review of results at [Left to Solve](https://lefttosolve.com/biology/p/tanglegram-maximum-crossing-number) proceeds separately.

CETRISx2 uses a feasible layout to screen a candidate and exact calculation to certify its minimum. The orientation step draws on [CETRIS-Bio](https://github.com/darbybailey/halo/tree/9624717d93243e60a530867d73caa391124be0b1/cetris_bio). No trained model or GPU is used. Built with assistance from OpenAI Codex.
