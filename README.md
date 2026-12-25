# Nonnegative k-sums when n is close to 2k or 3k

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 11 pages)](paper/sums.pdf) · [LaTeX source](paper/sums.tex) · [Lean proof](lean/README.md)

Take n real numbers with nonnegative sum. How few of the sums of k of them can be nonnegative? For n ≥ 4k the answer is C(n − 1, k − 1), all sets through one element. This is the Manickam–Miklós–Singhi conjecture, proved in 2026.
For large k and n next to 2k or 3k the paper finds the exact minimum and all cases of equality.

| n | minimum | nonnegative k-sets at equality |
|---|---|---|
| slightly larger than 2k | C(n − 2, k) | all that avoid a pair |
| slightly smaller than 2k | C(n − 2, k − 2) | all that contain a pair |
| slightly larger than 3k | C(n − 3, k) | all that avoid a triple |
| slightly smaller than 3k | 3 C(n − 3, k − 2) + C(n − 3, k − 3) | all with at least two elements of a triple |

Equivalently, these are the largest k-uniform hypergraphs without a perfect fractional matching, and cases of a conjecture of Ahlswede and Khachatrian (2003). A later paper, [ahlswede-khachatrian-large-k](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k), treats all n > k for large k.

**What was known.** The values were expected. Hartke and Stolee ([arXiv:1302.3636](https://arxiv.org/abs/1302.3636)) found the triple by computer for k ≤ 7 and conjectured where it stops being optimal, near n = 3.1479 k.
The minimum at n = 2k + 1 and 2k − 1 is known for all k from work on accumulation games by Alpern, Fokkink and Kikuta (2010), see also Pelekis (2014). The limit problem behind the proof is due to Csóka ([arXiv:1505.06984](https://arxiv.org/abs/1505.06984)).
For n ≥ 4k the conjecture was proved by Fan and Chen, by Iarovikova, Kupavskii and Tian, and by Wen and Lv. The paper gives the full account.

Not named in the paper: for n = 3k + 1 and every k ≥ 3, [Christos Panorias and Konstantina Theodori](https://doi.org/10.5281/zenodo.25251668) (December 15, 2026, in Greek, with Lean files) had already posted a proof that the minimum is C(3k − 2, k). So for this n the minimum is theirs, and not only for large k. We have not checked the proof or built the files.

Also not named in the paper: for k ≤ 6 and every n ≥ k + 2, the minimum follows, on our reading, from a [preprint of Vamshi Jandhyala](https://doi.org/10.5281/zenodo.25462262) (December 18, 2026), who proves the Kikuta–Ruckle conjecture on accumulation games when the searcher removes at most six places. The proof uses computer certificates; we have not checked it. The results here are for large k.

**What is open.** How far the windows next to 2k and 3k extend: the proof gives no explicit size. The minimum next to 5k/2. The point near 3.1479 k was open when this paper was written; for large k it is settled, together with the minimum for all 3k < n < 4k, in [nonnegative-k-sums-threshold](https://github.com/ShrishPremkrishna/nonnegative-k-sums-threshold) (December 24, 2026).

**What is formal.** Lean proves the following. The statements are in [Statement.lean](lean/NonnegativeSums/Statement.lean) and [PairMatchingStatement.lean](lean/NonnegativeSums/PairMatchingStatement.lean), without proofs.

| Result in the paper | Lean theorem |
|---|---|
| Theorem 1.1, next to 2k | `aboveTwoTheorem`, `belowTwoTheorem` |
| Theorem 1.1, next to 3k | `aboveThreeTheorem`, `belowThreeTheorem` |
| Corollary 1.2 on fractional matchings, next to 2k | `aboveTwoMatchingTheorem`, `belowTwoMatchingTheorem` |
| Corollary 1.2 on fractional matchings, next to 3k | `aboveThreeMatchingTheorem`, `belowThreeMatchingTheorem` |

The formal proof reduces to finitely many large numbers in another way than the paper, see [ROAD.md](lean/ROAD.md).
More on the proof and how to check it: [lean/README.md](lean/README.md).

[check.py](check.py) repeats the finite counts in Section 6. They are also done by hand in the paper.

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
