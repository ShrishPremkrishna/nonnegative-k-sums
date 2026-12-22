# Lean proof: nonnegative `k`-sums next to `2k` and `3k`

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](NonnegativeSums/Statement.lean) and [PairMatchingStatement.lean](NonnegativeSums/PairMatchingStatement.lean) is proved. There is an absolute `η > 0`, and all statements are for large `k`.

| Lean theorem | Says |
| --- | --- |
| `aboveThreeTheorem` | For `3k < n ≤ (3 + η) k`, among `n` reals of nonnegative total at least `C(n-3, k)` of the `k`-sums are nonnegative. Equality holds exactly for the families of all `k`-sets that avoid a triple |
| `belowThreeTheorem` | For `(3 - η) k ≤ n < 3k` the least number is `3 C(n-3, k-2) + C(n-3, k-3)`, with equality exactly for the families of all `k`-sets with at least two elements in a triple |
| `aboveTwoTheorem` | For `2k < n ≤ (2 + η) k` the least number is `C(n-2, k)`, with equality exactly for the families that avoid a pair |
| `belowTwoTheorem` | For `m = n - k` large and `2m < n ≤ (2 + η) m` the least number is `C(n-2, k-2)`, with equality exactly for the families that contain a pair |
| `aboveTwoMatchingTheorem` | For `2k < n ≤ (2 + η) k`, a family of `k`-sets without a perfect fractional matching has at most `C(n, k) - C(n-2, k)` members, with equality exactly for all `k`-sets that meet a pair |
| `belowTwoMatchingTheorem` | For `m = n - k` large and `2m < n ≤ (2 + η) m` the bound is `C(n, k) - C(n-2, k-2)`, with equality exactly for all `k`-sets with at most one element in a pair |
| `aboveThreeMatchingTheorem` | For `3k < n ≤ (3 + η) k`, a family of `k`-sets without a perfect fractional matching has at most `C(n, k) - C(n-3, k)` members, with equality exactly for all `k`-sets that meet a triple |
| `belowThreeMatchingTheorem` | For `(3 - η) k ≤ n < 3k` the bound is `C(n, k) - 3 C(n-3, k-2) - C(n-3, k-3)`, with equality exactly for all `k`-sets with at most one element in a triple |

Each of the first four theorems also proves that every one of these families occurs. The constants come from a compactness argument, so the proof gives no values for `η` and for how large `k` must be.

## What to read

The two statement files have definitions only. They were written before the proofs of their theorems and have not changed since. [ROAD.md](ROAD.md) describes the proof and names the file for each step.

## What is trusted

The definitions in the two statement files, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. The finite checks are evaluated by the kernel itself.

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
