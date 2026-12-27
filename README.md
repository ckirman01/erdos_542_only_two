# Erdős problem 542: the only two sets with a sum greater than 1

A Lean 4 proof of the conjecture of Erdős, Schinzel and Szekeres.

## The theorem

Let `A` be a set of whole numbers from 1 to `n`, such that the least common multiple of any two different members of `A` is greater than `n`.
If the sum of `1/a` over `A` is greater than 1, then `A = {2, 3, 5}` or `A = {3, 4, 5, 7, 11}`.

The Lean statement is `erdos_542_only_two` in `Erdos542.lean`. It holds for every `n`; there is no extra condition.
In the public list `google-deepmind/formal-conjectures` this is `erdos_542.variants.only_two`, marked open on 2026-12-28 (there the sum is over the real numbers, here over the rational numbers).
The main questions of problem 542 are older and were answered by Schinzel and Szekeres in 1959. This proof is not about those.

## Status on 2026-12-28

**Not fully checked yet.** All 205 files are written and no statement is left open. The files were compiled in groups, not yet all together.
The full check comes next: build all files, then check the result with three independent Lean kernels. The result goes into this file.

## How the proof goes

| Range of `n` | Theorem | File |
|---|---|---|
| up to 17,640,000 | `claim_low` | `parts/R5JoinLow.lean` |
| 17,640,001 to 2^96, both included | `claim_mid` | `parts/R5JoinMid.lean` |
| greater than 2^96 | `claim_tail` | `parts/R5JoinTail.lean` |

`parts/R5FinalGlue.lean` joins the three ranges.

## Build

`lake exe cache get`, then `lake build`. Lean 4.36.0; `lakefile.toml` names the exact version of each library.
The build needs about 4 to 6 hours and 6 GB of memory. (These two commands were not tried yet; the files are built with another script.)

## Credits and earlier work

- Erdős, Schinzel and Szekeres: the conjecture. Erdős 1998; see https://www.erdosproblems.com/542.
- Yinghui Yang and Huan He, "Reciprocal sums under a least common multiple constraint: Two refinements of Erdős Problem 542", Zenodo 25392123, December 2026, not peer reviewed. They claim the same result on paper with computer help. **The numbers in our tables come from this preprint.** The Lean files prove everything they use about these numbers.
- Y.-G. Chen 1996: the bound 4699/4620 for n > 172509.
- `rolottr/erdos-542-lcm-reciprocal-sum` (Lean, December 2026) proves the cases `min A ≤ 6` and `n ≤ 200`, and says that the full statement is not proved there. We did not use it.
- Libraries: Mathlib, TauCeti, and PaperLib from `google-deepmind/formal-papers` (the bounds for prime numbers).
- The proof was found and written by AI agents (Claude, Anthropic) that Cem Kırman started and directed.

## Fingerprint

`SHA256SUMS` has the SHA-256 hash of each file. The hash of `SHA256SUMS` itself is the fingerprint of the whole proof.
Check the files with `shasum -a 256 -c SHA256SUMS`.
A hash with a trusted date shows that these exact files existed on that date. It does not show that the proof is correct: only Lean shows that.
