# Erdős problem 542: only two sets have a sum greater than 1

A Lean 4 proof of the conjecture of Erdős, Schinzel and Szekeres, written by a swarm of AI agents.

## The theorem

Take a set `A` of whole numbers from 1 to `n`, where any two different members have a least common multiple greater than `n`.
If the sum of `1/a` over `A` is greater than 1, then `A` is `{2, 3, 5}` or `{3, 4, 5, 7, 11}`.

```lean
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

theorem erdos_542.variants.only_two :
    ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → 1 < ∑ a ∈ A, (1 : ℝ) / a →
      A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}
```

The definition and the statement are those of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/542.lean). The theorem holds for every `n`, with no extra condition.

The main questions of problem 542 are older. Schinzel and Szekeres answered them in 1959. This repository is about the conjecture above only.

## Status

**Proved and checked on 30 December 2026.** All 205 files in `parts/` were built together with no statement left open. Three Lean kernels then checked the result of that build, and all three accepted it:

| Kernel | Result | Time |
|---|---|---|
| nanoda | accepted | 4 h 12 min |
| leanchecker | accepted | 2 h 20 min |
| con-ron | accepted | 3 h 30 min |

The proof uses only the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.

**The files here are a newer form of the checked files.** The kernels checked the Lean code of commit `84a143a`. After that, we made these changes:

- We removed working notes from the comments.
- We changed the first lines of each file to Lean's module format.
- The new format needed one more import in three files, and small repairs in four proofs: `R5Mertens`, `R5Row4bFrame`, `R5L3GeoRatio` and `R5L3Ratio`.

- We copied the 67 PaperLib files that the proof uses into `PaperLib/`, without a change. Before, the build got the whole library.

No theorem changed. Lean builds the new form and accepts it. The three kernel programs of the table did not check the new form yet.

No expert has reviewed the mathematics or the text yet.

## How the proof goes

| Range of `n` | Theorem | File |
|---|---|---|
| up to 17,640,000 | `claim_low` | `parts/R5JoinLow.lean` |
| 17,640,001 to 2^96, both included | `claim_mid` | `parts/R5JoinMid.lean` |
| greater than 2^96 | `claim_tail` | `parts/R5JoinTail.lean` |

`parts/R5FinalGlue.lean` joins the three ranges, and `Erdos542.lean` states the theorem.

1. No number up to `n` is a multiple of two members, because their least common multiple is greater than `n`. So the multiples of the members do not overlap, and a weight on each number up to `n` bounds the sum.
2. The weights depend on the common divisor with 420 = 4 · 3 · 5 · 7. Lean checks the tables of weights.
3. For large `n`, the hard part is the members without the factors 2, 3, 5 and 7. Above 2^96, bounds for prime numbers and a sieve control them for every `n`.

## How it was made

AI agents wrote all the Lean code. Cem Kırman chose the problem, and started and directed the work.

| | |
|---|---|
| First run started | 23 December 2026, 21:33 |
| Last proof file finished | 28 December 2026, 00:15 |
| Calendar time | 4 days and 3 hours |
| Time with agents at work | 75 hours |
| Finished tasks | 301 |
| Size | 205 files, about 56,000 lines |
| Subscription | one $200 Claude subscription |
| Model use at public API prices | about $407, not a bill (see below) |

**Models**

| Role | Model | Effort | Sessions |
|---|---|---|---|
| Planner: splits the work into tasks | Claude Opus 5.6 | high | 210 |
| Worker: writes and tests the Lean code | Claude Sonnet 5.6 | high | 338 |
| Judge: decides if a run goes on | Claude Sonnet 5.6 | high | 5 |
| Assistant: prepares and watches the runs, sends hints and tables to the planner | Claude Opus 5.6, at times Opus 5.5 | not recorded | not counted |

**Runs** (Istanbul time)

| Run | Start | End | Proved at the end of the run, in separate files |
|---|---|---|---|
| 1 | 23 Dec, 21:33 | 24 Dec, 02:58 | `n` up to 6,017 |
| 2 | 24 Dec, 05:14 | 24 Dec, 16:58 | `n` up to 50,000 |
| 3 | 24 Dec, 18:09 | 25 Dec, 19:52 | `n` up to 2^96 |
| 4 | 26 Dec, 10:34 | 28 Dec, 00:16 | every `n` |

**Model use**

The work ran on the subscription, so nobody paid these amounts. They show what the same use costs at the public API prices of 31 December 2026.

| Run | Finished tasks | Planner and judge | Workers | Total | Total per finished task |
|---|---|---|---|---|---|
| 1 | 36 | $13 | $18 | $31 | $0.86 |
| 2 | 74 | $29 | $36 | $65 | $0.88 |
| 3 | 89 | $32 | $80 | $112 | $1.26 |
| 4 | 102 | $59 | $139 | $198 | $1.95 |
| **All** | **301** | **$133** | **$274** | **$407** | **$1.35** |

- Half of the finished tasks used less than $0.59 of worker time. The largest one used $5.76.
- The runs used about 699 million tokens. 92 % of them were text that the models read again from the cache, at a low price.
- The amounts are rounded, and they include about $6 for tasks that did not finish.
- For runs 1 and 2 and a part of run 3, the logs do not show the type of cache. We used the price of the one-hour cache, which all later sessions used.
- The assistant is not counted.

Later runs only checked the proof and are not counted here. For these checks, eight files in `parts/` got steps that need less time and memory. The mathematics did not change.

## Build

Lean 4.36.0. `lakefile.toml` names the exact version of each library.

```
lake exe cache get
lake build
```

[GitHub's computers](https://github.com/ckirman01/erdos_542_only_two/actions/workflows/build.yml) build the files with 4 cores and 16 GB of memory. A full build takes about 1 hour and 40 minutes.

## Credits and earlier work

This is not the first claim of the result.

- **Yinghui Yang and Huan He**, [Reciprocal sums under a least common multiple constraint](https://doi.org/10.5281/zenodo.25392123), preprint, 18 December 2026, not peer reviewed. They claim the same result, for every `n`, with computer help. By their own description, the part that a computer proof checker checked is conditional and does not cover the whole proof. Our proof started from their plan, and **the numbers in our tables come from their preprint**. The Lean files here prove every step for every `n`, with no open condition. Some steps for large `n` are different from theirs.
- **Erdős, Schinzel and Szekeres** made the conjecture (Erdős 1998, see [erdosproblems.com/542](https://www.erdosproblems.com/542)).
- **Y.-G. Chen** (1996) proved the bound 4699/4620 for `n > 172509`.
- **Libraries:** Mathlib, TauCeti, and PaperLib from [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), which has the bounds for prime numbers. The PaperLib files in `PaperLib/` are exact copies from there, and we did not write them.

## Hashes and time stamp

`SHA256SUMS` has the hash of every file here, except itself and its own time stamp. `SHA256SUMS.ots` is its [OpenTimestamps](https://opentimestamps.org) time stamp.

```
shasum -a 256 -c SHA256SUMS
ots verify SHA256SUMS.ots
```

The first complete version is commit `968134e` of 28 December 2026. Its hashes and its time stamp are in `first-version/`. The time stamp is in Bitcoin block 981896.

The version after the kernel checks is commit `7ad7e84` of 30 December 2026. Its hashes and its time stamp are in `second-version/`. The time stamp is in Bitcoin block 982254. The files in `parts/` did not change after it.

The version with only the PaperLib files that the proof uses is commit `e3a7959`. Its hashes and its time stamp are in `third-version/`. The time stamp is in Bitcoin block 982320, of 30 December 2026. After it, only this README and the hash list changed.

The version before the table of model use is commit `3d6be83`. Its hashes and its time stamp are in `fourth-version/`. The time stamp is in Bitcoin block 982362. After it, only this README and the hash list changed.

```
git checkout 968134e
shasum -a 256 -c SHA256SUMS
```

A time stamp shows that the files existed on that date. It does not show that the proof is correct.

## License

[Apache License 2.0](LICENSE).
