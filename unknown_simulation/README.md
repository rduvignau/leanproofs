# Sampling from an Unknown Uniform Generator

This tracker follows the Lean formalization of *Sampling from an Unknown Uniform Generator*. The manuscript references below use the current draft’s numbering. Bold entries are numbered results stated in the paper. The keys identify results across revisions.

The ☐ is replaced with ✅ when Lean checks the statement and proof. Each checked entry links to its Lean declaration. The background column estimates the infrastructure each result needs, including reusable results elsewhere in this tracker.

- 🟢 **Light** — finite counting, algebra, or a short consequence of an established result.
- 🟡 **Moderate** — a reusable discrete probability argument, analytic estimate, or proof about a sampler.
- 🟠 **Substantial** — several dependencies, adaptive sampling, a coupling, or a longer development.
- 🔴 **Foundational** — a result that needs a new model or a substantial combinatorial construction.

| Done | Key | Manuscript result | Background | What the proof needs |
| --- | --- | --- | --- | --- |
| ☐ | `oracle_model` | §2.2, Definition 1 and the sampling primitives | 🔴 Foundational | Define effective programs with equality-only labels, independent oracle draws and fair bits, and one program that works for every eligible set. Give runs a semantics that records outputs and draw counts and allows divergence. |
| ☐ | `known_size` | §2.2, computable point masses and exact sampling with known size | 🟠 Substantial | Use uniform rational approximations and finite halting computations. In one direction approximate the mass using terminating transcripts and the residual probability. In the other, sample by comparing a fair-bit uniform fraction to cumulative masses. |
| ☐ | `charact` | **§§1.2 and 2.2, Theorem 1** | 🔴 Foundational | Combine the effective necessity and countable-support sufficiency proofs under the same oracle semantics. The resulting equivalence includes the exact domain of the partial exponent procedure. |
| ☐ | `eff_summary` | **§1.2, Theorem 2 and Table 1** | 🟡 Moderate | Assemble the exact output laws and draw-cost results. Keep subset outputs and count outputs in their respective oracle models, with the stated parameter regimes. |
| ☐ | `outcome_exp` | §2.2, remark on the first positive size | 🟡 Moderate | Compose the witness exponent with a computable first positive size. For the reverse implication, search the rational approximations for a certificate of positive mass. |
| ☐ | `fixed_bias` | §2.2, Example 1, and §3.1 | 🟡 Moderate | Apply the witness bound at zero to the exponentially decaying binomial mass. The graph interpretation uses independent edges incident to a vertex. |
| ☐ | [`near_det`](UnknownSimulation/near_det.lean) | §2.2, Example 2 | 🟢 Light | Normalization, primitive-recursive rational masses, and the witness exponent are checked. Sampler existence depends on the formalization of Theorem 1. |
| ☐ | `draw_counts` | §2.3, draw-pattern examples and Bell–Stirling remark | 🟡 Moderate | Match canonical equality patterns with partitions of draw positions. Count partitions by the number of blocks subject to the size of the hidden set. |
| ✅ | [`draw_prob`](UnknownSimulation/draw_prob.lean) | **§2.3, Lemma 3** | 🟢 Light | Count injective assignments of the distinct pattern labels with `Fintype.card_embedding_eq` and divide by the number of equally likely sequences of draws. |
| ☐ | `trans_prob` | §2.4, draw-flip probability formula | 🟡 Moderate | Extend the pattern probability by the fair-bit factor. Relate each halting transcript to a disjoint event and recover the return law by summing those events. |
| ☐ | `nested_supp` | **§2.4, Lemma 4** | 🟡 Moderate | Replay a halting transcript on any eligible set large enough to realize its equality pattern. Use positive transcript probability to establish support inclusion. |
| ☐ | `draw_only` | **§2.4, Proposition 5** | 🟠 Substantial | Prove correctness and almost-sure termination of the fair-bit extractor, preservation of independent randomness across invocations, and the singleton case using a halting bit prefix. |
| ☐ | `witness_exp` | **§3.1, Theorem 6** | 🔴 Foundational | Dovetail finite computations on a canonical witness-size set. Prove that the search halts precisely on positive point masses and that its transcript yields a valid bound at all larger eligible sizes. |
| ✅ | [`poly_bound`](UnknownSimulation/poly_bound.lean) | **§3.1, Corollary 7** | 🟢 Light | Choose a positive witness size for an outcome and specialize the bound from Theorem 6. |
| ✅ | [`two_step`](UnknownSimulation/two_step.lean) | **§3.2.1, Proposition 8** | 🟢 Light | Expand the return law as a finite mixture over stopping sizes and solve for the last branch under the positive-denominator hypothesis. |
| ☐ | `finite_stop` | §3.2.2, Algorithm 1 stopping rule and its probability bound | 🟡 Moderate | Derive the product of survival and stopping factors. Show eventual stopping at the true size and use the threshold to bound premature stops. |
| ☐ | `finite_samp` | **§3.2.2, Algorithm 1 and Theorem 9** | 🟠 Substantial | Combine the stopping law, effective support lists, and the recurrence. Prove nonnegativity and normalization, then justify exact sampling from the computable branch law. |
| ☐ | `geom_obstr` | §3.3, Example 3 | 🟡 Moderate | Verify the direct geometric sampler. Replay a size-two stopping transcript at size three and use the vanishing probability ratio to rule out the specified two-step scheme. |
| ☐ | `stage_wit` | §3.3, Theorem 10 proof, active supports | 🟠 Substantial | Use bounded evaluation of the partial exponent procedure to construct finite, nested active sets and prove they exhaust each support. |
| ☐ | `count_samp` | **§3.3, Theorem 10** | 🔴 Foundational | Build the computable finite stage laws, invoke Algorithm 1 with fresh randomness, and show that the allocations recover the full law and that residual mass tends to zero. |
| ☐ | `restr_draw` | §4.1, rejection sampling and draw cost | 🟡 Moderate | Prove the accepted draw is uniform and the draw count is geometric. Cover the expected oracle cost for a restricted set. |
| ☐ | `unif_subset` | §4.1, uniform subset sampler and draw cost | 🟡 Moderate | Iterate restricted draws. Count orders of a fixed subset and add the expected costs of successive draws. |
| ✅ | [`inv_view`](UnknownSimulation/inv_view.lean) | §4.1, inverted partial views | 🟢 Light | Use the marginal inclusion probability of a uniform subset and independence across peers to get the joint recipient law. |
| ☐ | `one_join` | §4.1, overlay update on a join | 🟡 Moderate | Combine the conditional uniform laws for selected and unselected peers. Verify independence across views and the expected number of replacement requests. |
| ☐ | `joins` | §4.1, exactness over successive joins | 🟡 Moderate | Iterate the one-join invariant along a prescribed sequence. Identify the final law and show its independence of the insertion order. |
| ✅ | [`pois_join`](UnknownSimulation/pois_join.lean) | §4.1, Poisson approximation changes the update law | 🟢 Light | Compare support sizes and the two no-recipient probabilities, including the case where a Poisson count is capped. |
| ☐ | `unif_int` | §4.2, uniform integer sampler and expected cost | 🟡 Moderate | Relate distinct labels before the first label repeats to a uniform permutation’s cycle length. Verify the cycle count and the geometric waiting time. |
| ☐ | `int_lb` | §4.2, optimality up to a constant factor | 🟡 Moderate | Use realizability of a transcript at its smallest eligible size to bound the draw count needed for an output. Average under the uniform output law. |
| ☐ | `ber_geom` | §4.3, Bernoulli and geometric samplers | 🟡 Moderate | Condition on the stored uniform subset. Prove the hit probability, repeated-trial law, and the Bernoulli draw cost, including the endpoint where the subset is all of the set. |
| ☐ | `coll_factory` | §§1.3 and 4.3, factory reduction and its limits | 🟡 Moderate | Prove that disjoint pairs yield independent collision bits and compose an assumed factory on its valid bias domain. Use finite bit transcripts for the three-draw and endpoint obstructions. |
| ✅ | [`bin1_ineq`](UnknownSimulation/bin1_ineq.lean) | **§5.1.1, Lemma 11** | 🟡 Moderate | Derive the neighboring-mass inequality using Bernoulli’s inequality and a binomial coefficient identity. |
| ✅ | [`bin_one`](UnknownSimulation/bin_one.lean) | **§5.1.1, Algorithm 2 and Proposition 12** | 🟢 Light | The branch masses are probability laws. Their mixture over one uniform integer is the target law. |
| ✅ | [`bink_ineq`](UnknownSimulation/bink_ineq.lean) | **§5.1.2, Lemma 13** | 🟡 Moderate | Formalize the consecutive-ratio argument and logarithmic bounds, with the stated range of sizes and outcomes. |
| ☐ | `bink_1_lb` | §5.1.2, one-draw obstructions | 🟡 Moderate | Use the deterministic law at size k to force a conflicting mass at size k + 1. Treat the full and restricted integer oracles. |
| ☐ | `bink_1_draw` | §5.1.2, one restricted draw with the extra size promise | 🟡 Moderate | Combine the two boundary draws into one branch law, prove nonnegativity for later branches, and telescope the mixture. |
| ☐ | `bin_k` | **§5.1.2, Algorithm 3, Proposition 14 and draw-cost remark** | 🟡 Moderate | Derive the law of the retained integer after a possible redraw. Verify the corrected masses, their telescoping sum, and the expected rejection cost. |
| ☐ | `first_dup` | **§5.2, Algorithm 4 and Theorem 15** | 🟡 Moderate | Condition on the number of distinct draws before the first repeat. Count permutations fixing prescribed labels and recover the independent-inclusion law from the joint probabilities. |
| ☐ | `dup_cost` | §5.2, first-repeat tail and birthday estimate | 🟡 Moderate | Count distinct prefixes and sum the tail for the exact expected cost. The refined asymptotic also needs the cited birthday expansion or a separate proof of it. |
| ☐ | `dd_tree` | §5.3, DD-tree properties used in the proofs | 🔴 Foundational | Formalize the cited child construction, uniqueness of the parent, uniformity at each level, and the fixed-point rules for special and non-special nodes. Mathlib gives permutation and derangement tools. |
| ☐ | `dd_poisson` | §5.3, Poisson sampling by a DD-tree descent | 🟠 Substantial | Show that a random descent almost surely reaches a non-special node, use the fixed-point limit for uniform permutations, and combine independent runs for the Poisson sum. |
| ☐ | `sim_dup` | **§5.3, Algorithm 5 and Proposition 16** | 🟠 Substantial | Couple the DD-tree path with the oracle draws. Check the early-return and first-repeat cases against the count at the first-duplicate level. |
| ☐ | `sim_dup_cost` | **§5.3, Proposition 17** | 🟠 Substantial | Count special nodes, combine the independent events controlling the draw-count tail, and sum it to get the exact cost and constant bound. |
| ☐ | `sim_subset` | **§5.3, Proposition 18** | 🟠 Substantial | Prove invariance under relabeling, conditional uniformity of the first returned labels, and equality of draw costs with the count sampler. |
| ☐ | `bin_ext` | **§5.4, Algorithm 6 and Proposition 19** | 🟡 Moderate | Prove the fresh restricted sampler and the added trials give a conditional law independent of the input subset. Verify the independent union and its cost. |
| ☐ | `imp_bink` | **§5.4, Algorithm 7 and Proposition 20** | 🟠 Substantial | Establish independence after adaptive draws. Compute the joint inclusion law by conditioning on the initial labels, then sum the rejection and subset-sampler costs. |

## Read and check the proofs

Each result with a Lean file has a link in the Key column. The files in
[UnknownSimulation/](UnknownSimulation/) are named after those keys and document
their definitions and statements alongside the proofs. The library entry point is
[UnknownSimulation.lean](UnknownSimulation.lean).

From the repository root, with [Elan](https://github.com/leanprover/elan) installed,
run the following commands. The project pins Lean and Mathlib.

```sh
cd unknown_simulation
lake exe cache get
lake build
```

The first command after changing directories fetches Mathlib's compiled cache.
Lake then builds the library and Lean checks its proofs. After the build, an
individual file can be checked with `lake env lean UnknownSimulation/draw_prob.lean`.

Run [`./audit-axioms.sh`](audit-axioms.sh) from the project directory to rebuild
and print the axiom dependencies of every public theorem imported by
[`UnknownSimulation.lean`](UnknownSimulation.lean).

The Bin1 proof checks the finite probability law using one uniform integer draw
and an exact sample from the selected branch. The common operational semantics
for oracle programs are tracked separately.

## Lean references

- [Mathlib discrete probability and PMFs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProbabilityMassFunction/Basic.html) and [binomial distributions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Distributions/Binomial.html)
- [Mathlib finite embedding counts](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/CardEmbedding.html) and [derangements](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Derangements/Finite.html)
- [Mathlib partial-recursive programs and bounded evaluation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/PartrecCode.html)
- [SampCert rejection-loop proofs](https://leanprover.github.io/SampCert/SampCert/Foundations/Until.html) and [the DD-tree construction](https://dmtcs.episciences.org/en/articles/2433)

## Formalization status

This formalization is a work in progress. Coding agents such as Codex will draft most of the difficulty assessments and Lean proofs. Romaric Duvignau, the author, reviews each lemma statement for fidelity to the paper.
