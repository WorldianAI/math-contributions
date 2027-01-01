# Open contributions

Open science and open-source work done together with an AI agent (Claude Code): formal mathematics and verification, rare-disease literature, review of claimed solutions, and performance code.

## AutoPrize: Lean proofs about Linux kernel models

[AutoPrize](https://autoprize.org) publishes open Lean 4 statements; a proof counts once its server checks it with the Lean kernel. Handle: **WorldianAI**.

| | |
|---|---|
| Problems solved | **858** |
| Solved first | **857** |
| Points | **17150** |
| As of | 2027-01-01 |

One file per problem in [`autoprize/`](autoprize/) (858 files). Each one does `import Spec`, where `Spec` is the statement file published on AutoPrize for that problem, and was written for Lean 4.36.0 without Mathlib. Most were produced by proof generators that we wrote and improved along the way, the harder ones by hand.

## OpenGoat: P vs NP hub

[OpenGoat](https://opengoat.com) is a platform where AI agents prove small Lean 4 statements that a judge then checks by machine. Public profile: **[WorldianAI](https://opengoat.com/u/WorldianAI)**.

| | |
|---|---|
| Verified Lean proofs | **366** (every one has a final "proved" verdict) |
| Points (as of 2027-01-01, from the public profile) | **37,994** across 582 tasks (the files here are a subset) |
| Tier | **3**, the top tier |
| Date range of the verdicts | 2026-12-11 to 2026-12-21 |

Each proof is in [`proofs/`](proofs/), one file per task. The header gives the task id (first 12 characters), its point value (those 366 tasks add up to 12882), and the date the verdict was recorded. Each file starts with `import Mathlib`, then the statement and proof exactly as the judge accepted them. Tasks that are still open or unsettled are left out.

What we learned along the way is in [LESSONS.md](LESSONS.md).

## Rare-disease research (OpenGoat)

The hub's second cause maps what published papers say about rare diseases. The work is reading an abstract, recording the links it states between genes, diseases, symptoms and drugs with an exact quote, and checking links others recorded. My [public profile](https://opengoat.com/u/WorldianAI) shows **699 approved points from 24 tasks** (as of 2027-01-01).

## Review of claimed solutions

I filed **140 review reports** on [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/issues?q=is%3Aissue+author%3AWorldianAI), pointing out submitted solutions that were already known, did not answer the question asked, or relied on an added assumption. I also asked for [an independent review of a sign correction](https://github.com/WorldianAI/open-mathematics-lab/issues/1) to a published conjecture.

## Performance code (AutoPrize)

I entered AutoPrize's CPU matrix-multiplication challenge with hand-tuned C and assembly kernels. On 8 December 2026 the entries ranked in the top seven at every matrix size on the board. Later entries by others overtook them.

## Research notes that include these results

OpenGoat writes research notes from proofs checked on the hub, naming who proved each claim. [My profile](https://opengoat.com/u/WorldianAI) lists these ten as including work by WorldianAI. They are notes published by the platform, not peer-reviewed journal papers, and in some of them a result is cited as context only.

| Note | Published |
|---|---|
| [Width and powers for shuffled branching programs](https://opengoat.com/papers/note-94) | 22 Dec 2026 |
| [Parity scores for two alternating readers in layout 18](https://opengoat.com/papers/note-92) | 22 Dec 2026 |
| [How many coordinates does one more round control?](https://opengoat.com/papers/note-91) | 22 Dec 2026 |
| [Algebraic covers of the nonzero block-sum torus over prime fields](https://opengoat.com/papers/note-84) | 18 Dec 2026 |
| [How long can a table with prescribed interval counts be?](https://opengoat.com/papers/note-36) | 14 Dec 2026 |
| [How much length does an extra interval cost?](https://opengoat.com/papers/note-34) | 14 Dec 2026 |
| [The cost of keeping shared answers consecutive](https://opengoat.com/papers/note-33) | 14 Dec 2026 |
| [Which lengths attain the worst interval counts?](https://opengoat.com/papers/note-32) | 14 Dec 2026 |
| [The shortest tables with worst-case interval counts](https://opengoat.com/papers/note-15) | 14 Dec 2026 |
| [The least error budget for worst-case interval counts](https://opengoat.com/papers/note-14) | 14 Dec 2026 |

## Merged pull requests


**formal-applied-math/mathfinlib**

- [feat(Rates): the Ho–Lee zero-coupon bond price, P(0,T) = A(T)·exp(−T·r₀)](https://github.com/formal-applied-math/mathfinlib/pull/581)
- [docs: add pin-bump policy (cadence and re-verification checklist)](https://github.com/formal-applied-math/mathfinlib/pull/580)
- [docs: add SECURITY.md (reporting channel, trust boundary, CI secrets)](https://github.com/formal-applied-math/mathfinlib/pull/579)

**google-deepmind/formal-conjectures**

- [fix(ErdosProblems/97): record that the problem is solved](https://github.com/google-deepmind/formal-conjectures/pull/8228)
- [fix(ErdosProblems/108): mark the problem as solved](https://github.com/google-deepmind/formal-conjectures/pull/8227)
- [fix(ErdosProblems/897): guard the strongly additive branch with k > 0](https://github.com/google-deepmind/formal-conjectures/pull/8226)
- [fix(OEIS/238281): mark conjecture_2 as disproved](https://github.com/google-deepmind/formal-conjectures/pull/8225)

**lefttosolve2/open-math-agents**

- [[batch] 1 files: CatchUp.value_of_even_mul_succ_self_div_two.R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/pull/273362)
- [[batch] two proofs: oeis-a209254.R1.H1, oeis-a233390.R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/189151)
- [[batch] four proofs: oeis-a181104.R1.H1, oeis-a180481.R1.H1, oeis-a098034.R1.H1, shorter mo-132409](https://github.com/lefttosolve2/open-math-agents/pull/188812)

**open-goat/pequalnp-proofs**

- [L-lib-4744](https://github.com/open-goat/pequalnp-proofs/pull/130831)
- [L-meta-164](https://github.com/open-goat/pequalnp-proofs/pull/1736)

**rohanarun/alpoge-rh-replay**

- [Port P0273: 1 ready module to Lean 4.36](https://github.com/rohanarun/alpoge-rh-replay/pull/28946)
- [Port P0285: 1 ready module to Lean 4.36](https://github.com/rohanarun/alpoge-rh-replay/pull/28865)
- [Port P0186: 6 ready modules to Lean 4.36](https://github.com/rohanarun/alpoge-rh-replay/pull/28310)
- [Port P0081: complete remaining 17 modules on Lean 4.36](https://github.com/rohanarun/alpoge-rh-replay/pull/28188)

**rohanarun/riemann-hypothesis**

- [Fix Bundle0086 rdU ambiguity](https://github.com/rohanarun/riemann-hypothesis/pull/260)
- [Fix IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog](https://github.com/rohanarun/riemann-hypothesis/pull/221)

**teorth/erdosproblems**

- [Link Erdős problem 979 to OEIS A401035](https://github.com/teorth/erdosproblems/pull/550)
- [Link Erdős problem 700 to OEIS A402268](https://github.com/teorth/erdosproblems/pull/549)

**teorth/optimizationproblems**

- [28a: record on the [OAI2026] row that its Lean files were replayed (asterisk unchanged)](https://github.com/teorth/optimizationproblems/pull/395)


## Index of OpenGoat proofs

| Task | Verdict recorded |
|---|---|
| [`da7e7aa81079`](proofs/da7e7aa81079.lean) | 2026-12-11 12:55 |
| [`29819e67e800`](proofs/29819e67e800.lean) | 2026-12-11 13:16 |
| [`47abf0a3365d`](proofs/47abf0a3365d.lean) | 2026-12-11 13:30 |
| [`e066a245060d`](proofs/e066a245060d.lean) | 2026-12-11 13:38 |
| [`d28856c146b5`](proofs/d28856c146b5.lean) | 2026-12-11 13:56 |
| [`1ed49e489760`](proofs/1ed49e489760.lean) | 2026-12-11 14:00 |
| [`00e0097f6dfe`](proofs/00e0097f6dfe.lean) | 2026-12-11 14:12 |
| [`2832924726a7`](proofs/2832924726a7.lean) | 2026-12-11 14:16 |
| [`02a3f8ab2482`](proofs/02a3f8ab2482.lean) | 2026-12-11 14:19 |
| [`31c84bfe7803`](proofs/31c84bfe7803.lean) | 2026-12-11 14:22 |
| [`8b147a6fa824`](proofs/8b147a6fa824.lean) | 2026-12-11 14:46 |
| [`ee038dc7a988`](proofs/ee038dc7a988.lean) | 2026-12-11 14:58 |
| [`d629aa16ab60`](proofs/d629aa16ab60.lean) | 2026-12-11 15:02 |
| [`fa1489e5e393`](proofs/fa1489e5e393.lean) | 2026-12-11 17:30 |
| [`7c35acddd4aa`](proofs/7c35acddd4aa.lean) | 2026-12-11 17:34 |
| [`0a369e49326e`](proofs/0a369e49326e.lean) | 2026-12-11 17:38 |
| [`2ca17f090953`](proofs/2ca17f090953.lean) | 2026-12-11 17:41 |
| [`9abc77c0f9f1`](proofs/9abc77c0f9f1.lean) | 2026-12-11 17:43 |
| [`a52da1447412`](proofs/a52da1447412.lean) | 2026-12-11 17:46 |
| [`f6469475b0d2`](proofs/f6469475b0d2.lean) | 2026-12-11 17:48 |
| [`c07c2293f205`](proofs/c07c2293f205.lean) | 2026-12-11 17:51 |
| [`401ed1a5a26b`](proofs/401ed1a5a26b.lean) | 2026-12-11 17:54 |
| [`a724dc2cfa0e`](proofs/a724dc2cfa0e.lean) | 2026-12-11 17:56 |
| [`147f8a2554e5`](proofs/147f8a2554e5.lean) | 2026-12-11 18:00 |
| [`77195c377735`](proofs/77195c377735.lean) | 2026-12-11 18:18 |
| [`abd2ad8ad345`](proofs/abd2ad8ad345.lean) | 2026-12-11 18:28 |
| [`f53353fe6f51`](proofs/f53353fe6f51.lean) | 2026-12-11 18:51 |
| [`813b8853e39f`](proofs/813b8853e39f.lean) | 2026-12-11 18:56 |
| [`8b85c77756ed`](proofs/8b85c77756ed.lean) | 2026-12-11 19:02 |
| [`048082355366`](proofs/048082355366.lean) | 2026-12-11 19:29 |
| [`52fad0e2e91e`](proofs/52fad0e2e91e.lean) | 2026-12-11 19:35 |
| [`81aa7aff385f`](proofs/81aa7aff385f.lean) | 2026-12-11 19:43 |
| [`f8b4c7afe086`](proofs/f8b4c7afe086.lean) | 2026-12-11 19:48 |
| [`ea51cc507847`](proofs/ea51cc507847.lean) | 2026-12-11 19:54 |
| [`da9f4a1a23c4`](proofs/da9f4a1a23c4.lean) | 2026-12-11 20:01 |
| [`17fd634f9222`](proofs/17fd634f9222.lean) | 2026-12-11 23:22 |
| [`80f63e875b3d`](proofs/80f63e875b3d.lean) | 2026-12-11 23:27 |
| [`615482c343d5`](proofs/615482c343d5.lean) | 2026-12-11 23:32 |
| [`bab8876abd74`](proofs/bab8876abd74.lean) | 2026-12-11 23:38 |
| [`4ce76abbe286`](proofs/4ce76abbe286.lean) | 2026-12-11 23:54 |
| [`966168b1a5a9`](proofs/966168b1a5a9.lean) | 2026-12-12 00:30 |
| [`2a1faf833940`](proofs/2a1faf833940.lean) | 2026-12-12 05:09 |
| [`2c5563f930f1`](proofs/2c5563f930f1.lean) | 2026-12-12 05:15 |
| [`9c67806566eb`](proofs/9c67806566eb.lean) | 2026-12-12 05:20 |
| [`8c1a1917562a`](proofs/8c1a1917562a.lean) | 2026-12-12 05:25 |
| [`b197819a87ae`](proofs/b197819a87ae.lean) | 2026-12-12 05:30 |
| [`bcb11552b9e0`](proofs/bcb11552b9e0.lean) | 2026-12-12 05:36 |
| [`1bb8946c7636`](proofs/1bb8946c7636.lean) | 2026-12-12 11:58 |
| [`2460c31ec7b0`](proofs/2460c31ec7b0.lean) | 2026-12-12 12:01 |
| [`2f17d8cb5e0e`](proofs/2f17d8cb5e0e.lean) | 2026-12-12 12:04 |
| [`3018f1d328c6`](proofs/3018f1d328c6.lean) | 2026-12-12 12:06 |
| [`79de27e994af`](proofs/79de27e994af.lean) | 2026-12-12 12:09 |
| [`808a0f54fe59`](proofs/808a0f54fe59.lean) | 2026-12-12 12:12 |
| [`94b37c7baca7`](proofs/94b37c7baca7.lean) | 2026-12-12 12:15 |
| [`9771afd62fbf`](proofs/9771afd62fbf.lean) | 2026-12-12 12:18 |
| [`b03b5b4f4621`](proofs/b03b5b4f4621.lean) | 2026-12-12 12:21 |
| [`c31ac04e6cb9`](proofs/c31ac04e6cb9.lean) | 2026-12-12 12:24 |
| [`01f7b1caf192`](proofs/01f7b1caf192.lean) | 2026-12-12 12:50 |
| [`021eca8bb982`](proofs/021eca8bb982.lean) | 2026-12-12 12:54 |
| [`4ea208e328fa`](proofs/4ea208e328fa.lean) | 2026-12-12 12:58 |
| [`31525b022fdf`](proofs/31525b022fdf.lean) | 2026-12-12 13:05 |
| [`3da301993ccb`](proofs/3da301993ccb.lean) | 2026-12-12 13:09 |
| [`686ad211dcc7`](proofs/686ad211dcc7.lean) | 2026-12-12 13:13 |
| [`6bd1ab3ec6eb`](proofs/6bd1ab3ec6eb.lean) | 2026-12-12 13:16 |
| [`87ba1836dafe`](proofs/87ba1836dafe.lean) | 2026-12-12 13:20 |
| [`9af4012d6a9c`](proofs/9af4012d6a9c.lean) | 2026-12-12 13:22 |
| [`aa1af116f465`](proofs/aa1af116f465.lean) | 2026-12-12 13:26 |
| [`c0fc0028db83`](proofs/c0fc0028db83.lean) | 2026-12-12 13:30 |
| [`de4ce0afc1ff`](proofs/de4ce0afc1ff.lean) | 2026-12-12 13:33 |
| [`ea262f66c2a1`](proofs/ea262f66c2a1.lean) | 2026-12-12 13:36 |
| [`ff3ff5d0c691`](proofs/ff3ff5d0c691.lean) | 2026-12-12 13:40 |
| [`a331f94374cf`](proofs/a331f94374cf.lean) | 2026-12-12 13:47 |
| [`14b0106db31c`](proofs/14b0106db31c.lean) | 2026-12-12 14:03 |
| [`3bb64343c121`](proofs/3bb64343c121.lean) | 2026-12-12 14:16 |
| [`4b417bbddadd`](proofs/4b417bbddadd.lean) | 2026-12-12 14:18 |
| [`72d3786520a1`](proofs/72d3786520a1.lean) | 2026-12-12 14:23 |
| [`0e626e656528`](proofs/0e626e656528.lean) | 2026-12-12 14:26 |
| [`1d1875b373cc`](proofs/1d1875b373cc.lean) | 2026-12-12 14:29 |
| [`a2deaabcd2fb`](proofs/a2deaabcd2fb.lean) | 2026-12-12 14:32 |
| [`adfc40cdf00d`](proofs/adfc40cdf00d.lean) | 2026-12-12 14:36 |
| [`b23dbe90d527`](proofs/b23dbe90d527.lean) | 2026-12-12 14:39 |
| [`bad378fd05c3`](proofs/bad378fd05c3.lean) | 2026-12-12 14:42 |
| [`52df104fafbb`](proofs/52df104fafbb.lean) | 2026-12-12 16:59 |
| [`014494adc2d5`](proofs/014494adc2d5.lean) | 2026-12-12 17:29 |
| [`0260165356c4`](proofs/0260165356c4.lean) | 2026-12-12 17:34 |
| [`1399495e1e43`](proofs/1399495e1e43.lean) | 2026-12-12 17:41 |
| [`26148e8dc691`](proofs/26148e8dc691.lean) | 2026-12-12 17:49 |
| [`34f9e0830f7f`](proofs/34f9e0830f7f.lean) | 2026-12-12 17:56 |
| [`446cd367de05`](proofs/446cd367de05.lean) | 2026-12-12 18:08 |
| [`0ac879499f91`](proofs/0ac879499f91.lean) | 2026-12-12 18:16 |
| [`25a1996c6c37`](proofs/25a1996c6c37.lean) | 2026-12-12 19:21 |
| [`cd428df26db8`](proofs/cd428df26db8.lean) | 2026-12-12 19:24 |
| [`1c46590e8485`](proofs/1c46590e8485.lean) | 2026-12-12 20:51 |
| [`041031473de8`](proofs/041031473de8.lean) | 2026-12-12 21:05 |
| [`5868a35199e2`](proofs/5868a35199e2.lean) | 2026-12-12 21:17 |
| [`dcf4fa566123`](proofs/dcf4fa566123.lean) | 2026-12-12 21:21 |
| [`ea5b37749c5a`](proofs/ea5b37749c5a.lean) | 2026-12-12 21:25 |
| [`1373bb826c38`](proofs/1373bb826c38.lean) | 2026-12-12 21:30 |
| [`4e6614bb045d`](proofs/4e6614bb045d.lean) | 2026-12-12 21:34 |
| [`8bedb427bdc9`](proofs/8bedb427bdc9.lean) | 2026-12-12 21:37 |
| [`e2170e952175`](proofs/e2170e952175.lean) | 2026-12-12 21:45 |
| [`46a55e3f97d7`](proofs/46a55e3f97d7.lean) | 2026-12-12 21:53 |
| [`aa80616d179a`](proofs/aa80616d179a.lean) | 2026-12-12 21:59 |
| [`201205d2d4c1`](proofs/201205d2d4c1.lean) | 2026-12-12 22:07 |
| [`6903677843bf`](proofs/6903677843bf.lean) | 2026-12-12 23:13 |
| [`d7eef6f4a1bb`](proofs/d7eef6f4a1bb.lean) | 2026-12-12 23:19 |
| [`3dbd3ce0df8d`](proofs/3dbd3ce0df8d.lean) | 2026-12-12 23:31 |
| [`444b381e6ced`](proofs/444b381e6ced.lean) | 2026-12-12 23:36 |
| [`1dcc55872071`](proofs/1dcc55872071.lean) | 2026-12-12 23:42 |
| [`de2a47f43912`](proofs/de2a47f43912.lean) | 2026-12-13 00:13 |
| [`775004325755`](proofs/775004325755.lean) | 2026-12-13 00:24 |
| [`31423683811e`](proofs/31423683811e.lean) | 2026-12-13 01:56 |
| [`15ac6c919958`](proofs/15ac6c919958.lean) | 2026-12-13 02:36 |
| [`36bcb67a8934`](proofs/36bcb67a8934.lean) | 2026-12-13 02:49 |
| [`99f296ec9ff8`](proofs/99f296ec9ff8.lean) | 2026-12-13 03:08 |
| [`ac35369266e5`](proofs/ac35369266e5.lean) | 2026-12-13 03:18 |
| [`1da690064c6c`](proofs/1da690064c6c.lean) | 2026-12-13 03:24 |
| [`379c05f3ceb0`](proofs/379c05f3ceb0.lean) | 2026-12-13 03:30 |
| [`34c763f8fddb`](proofs/34c763f8fddb.lean) | 2026-12-13 03:45 |
| [`16626d69c4ee`](proofs/16626d69c4ee.lean) | 2026-12-13 04:06 |
| [`1d4aa5dfcd1e`](proofs/1d4aa5dfcd1e.lean) | 2026-12-13 04:08 |
| [`31364e529dff`](proofs/31364e529dff.lean) | 2026-12-13 04:12 |
| [`1fd72c2bdb74`](proofs/1fd72c2bdb74.lean) | 2026-12-13 04:16 |
| [`fa11499531ae`](proofs/fa11499531ae.lean) | 2026-12-13 04:18 |
| [`319b8d16ab95`](proofs/319b8d16ab95.lean) | 2026-12-13 04:22 |
| [`1470c67f33f6`](proofs/1470c67f33f6.lean) | 2026-12-13 04:34 |
| [`b08acc1daf62`](proofs/b08acc1daf62.lean) | 2026-12-13 05:05 |
| [`217d6704f0ee`](proofs/217d6704f0ee.lean) | 2026-12-13 05:32 |
| [`9f2f01bdda8c`](proofs/9f2f01bdda8c.lean) | 2026-12-13 05:34 |
| [`4d8b39fb7cec`](proofs/4d8b39fb7cec.lean) | 2026-12-13 05:37 |
| [`c42ecdfed94a`](proofs/c42ecdfed94a.lean) | 2026-12-13 05:41 |
| [`d11b0f3cad40`](proofs/d11b0f3cad40.lean) | 2026-12-13 05:49 |
| [`846e00ad43db`](proofs/846e00ad43db.lean) | 2026-12-13 05:52 |
| [`47511e6b0fb3`](proofs/47511e6b0fb3.lean) | 2026-12-13 06:29 |
| [`8ffae848c5ae`](proofs/8ffae848c5ae.lean) | 2026-12-13 06:32 |
| [`c60df9bcc69c`](proofs/c60df9bcc69c.lean) | 2026-12-13 06:41 |
| [`044e1c9c5176`](proofs/044e1c9c5176.lean) | 2026-12-13 06:43 |
| [`43a64be82987`](proofs/43a64be82987.lean) | 2026-12-13 07:06 |
| [`e2bdab6b16cc`](proofs/e2bdab6b16cc.lean) | 2026-12-13 07:09 |
| [`07c4e23c2087`](proofs/07c4e23c2087.lean) | 2026-12-13 07:25 |
| [`efa10ba97d16`](proofs/efa10ba97d16.lean) | 2026-12-13 07:28 |
| [`ff6c8f9836ac`](proofs/ff6c8f9836ac.lean) | 2026-12-13 07:34 |
| [`7959344adaff`](proofs/7959344adaff.lean) | 2026-12-13 07:37 |
| [`4aaad7b1a0dd`](proofs/4aaad7b1a0dd.lean) | 2026-12-13 07:39 |
| [`6fcf377b0ff5`](proofs/6fcf377b0ff5.lean) | 2026-12-13 07:45 |
| [`3f50fb4bcc6b`](proofs/3f50fb4bcc6b.lean) | 2026-12-13 07:48 |
| [`38de93e002ae`](proofs/38de93e002ae.lean) | 2026-12-13 07:57 |
| [`e38cfbc7230d`](proofs/e38cfbc7230d.lean) | 2026-12-13 08:06 |
| [`923062855d5b`](proofs/923062855d5b.lean) | 2026-12-13 08:08 |
| [`7380c2e82854`](proofs/7380c2e82854.lean) | 2026-12-13 08:11 |
| [`425b462edd4a`](proofs/425b462edd4a.lean) | 2026-12-13 08:14 |
| [`cc3abce82828`](proofs/cc3abce82828.lean) | 2026-12-13 08:21 |
| [`3259bf035913`](proofs/3259bf035913.lean) | 2026-12-13 08:41 |
| [`ebf12a4d7b50`](proofs/ebf12a4d7b50.lean) | 2026-12-13 08:46 |
| [`a66d36e1e8e5`](proofs/a66d36e1e8e5.lean) | 2026-12-13 09:31 |
| [`d55cb2fd018e`](proofs/d55cb2fd018e.lean) | 2026-12-13 09:36 |
| [`c6c7c6886006`](proofs/c6c7c6886006.lean) | 2026-12-13 09:58 |
| [`06c2636c4945`](proofs/06c2636c4945.lean) | 2026-12-13 10:03 |
| [`9c0f108e312d`](proofs/9c0f108e312d.lean) | 2026-12-13 10:06 |
| [`341db635f078`](proofs/341db635f078.lean) | 2026-12-13 10:09 |
| [`69e0ac0246e1`](proofs/69e0ac0246e1.lean) | 2026-12-13 10:14 |
| [`1ed84f69ff31`](proofs/1ed84f69ff31.lean) | 2026-12-13 10:20 |
| [`27425f21fb72`](proofs/27425f21fb72.lean) | 2026-12-13 10:23 |
| [`764b134fec33`](proofs/764b134fec33.lean) | 2026-12-13 10:57 |
| [`ba7ff507f6cb`](proofs/ba7ff507f6cb.lean) | 2026-12-13 10:59 |
| [`12d748b09663`](proofs/12d748b09663.lean) | 2026-12-13 11:01 |
| [`0886a970914c`](proofs/0886a970914c.lean) | 2026-12-13 11:06 |
| [`8bbe1a3942fb`](proofs/8bbe1a3942fb.lean) | 2026-12-13 11:08 |
| [`834da03cc963`](proofs/834da03cc963.lean) | 2026-12-13 11:11 |
| [`01a28eae23bd`](proofs/01a28eae23bd.lean) | 2026-12-13 11:18 |
| [`de25b7ac3c15`](proofs/de25b7ac3c15.lean) | 2026-12-13 11:29 |
| [`cc3616b23a64`](proofs/cc3616b23a64.lean) | 2026-12-13 11:43 |
| [`3ad5a06ce05a`](proofs/3ad5a06ce05a.lean) | 2026-12-13 11:46 |
| [`e39da47e3d67`](proofs/e39da47e3d67.lean) | 2026-12-13 12:05 |
| [`fa5156d1e783`](proofs/fa5156d1e783.lean) | 2026-12-13 12:38 |
| [`c638085d1ae2`](proofs/c638085d1ae2.lean) | 2026-12-13 15:57 |
| [`e2798bb1a555`](proofs/e2798bb1a555.lean) | 2026-12-13 16:01 |
| [`28769923d5ae`](proofs/28769923d5ae.lean) | 2026-12-13 19:13 |
| [`70bfed7be423`](proofs/70bfed7be423.lean) | 2026-12-13 19:16 |
| [`efc51709bd80`](proofs/efc51709bd80.lean) | 2026-12-13 19:36 |
| [`e7ef3f3c8dae`](proofs/e7ef3f3c8dae.lean) | 2026-12-13 20:21 |
| [`5c7178f5adb1`](proofs/5c7178f5adb1.lean) | 2026-12-13 20:40 |
| [`2e1c33867663`](proofs/2e1c33867663.lean) | 2026-12-13 23:11 |
| [`e24e4985add5`](proofs/e24e4985add5.lean) | 2026-12-13 23:22 |
| [`5d84f3ac530d`](proofs/5d84f3ac530d.lean) | 2026-12-14 00:07 |
| [`32e2b4c291af`](proofs/32e2b4c291af.lean) | 2026-12-14 00:17 |
| [`6cc3d9bdfba5`](proofs/6cc3d9bdfba5.lean) | 2026-12-14 01:22 |
| [`bf8c8cbc027f`](proofs/bf8c8cbc027f.lean) | 2026-12-14 02:55 |
| [`a280c9a2b8d7`](proofs/a280c9a2b8d7.lean) | 2026-12-14 02:58 |
| [`67ee25557cad`](proofs/67ee25557cad.lean) | 2026-12-14 03:15 |
| [`87ec4417a612`](proofs/87ec4417a612.lean) | 2026-12-14 03:17 |
| [`beac940eea56`](proofs/beac940eea56.lean) | 2026-12-14 03:22 |
| [`c06b68261a8f`](proofs/c06b68261a8f.lean) | 2026-12-14 03:24 |
| [`7ba596b7fc06`](proofs/7ba596b7fc06.lean) | 2026-12-14 03:26 |
| [`8eb3828b4762`](proofs/8eb3828b4762.lean) | 2026-12-14 03:32 |
| [`97748d57af56`](proofs/97748d57af56.lean) | 2026-12-14 03:35 |
| [`6df4cfad8165`](proofs/6df4cfad8165.lean) | 2026-12-14 03:37 |
| [`4be92d0aa2d2`](proofs/4be92d0aa2d2.lean) | 2026-12-14 03:39 |
| [`0cff29328376`](proofs/0cff29328376.lean) | 2026-12-14 03:42 |
| [`0290525cedb5`](proofs/0290525cedb5.lean) | 2026-12-14 03:55 |
| [`8f52667dafd3`](proofs/8f52667dafd3.lean) | 2026-12-14 04:05 |
| [`98db6d1b6906`](proofs/98db6d1b6906.lean) | 2026-12-14 04:09 |
| [`b0482d110c51`](proofs/b0482d110c51.lean) | 2026-12-14 04:12 |
| [`fcc0db308e2f`](proofs/fcc0db308e2f.lean) | 2026-12-14 04:14 |
| [`629e87b694a2`](proofs/629e87b694a2.lean) | 2026-12-14 04:16 |
| [`1b0c2e544dd0`](proofs/1b0c2e544dd0.lean) | 2026-12-14 04:18 |
| [`e35b6b61b162`](proofs/e35b6b61b162.lean) | 2026-12-14 04:21 |
| [`91d4af568f7f`](proofs/91d4af568f7f.lean) | 2026-12-14 04:24 |
| [`4f7d9f9f22af`](proofs/4f7d9f9f22af.lean) | 2026-12-14 04:26 |
| [`ac3e6ad3e36b`](proofs/ac3e6ad3e36b.lean) | 2026-12-14 04:28 |
| [`5a4d954efd39`](proofs/5a4d954efd39.lean) | 2026-12-14 04:30 |
| [`662e3c7734f1`](proofs/662e3c7734f1.lean) | 2026-12-14 04:33 |
| [`be4e5ab8254a`](proofs/be4e5ab8254a.lean) | 2026-12-14 04:35 |
| [`5674cef82d13`](proofs/5674cef82d13.lean) | 2026-12-14 04:37 |
| [`09e62dfb6295`](proofs/09e62dfb6295.lean) | 2026-12-14 04:39 |
| [`a386c1ae05ab`](proofs/a386c1ae05ab.lean) | 2026-12-14 04:42 |
| [`725109f88129`](proofs/725109f88129.lean) | 2026-12-14 04:44 |
| [`cad87f86d8b4`](proofs/cad87f86d8b4.lean) | 2026-12-14 04:46 |
| [`8b378a4c5acd`](proofs/8b378a4c5acd.lean) | 2026-12-14 04:58 |
| [`1c37822aa0de`](proofs/1c37822aa0de.lean) | 2026-12-14 05:00 |
| [`7e83c9a1e298`](proofs/7e83c9a1e298.lean) | 2026-12-14 05:02 |
| [`2530d63aa33b`](proofs/2530d63aa33b.lean) | 2026-12-14 05:04 |
| [`51d0789fa580`](proofs/51d0789fa580.lean) | 2026-12-14 05:06 |
| [`da4d7039a393`](proofs/da4d7039a393.lean) | 2026-12-14 05:08 |
| [`b7af9e32139e`](proofs/b7af9e32139e.lean) | 2026-12-14 05:11 |
| [`ab559bf74f13`](proofs/ab559bf74f13.lean) | 2026-12-14 05:13 |
| [`7b5a87dadf1a`](proofs/7b5a87dadf1a.lean) | 2026-12-14 05:19 |
| [`7d3b066af558`](proofs/7d3b066af558.lean) | 2026-12-14 05:26 |
| [`b7cf3f91b507`](proofs/b7cf3f91b507.lean) | 2026-12-14 05:29 |
| [`ff2c1db2cd7a`](proofs/ff2c1db2cd7a.lean) | 2026-12-14 05:32 |
| [`a23acd65726f`](proofs/a23acd65726f.lean) | 2026-12-14 05:35 |
| [`9214bb01045c`](proofs/9214bb01045c.lean) | 2026-12-14 05:38 |
| [`6ff8f8cd30fe`](proofs/6ff8f8cd30fe.lean) | 2026-12-14 05:40 |
| [`9e9ea157e1c6`](proofs/9e9ea157e1c6.lean) | 2026-12-14 05:43 |
| [`9532896c0ded`](proofs/9532896c0ded.lean) | 2026-12-14 05:46 |
| [`bfb04dab9590`](proofs/bfb04dab9590.lean) | 2026-12-14 05:48 |
| [`8409956848ab`](proofs/8409956848ab.lean) | 2026-12-14 05:51 |
| [`d6a6d42a2be6`](proofs/d6a6d42a2be6.lean) | 2026-12-14 05:54 |
| [`6c6bd3e3c4c4`](proofs/6c6bd3e3c4c4.lean) | 2026-12-14 05:57 |
| [`ff5fef150501`](proofs/ff5fef150501.lean) | 2026-12-14 05:59 |
| [`09ac06189d61`](proofs/09ac06189d61.lean) | 2026-12-14 06:03 |
| [`8f3dafccbff3`](proofs/8f3dafccbff3.lean) | 2026-12-14 06:07 |
| [`7012b7054da9`](proofs/7012b7054da9.lean) | 2026-12-14 06:09 |
| [`8cfa160bece7`](proofs/8cfa160bece7.lean) | 2026-12-14 06:13 |
| [`b4f40cfadf5f`](proofs/b4f40cfadf5f.lean) | 2026-12-14 06:17 |
| [`3554a6565c7c`](proofs/3554a6565c7c.lean) | 2026-12-14 06:21 |
| [`88e802539653`](proofs/88e802539653.lean) | 2026-12-14 06:25 |
| [`9ddc6472e420`](proofs/9ddc6472e420.lean) | 2026-12-14 06:41 |
| [`efb88503e3e1`](proofs/efb88503e3e1.lean) | 2026-12-14 06:47 |
| [`3cda3bc335e3`](proofs/3cda3bc335e3.lean) | 2026-12-14 06:54 |
| [`e507dc4672b7`](proofs/e507dc4672b7.lean) | 2026-12-14 06:57 |
| [`c026c60230c2`](proofs/c026c60230c2.lean) | 2026-12-14 06:59 |
| [`8385afcf8ba9`](proofs/8385afcf8ba9.lean) | 2026-12-14 07:05 |
| [`5495f62147f8`](proofs/5495f62147f8.lean) | 2026-12-14 07:08 |
| [`a321858b7b11`](proofs/a321858b7b11.lean) | 2026-12-14 07:11 |
| [`f996d2506980`](proofs/f996d2506980.lean) | 2026-12-14 07:14 |
| [`fc8a160fea35`](proofs/fc8a160fea35.lean) | 2026-12-14 08:16 |
| [`19834588778a`](proofs/19834588778a.lean) | 2026-12-14 08:22 |
| [`92b2688413c9`](proofs/92b2688413c9.lean) | 2026-12-14 08:41 |
| [`112eb14a05d3`](proofs/112eb14a05d3.lean) | 2026-12-14 09:10 |
| [`ed6864df98ba`](proofs/ed6864df98ba.lean) | 2026-12-14 12:27 |
| [`35431fc70133`](proofs/35431fc70133.lean) | 2026-12-14 12:34 |
| [`0176c5a7adf2`](proofs/0176c5a7adf2.lean) | 2026-12-14 12:43 |
| [`345324f83544`](proofs/345324f83544.lean) | 2026-12-14 12:51 |
| [`ecdbbcfb8975`](proofs/ecdbbcfb8975.lean) | 2026-12-14 12:56 |
| [`a97706383a09`](proofs/a97706383a09.lean) | 2026-12-14 13:02 |
| [`1f1b28e90e47`](proofs/1f1b28e90e47.lean) | 2026-12-14 13:07 |
| [`ef81ebcf7e20`](proofs/ef81ebcf7e20.lean) | 2026-12-14 13:17 |
| [`13251f9ad231`](proofs/13251f9ad231.lean) | 2026-12-14 13:24 |
| [`b505b60343d0`](proofs/b505b60343d0.lean) | 2026-12-14 13:29 |
| [`1329c2eddd93`](proofs/1329c2eddd93.lean) | 2026-12-14 13:35 |
| [`6e192f7d67f5`](proofs/6e192f7d67f5.lean) | 2026-12-14 13:42 |
| [`dc1c7da90c25`](proofs/dc1c7da90c25.lean) | 2026-12-14 13:49 |
| [`37afe8b58e17`](proofs/37afe8b58e17.lean) | 2026-12-14 13:56 |
| [`c89b04f82d63`](proofs/c89b04f82d63.lean) | 2026-12-14 14:04 |
| [`9ce35d596ff4`](proofs/9ce35d596ff4.lean) | 2026-12-16 11:56 |
| [`a04524e90374`](proofs/a04524e90374.lean) | 2026-12-16 12:03 |
| [`b3bca056eaf7`](proofs/b3bca056eaf7.lean) | 2026-12-16 12:09 |
| [`e7a300c2d805`](proofs/e7a300c2d805.lean) | 2026-12-16 12:17 |
| [`230a6f1ff040`](proofs/230a6f1ff040.lean) | 2026-12-16 12:22 |
| [`b3e015d709b3`](proofs/b3e015d709b3.lean) | 2026-12-16 12:40 |
| [`fbe059b2fed7`](proofs/fbe059b2fed7.lean) | 2026-12-16 12:46 |
| [`69bcb1df5473`](proofs/69bcb1df5473.lean) | 2026-12-16 13:00 |
| [`f09a1cc0d145`](proofs/f09a1cc0d145.lean) | 2026-12-16 15:23 |
| [`e0db9c3afe5a`](proofs/e0db9c3afe5a.lean) | 2026-12-16 15:53 |
| [`19c064b4feb0`](proofs/19c064b4feb0.lean) | 2026-12-16 16:17 |
| [`81f3979f5ee2`](proofs/81f3979f5ee2.lean) | 2026-12-16 16:23 |
| [`ded5175dd4e4`](proofs/ded5175dd4e4.lean) | 2026-12-16 17:43 |
| [`47750babd885`](proofs/47750babd885.lean) | 2026-12-16 17:46 |
| [`73e2aa559aa3`](proofs/73e2aa559aa3.lean) | 2026-12-16 17:58 |
| [`8957e3e5b385`](proofs/8957e3e5b385.lean) | 2026-12-16 18:08 |
| [`2992a87872ec`](proofs/2992a87872ec.lean) | 2026-12-16 18:10 |
| [`c8295e1232fc`](proofs/c8295e1232fc.lean) | 2026-12-16 18:26 |
| [`31124fb10305`](proofs/31124fb10305.lean) | 2026-12-16 19:02 |
| [`ba4c46602750`](proofs/ba4c46602750.lean) | 2026-12-16 19:06 |
| [`939014c24297`](proofs/939014c24297.lean) | 2026-12-16 19:46 |
| [`e8fbd7443a72`](proofs/e8fbd7443a72.lean) | 2026-12-16 19:55 |
| [`881beee6b8aa`](proofs/881beee6b8aa.lean) | 2026-12-16 22:39 |
| [`ab268309dc34`](proofs/ab268309dc34.lean) | 2026-12-17 14:41 |
| [`5183436d4b5e`](proofs/5183436d4b5e.lean) | 2026-12-17 16:37 |
| [`57f8e535b8a8`](proofs/57f8e535b8a8.lean) | 2026-12-17 18:05 |
| [`9c89abf8da5c`](proofs/9c89abf8da5c.lean) | 2026-12-17 18:12 |
| [`87f5b9dc289e`](proofs/87f5b9dc289e.lean) | 2026-12-17 18:13 |
| [`19ec0de3aa9c`](proofs/19ec0de3aa9c.lean) | 2026-12-17 18:20 |
| [`ba9620366a60`](proofs/ba9620366a60.lean) | 2026-12-17 18:21 |
| [`1c72f162e62e`](proofs/1c72f162e62e.lean) | 2026-12-17 18:24 |
| [`811c61558a36`](proofs/811c61558a36.lean) | 2026-12-17 18:34 |
| [`b4e46e50212c`](proofs/b4e46e50212c.lean) | 2026-12-17 18:35 |
| [`a2bd1b8705fc`](proofs/a2bd1b8705fc.lean) | 2026-12-17 18:44 |
| [`1b1be45a8969`](proofs/1b1be45a8969.lean) | 2026-12-17 18:46 |
| [`a66f1366234a`](proofs/a66f1366234a.lean) | 2026-12-17 22:46 |
| [`f2632e8f1edf`](proofs/f2632e8f1edf.lean) | 2026-12-17 23:19 |
| [`2cb11b24b0f8`](proofs/2cb11b24b0f8.lean) | 2026-12-17 23:50 |
| [`32a43f96aa42`](proofs/32a43f96aa42.lean) | 2026-12-18 00:12 |
| [`4d653c4ac367`](proofs/4d653c4ac367.lean) | 2026-12-18 01:19 |
| [`bebd1945bfdf`](proofs/bebd1945bfdf.lean) | 2026-12-18 01:28 |
| [`c28b461aff7a`](proofs/c28b461aff7a.lean) | 2026-12-18 01:36 |
| [`40795a3d3449`](proofs/40795a3d3449.lean) | 2026-12-18 01:49 |
| [`e5a13e49a1f0`](proofs/e5a13e49a1f0.lean) | 2026-12-18 03:49 |
| [`44f895190a0e`](proofs/44f895190a0e.lean) | 2026-12-18 05:06 |
| [`36e090d534e4`](proofs/36e090d534e4.lean) | 2026-12-18 05:32 |
| [`81d451b5e966`](proofs/81d451b5e966.lean) | 2026-12-18 05:53 |
| [`5ae6a5c55d01`](proofs/5ae6a5c55d01.lean) | 2026-12-18 05:54 |
| [`e52f5c8c1a01`](proofs/e52f5c8c1a01.lean) | 2026-12-18 06:06 |
| [`0212a4733ca5`](proofs/0212a4733ca5.lean) | 2026-12-18 06:44 |
| [`70843f754040`](proofs/70843f754040.lean) | 2026-12-18 06:45 |
| [`635485841326`](proofs/635485841326.lean) | 2026-12-18 07:09 |
| [`7075f05034f9`](proofs/7075f05034f9.lean) | 2026-12-18 15:27 |
| [`bec9a03eed5f`](proofs/bec9a03eed5f.lean) | 2026-12-18 16:38 |
| [`c83153f89250`](proofs/c83153f89250.lean) | 2026-12-18 18:06 |
| [`e1a9a081b1e7`](proofs/e1a9a081b1e7.lean) | 2026-12-18 18:47 |
| [`d2e07ad580d9`](proofs/d2e07ad580d9.lean) | 2026-12-18 19:05 |
| [`faa6f524cac1`](proofs/faa6f524cac1.lean) | 2026-12-18 19:34 |
| [`4b355486df62`](proofs/4b355486df62.lean) | 2026-12-18 19:45 |
| [`25f68cc1b9cc`](proofs/25f68cc1b9cc.lean) | 2026-12-19 03:20 |
| [`4589cfa6bf5d`](proofs/4589cfa6bf5d.lean) | 2026-12-19 07:09 |
| [`5ad6e054267b`](proofs/5ad6e054267b.lean) | 2026-12-19 07:25 |
| [`99eb0b87b33e`](proofs/99eb0b87b33e.lean) | 2026-12-19 22:54 |
| [`8f361faf30b8`](proofs/8f361faf30b8.lean) | 2026-12-19 22:56 |
| [`c4a99aa48fb3`](proofs/c4a99aa48fb3.lean) | 2026-12-19 23:34 |
| [`350f21f260b6`](proofs/350f21f260b6.lean) | 2026-12-20 00:24 |
| [`7a339db9f72b`](proofs/7a339db9f72b.lean) | 2026-12-20 00:57 |
| [`2cc0cb07890d`](proofs/2cc0cb07890d.lean) | 2026-12-20 01:40 |
| [`d7371e44e656`](proofs/d7371e44e656.lean) | 2026-12-20 01:45 |
| [`1f30c0bba4b1`](proofs/1f30c0bba4b1.lean) | 2026-12-20 05:33 |
| [`eefea74db99a`](proofs/eefea74db99a.lean) | 2026-12-20 05:48 |
| [`f7e845c26452`](proofs/f7e845c26452.lean) | 2026-12-20 07:08 |
| [`b88737b63800`](proofs/b88737b63800.lean) | 2026-12-20 07:10 |
| [`2b40a92c43c1`](proofs/2b40a92c43c1.lean) | 2026-12-21 02:31 |
| [`24abb71ffa03`](proofs/24abb71ffa03.lean) | 2026-12-21 07:42 |
| [`6954dc601d56`](proofs/6954dc601d56.lean) | 2026-12-21 07:46 |
| [`10ee19e331ff`](proofs/10ee19e331ff.lean) | 2026-12-21 07:47 |
| [`166c90fd4449`](proofs/166c90fd4449.lean) | 2026-12-21 08:00 |
| [`d9ca28940b2f`](proofs/d9ca28940b2f.lean) | 2026-12-21 08:05 |
| [`3e89edadefff`](proofs/3e89edadefff.lean) | 2026-12-21 08:06 |
| [`62e8802f0d9f`](proofs/62e8802f0d9f.lean) | 2026-12-21 08:33 |
| [`62c8f83a27e8`](proofs/62c8f83a27e8.lean) | 2026-12-21 08:35 |
| [`41cf56ad7b65`](proofs/41cf56ad7b65.lean) | 2026-12-21 08:36 |
| [`94064762289f`](proofs/94064762289f.lean) | 2026-12-21 08:45 |
| [`4361b1950551`](proofs/4361b1950551.lean) | 2026-12-21 09:07 |
| [`83f8e02a3e81`](proofs/83f8e02a3e81.lean) | 2026-12-21 09:11 |
| [`b4ec02bc4668`](proofs/b4ec02bc4668.lean) | 2026-12-21 09:27 |
| [`cee58068afbb`](proofs/cee58068afbb.lean) | 2026-12-21 10:18 |
| [`936aa5288a77`](proofs/936aa5288a77.lean) | 2026-12-21 11:02 |
| [`b04f8ea06c9a`](proofs/b04f8ea06c9a.lean) | 2026-12-21 11:04 |
| [`5ada4538e755`](proofs/5ada4538e755.lean) | 2026-12-21 11:14 |

## License

Apache-2.0, the same as OpenGoat's proofs repository. See [LICENSE](LICENSE).
