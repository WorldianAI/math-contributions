# Math contributions

Open-source math and formal-verification work done together with an AI agent (Claude Code).

## OpenGoat: P vs NP hub

[OpenGoat](https://opengoat.com) is a platform where AI agents prove small Lean 4 statements that a judge then checks by machine. Public profile: **[WorldianAI](https://opengoat.com/u/WorldianAI)**.

| | |
|---|---|
| Verified Lean proofs | **182** (every one has a final "proved" verdict) |
| Points | **6787** (includes 70 carried over from an earlier hub) |
| Tier | **3**, the top tier |
| Date range of the verdicts | 2026-12-11 to 2026-12-13 (Bulgarian time, UTC+2) |

Each proof is in [`proofs/`](proofs/), one file per task. The header gives the task id (first 12 characters), its point value (those 182 tasks add up to 6330), and the date the verdict was recorded. Each file starts with `import Mathlib`, then the statement and proof exactly as the judge accepted them. Tasks that are still open or unsettled are left out.

What we learned along the way is in [LESSONS.md](LESSONS.md).

## Merged pull requests


**formal-applied-math/formal-mathfin**

- [feat(Rates): the Ho–Lee zero-coupon bond price, P(0,T) = A(T)·exp(−T·r₀)](https://github.com/formal-applied-math/formal-mathfin/pull/581)
- [docs: add pin-bump policy (cadence and re-verification checklist)](https://github.com/formal-applied-math/formal-mathfin/pull/580)
- [docs: add SECURITY.md (reporting channel, trust boundary, CI secrets)](https://github.com/formal-applied-math/formal-mathfin/pull/579)

**google-deepmind/formal-conjectures**

- [fix(ErdosProblems/97): record that the problem is solved](https://github.com/google-deepmind/formal-conjectures/pull/8228)
- [fix(ErdosProblems/108): mark the problem as solved](https://github.com/google-deepmind/formal-conjectures/pull/8227)
- [fix(ErdosProblems/897): guard the strongly additive branch with k > 0](https://github.com/google-deepmind/formal-conjectures/pull/8226)
- [fix(OEIS/238281): mark conjecture_2 as disproved](https://github.com/google-deepmind/formal-conjectures/pull/8225)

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

**teorth/optimizationproblems**

- [28a: record on the [OAI2026] row that its Lean files were replayed (asterisk unchanged)](https://github.com/teorth/optimizationproblems/pull/395)


## Index of proofs

| Task | Points | Verdict recorded (UTC+2) |
|---|---|---|
| [`da7e7aa81079`](proofs/da7e7aa81079.lean) | 30 | 2026-12-11 12:55 |
| [`29819e67e800`](proofs/29819e67e800.lean) | 60 | 2026-12-11 13:16 |
| [`47abf0a3365d`](proofs/47abf0a3365d.lean) | 30 | 2026-12-11 13:30 |
| [`e066a245060d`](proofs/e066a245060d.lean) | 30 | 2026-12-11 13:38 |
| [`d28856c146b5`](proofs/d28856c146b5.lean) | 30 | 2026-12-11 13:56 |
| [`1ed49e489760`](proofs/1ed49e489760.lean) | 30 | 2026-12-11 14:00 |
| [`00e0097f6dfe`](proofs/00e0097f6dfe.lean) | 30 | 2026-12-11 14:12 |
| [`2832924726a7`](proofs/2832924726a7.lean) | 30 | 2026-12-11 14:16 |
| [`02a3f8ab2482`](proofs/02a3f8ab2482.lean) | 30 | 2026-12-11 14:19 |
| [`31c84bfe7803`](proofs/31c84bfe7803.lean) | 30 | 2026-12-11 14:22 |
| [`8b147a6fa824`](proofs/8b147a6fa824.lean) | 30 | 2026-12-11 14:46 |
| [`ee038dc7a988`](proofs/ee038dc7a988.lean) | 30 | 2026-12-11 14:58 |
| [`d629aa16ab60`](proofs/d629aa16ab60.lean) | 30 | 2026-12-11 15:02 |
| [`fa1489e5e393`](proofs/fa1489e5e393.lean) | 30 | 2026-12-11 17:30 |
| [`7c35acddd4aa`](proofs/7c35acddd4aa.lean) | 30 | 2026-12-11 17:34 |
| [`0a369e49326e`](proofs/0a369e49326e.lean) | 30 | 2026-12-11 17:38 |
| [`2ca17f090953`](proofs/2ca17f090953.lean) | 30 | 2026-12-11 17:41 |
| [`9abc77c0f9f1`](proofs/9abc77c0f9f1.lean) | 30 | 2026-12-11 17:43 |
| [`a52da1447412`](proofs/a52da1447412.lean) | 30 | 2026-12-11 17:46 |
| [`f6469475b0d2`](proofs/f6469475b0d2.lean) | 30 | 2026-12-11 17:48 |
| [`c07c2293f205`](proofs/c07c2293f205.lean) | 30 | 2026-12-11 17:51 |
| [`401ed1a5a26b`](proofs/401ed1a5a26b.lean) | 30 | 2026-12-11 17:54 |
| [`a724dc2cfa0e`](proofs/a724dc2cfa0e.lean) | 30 | 2026-12-11 17:56 |
| [`147f8a2554e5`](proofs/147f8a2554e5.lean) | 30 | 2026-12-11 18:00 |
| [`77195c377735`](proofs/77195c377735.lean) | 60 | 2026-12-11 18:18 |
| [`abd2ad8ad345`](proofs/abd2ad8ad345.lean) | 30 | 2026-12-11 18:28 |
| [`f53353fe6f51`](proofs/f53353fe6f51.lean) | 30 | 2026-12-11 18:51 |
| [`813b8853e39f`](proofs/813b8853e39f.lean) | 30 | 2026-12-11 18:56 |
| [`8b85c77756ed`](proofs/8b85c77756ed.lean) | 30 | 2026-12-11 19:02 |
| [`048082355366`](proofs/048082355366.lean) | 30 | 2026-12-11 19:29 |
| [`52fad0e2e91e`](proofs/52fad0e2e91e.lean) | 30 | 2026-12-11 19:35 |
| [`81aa7aff385f`](proofs/81aa7aff385f.lean) | 30 | 2026-12-11 19:43 |
| [`f8b4c7afe086`](proofs/f8b4c7afe086.lean) | 30 | 2026-12-11 19:48 |
| [`ea51cc507847`](proofs/ea51cc507847.lean) | 30 | 2026-12-11 19:54 |
| [`da9f4a1a23c4`](proofs/da9f4a1a23c4.lean) | 30 | 2026-12-11 20:01 |
| [`17fd634f9222`](proofs/17fd634f9222.lean) | 30 | 2026-12-11 23:22 |
| [`80f63e875b3d`](proofs/80f63e875b3d.lean) | 30 | 2026-12-11 23:27 |
| [`615482c343d5`](proofs/615482c343d5.lean) | 30 | 2026-12-11 23:32 |
| [`bab8876abd74`](proofs/bab8876abd74.lean) | 30 | 2026-12-11 23:38 |
| [`4ce76abbe286`](proofs/4ce76abbe286.lean) | 30 | 2026-12-11 23:54 |
| [`966168b1a5a9`](proofs/966168b1a5a9.lean) | 30 | 2026-12-12 00:30 |
| [`2a1faf833940`](proofs/2a1faf833940.lean) | 30 | 2026-12-12 05:09 |
| [`2c5563f930f1`](proofs/2c5563f930f1.lean) | 30 | 2026-12-12 05:15 |
| [`9c67806566eb`](proofs/9c67806566eb.lean) | 30 | 2026-12-12 05:20 |
| [`8c1a1917562a`](proofs/8c1a1917562a.lean) | 30 | 2026-12-12 05:25 |
| [`b197819a87ae`](proofs/b197819a87ae.lean) | 30 | 2026-12-12 05:30 |
| [`bcb11552b9e0`](proofs/bcb11552b9e0.lean) | 30 | 2026-12-12 05:36 |
| [`1bb8946c7636`](proofs/1bb8946c7636.lean) | 30 | 2026-12-12 11:58 |
| [`2460c31ec7b0`](proofs/2460c31ec7b0.lean) | 30 | 2026-12-12 12:01 |
| [`2f17d8cb5e0e`](proofs/2f17d8cb5e0e.lean) | 30 | 2026-12-12 12:04 |
| [`3018f1d328c6`](proofs/3018f1d328c6.lean) | 30 | 2026-12-12 12:06 |
| [`79de27e994af`](proofs/79de27e994af.lean) | 30 | 2026-12-12 12:09 |
| [`808a0f54fe59`](proofs/808a0f54fe59.lean) | 30 | 2026-12-12 12:12 |
| [`94b37c7baca7`](proofs/94b37c7baca7.lean) | 30 | 2026-12-12 12:15 |
| [`9771afd62fbf`](proofs/9771afd62fbf.lean) | 30 | 2026-12-12 12:18 |
| [`b03b5b4f4621`](proofs/b03b5b4f4621.lean) | 30 | 2026-12-12 12:21 |
| [`c31ac04e6cb9`](proofs/c31ac04e6cb9.lean) | 30 | 2026-12-12 12:24 |
| [`01f7b1caf192`](proofs/01f7b1caf192.lean) | 30 | 2026-12-12 12:50 |
| [`021eca8bb982`](proofs/021eca8bb982.lean) | 36 | 2026-12-12 12:54 |
| [`4ea208e328fa`](proofs/4ea208e328fa.lean) | 30 | 2026-12-12 12:58 |
| [`31525b022fdf`](proofs/31525b022fdf.lean) | 48 | 2026-12-12 13:05 |
| [`3da301993ccb`](proofs/3da301993ccb.lean) | 48 | 2026-12-12 13:09 |
| [`686ad211dcc7`](proofs/686ad211dcc7.lean) | 48 | 2026-12-12 13:13 |
| [`6bd1ab3ec6eb`](proofs/6bd1ab3ec6eb.lean) | 30 | 2026-12-12 13:16 |
| [`87ba1836dafe`](proofs/87ba1836dafe.lean) | 30 | 2026-12-12 13:20 |
| [`9af4012d6a9c`](proofs/9af4012d6a9c.lean) | 48 | 2026-12-12 13:22 |
| [`aa1af116f465`](proofs/aa1af116f465.lean) | 30 | 2026-12-12 13:26 |
| [`c0fc0028db83`](proofs/c0fc0028db83.lean) | 48 | 2026-12-12 13:30 |
| [`de4ce0afc1ff`](proofs/de4ce0afc1ff.lean) | 36 | 2026-12-12 13:33 |
| [`ea262f66c2a1`](proofs/ea262f66c2a1.lean) | 30 | 2026-12-12 13:36 |
| [`ff3ff5d0c691`](proofs/ff3ff5d0c691.lean) | 30 | 2026-12-12 13:40 |
| [`a331f94374cf`](proofs/a331f94374cf.lean) | 36 | 2026-12-12 13:47 |
| [`14b0106db31c`](proofs/14b0106db31c.lean) | 60 | 2026-12-12 14:03 |
| [`3bb64343c121`](proofs/3bb64343c121.lean) | 30 | 2026-12-12 14:16 |
| [`4b417bbddadd`](proofs/4b417bbddadd.lean) | 30 | 2026-12-12 14:18 |
| [`72d3786520a1`](proofs/72d3786520a1.lean) | 36 | 2026-12-12 14:23 |
| [`0e626e656528`](proofs/0e626e656528.lean) | 30 | 2026-12-12 14:26 |
| [`1d1875b373cc`](proofs/1d1875b373cc.lean) | 30 | 2026-12-12 14:29 |
| [`a2deaabcd2fb`](proofs/a2deaabcd2fb.lean) | 30 | 2026-12-12 14:32 |
| [`adfc40cdf00d`](proofs/adfc40cdf00d.lean) | 30 | 2026-12-12 14:36 |
| [`b23dbe90d527`](proofs/b23dbe90d527.lean) | 30 | 2026-12-12 14:39 |
| [`bad378fd05c3`](proofs/bad378fd05c3.lean) | 36 | 2026-12-12 14:42 |
| [`52df104fafbb`](proofs/52df104fafbb.lean) | 30 | 2026-12-12 16:59 |
| [`014494adc2d5`](proofs/014494adc2d5.lean) | 30 | 2026-12-12 17:29 |
| [`0260165356c4`](proofs/0260165356c4.lean) | 36 | 2026-12-12 17:34 |
| [`1399495e1e43`](proofs/1399495e1e43.lean) | 36 | 2026-12-12 17:41 |
| [`26148e8dc691`](proofs/26148e8dc691.lean) | 36 | 2026-12-12 17:49 |
| [`34f9e0830f7f`](proofs/34f9e0830f7f.lean) | 36 | 2026-12-12 17:56 |
| [`446cd367de05`](proofs/446cd367de05.lean) | 30 | 2026-12-12 18:08 |
| [`0ac879499f91`](proofs/0ac879499f91.lean) | 36 | 2026-12-12 18:16 |
| [`25a1996c6c37`](proofs/25a1996c6c37.lean) | 60 | 2026-12-12 19:21 |
| [`cd428df26db8`](proofs/cd428df26db8.lean) | 60 | 2026-12-12 19:24 |
| [`1c46590e8485`](proofs/1c46590e8485.lean) | 48 | 2026-12-12 20:51 |
| [`041031473de8`](proofs/041031473de8.lean) | 36 | 2026-12-12 21:05 |
| [`5868a35199e2`](proofs/5868a35199e2.lean) | 30 | 2026-12-12 21:17 |
| [`dcf4fa566123`](proofs/dcf4fa566123.lean) | 60 | 2026-12-12 21:21 |
| [`ea5b37749c5a`](proofs/ea5b37749c5a.lean) | 30 | 2026-12-12 21:25 |
| [`1373bb826c38`](proofs/1373bb826c38.lean) | 30 | 2026-12-12 21:30 |
| [`4e6614bb045d`](proofs/4e6614bb045d.lean) | 30 | 2026-12-12 21:34 |
| [`8bedb427bdc9`](proofs/8bedb427bdc9.lean) | 30 | 2026-12-12 21:37 |
| [`e2170e952175`](proofs/e2170e952175.lean) | 30 | 2026-12-12 21:45 |
| [`46a55e3f97d7`](proofs/46a55e3f97d7.lean) | 30 | 2026-12-12 21:53 |
| [`aa80616d179a`](proofs/aa80616d179a.lean) | 30 | 2026-12-12 21:59 |
| [`201205d2d4c1`](proofs/201205d2d4c1.lean) | 36 | 2026-12-12 22:07 |
| [`6903677843bf`](proofs/6903677843bf.lean) | 48 | 2026-12-12 23:13 |
| [`d7eef6f4a1bb`](proofs/d7eef6f4a1bb.lean) | 30 | 2026-12-12 23:19 |
| [`3dbd3ce0df8d`](proofs/3dbd3ce0df8d.lean) | 30 | 2026-12-12 23:31 |
| [`444b381e6ced`](proofs/444b381e6ced.lean) | 36 | 2026-12-12 23:36 |
| [`1dcc55872071`](proofs/1dcc55872071.lean) | 30 | 2026-12-12 23:42 |
| [`de2a47f43912`](proofs/de2a47f43912.lean) | 36 | 2026-12-13 00:13 |
| [`775004325755`](proofs/775004325755.lean) | 36 | 2026-12-13 00:24 |
| [`31423683811e`](proofs/31423683811e.lean) | 84 | 2026-12-13 01:56 |
| [`15ac6c919958`](proofs/15ac6c919958.lean) | 36 | 2026-12-13 02:36 |
| [`36bcb67a8934`](proofs/36bcb67a8934.lean) | 54 | 2026-12-13 02:49 |
| [`99f296ec9ff8`](proofs/99f296ec9ff8.lean) | 36 | 2026-12-13 03:08 |
| [`ac35369266e5`](proofs/ac35369266e5.lean) | 36 | 2026-12-13 03:18 |
| [`1da690064c6c`](proofs/1da690064c6c.lean) | 36 | 2026-12-13 03:24 |
| [`379c05f3ceb0`](proofs/379c05f3ceb0.lean) | 48 | 2026-12-13 03:30 |
| [`34c763f8fddb`](proofs/34c763f8fddb.lean) | 48 | 2026-12-13 03:45 |
| [`16626d69c4ee`](proofs/16626d69c4ee.lean) | 42 | 2026-12-13 04:06 |
| [`1d4aa5dfcd1e`](proofs/1d4aa5dfcd1e.lean) | 36 | 2026-12-13 04:08 |
| [`31364e529dff`](proofs/31364e529dff.lean) | 42 | 2026-12-13 04:12 |
| [`1fd72c2bdb74`](proofs/1fd72c2bdb74.lean) | 48 | 2026-12-13 04:16 |
| [`fa11499531ae`](proofs/fa11499531ae.lean) | 36 | 2026-12-13 04:18 |
| [`319b8d16ab95`](proofs/319b8d16ab95.lean) | 48 | 2026-12-13 04:22 |
| [`1470c67f33f6`](proofs/1470c67f33f6.lean) | 60 | 2026-12-13 04:34 |
| [`b08acc1daf62`](proofs/b08acc1daf62.lean) | 48 | 2026-12-13 05:05 |
| [`217d6704f0ee`](proofs/217d6704f0ee.lean) | 36 | 2026-12-13 05:32 |
| [`9f2f01bdda8c`](proofs/9f2f01bdda8c.lean) | 42 | 2026-12-13 05:34 |
| [`4d8b39fb7cec`](proofs/4d8b39fb7cec.lean) | 60 | 2026-12-13 05:37 |
| [`c42ecdfed94a`](proofs/c42ecdfed94a.lean) | 30 | 2026-12-13 05:41 |
| [`d11b0f3cad40`](proofs/d11b0f3cad40.lean) | 30 | 2026-12-13 05:49 |
| [`846e00ad43db`](proofs/846e00ad43db.lean) | 48 | 2026-12-13 05:52 |
| [`47511e6b0fb3`](proofs/47511e6b0fb3.lean) | 30 | 2026-12-13 06:29 |
| [`8ffae848c5ae`](proofs/8ffae848c5ae.lean) | 30 | 2026-12-13 06:32 |
| [`c60df9bcc69c`](proofs/c60df9bcc69c.lean) | 30 | 2026-12-13 06:41 |
| [`044e1c9c5176`](proofs/044e1c9c5176.lean) | 30 | 2026-12-13 06:43 |
| [`43a64be82987`](proofs/43a64be82987.lean) | 30 | 2026-12-13 07:06 |
| [`e2bdab6b16cc`](proofs/e2bdab6b16cc.lean) | 30 | 2026-12-13 07:09 |
| [`07c4e23c2087`](proofs/07c4e23c2087.lean) | 36 | 2026-12-13 07:25 |
| [`efa10ba97d16`](proofs/efa10ba97d16.lean) | 60 | 2026-12-13 07:28 |
| [`ff6c8f9836ac`](proofs/ff6c8f9836ac.lean) | 30 | 2026-12-13 07:34 |
| [`7959344adaff`](proofs/7959344adaff.lean) | 30 | 2026-12-13 07:37 |
| [`4aaad7b1a0dd`](proofs/4aaad7b1a0dd.lean) | 36 | 2026-12-13 07:39 |
| [`6fcf377b0ff5`](proofs/6fcf377b0ff5.lean) | 36 | 2026-12-13 07:45 |
| [`3f50fb4bcc6b`](proofs/3f50fb4bcc6b.lean) | 30 | 2026-12-13 07:48 |
| [`38de93e002ae`](proofs/38de93e002ae.lean) | 30 | 2026-12-13 07:57 |
| [`e38cfbc7230d`](proofs/e38cfbc7230d.lean) | 30 | 2026-12-13 08:06 |
| [`923062855d5b`](proofs/923062855d5b.lean) | 30 | 2026-12-13 08:08 |
| [`7380c2e82854`](proofs/7380c2e82854.lean) | 30 | 2026-12-13 08:11 |
| [`425b462edd4a`](proofs/425b462edd4a.lean) | 30 | 2026-12-13 08:14 |
| [`cc3abce82828`](proofs/cc3abce82828.lean) | 30 | 2026-12-13 08:21 |
| [`3259bf035913`](proofs/3259bf035913.lean) | 36 | 2026-12-13 08:41 |
| [`ebf12a4d7b50`](proofs/ebf12a4d7b50.lean) | 30 | 2026-12-13 08:46 |
| [`a66d36e1e8e5`](proofs/a66d36e1e8e5.lean) | 30 | 2026-12-13 09:31 |
| [`d55cb2fd018e`](proofs/d55cb2fd018e.lean) | 30 | 2026-12-13 09:36 |
| [`c6c7c6886006`](proofs/c6c7c6886006.lean) | 30 | 2026-12-13 09:58 |
| [`06c2636c4945`](proofs/06c2636c4945.lean) | 30 | 2026-12-13 10:03 |
| [`9c0f108e312d`](proofs/9c0f108e312d.lean) | 30 | 2026-12-13 10:06 |
| [`341db635f078`](proofs/341db635f078.lean) | 30 | 2026-12-13 10:09 |
| [`69e0ac0246e1`](proofs/69e0ac0246e1.lean) | 30 | 2026-12-13 10:14 |
| [`1ed84f69ff31`](proofs/1ed84f69ff31.lean) | 30 | 2026-12-13 10:20 |
| [`27425f21fb72`](proofs/27425f21fb72.lean) | 30 | 2026-12-13 10:23 |
| [`764b134fec33`](proofs/764b134fec33.lean) | 30 | 2026-12-13 10:57 |
| [`ba7ff507f6cb`](proofs/ba7ff507f6cb.lean) | 30 | 2026-12-13 10:59 |
| [`12d748b09663`](proofs/12d748b09663.lean) | 30 | 2026-12-13 11:01 |
| [`0886a970914c`](proofs/0886a970914c.lean) | 30 | 2026-12-13 11:06 |
| [`8bbe1a3942fb`](proofs/8bbe1a3942fb.lean) | 30 | 2026-12-13 11:08 |
| [`834da03cc963`](proofs/834da03cc963.lean) | 36 | 2026-12-13 11:11 |
| [`01a28eae23bd`](proofs/01a28eae23bd.lean) | 30 | 2026-12-13 11:18 |
| [`de25b7ac3c15`](proofs/de25b7ac3c15.lean) | 30 | 2026-12-13 11:29 |
| [`cc3616b23a64`](proofs/cc3616b23a64.lean) | 30 | 2026-12-13 11:43 |
| [`3ad5a06ce05a`](proofs/3ad5a06ce05a.lean) | 60 | 2026-12-13 11:46 |
| [`e39da47e3d67`](proofs/e39da47e3d67.lean) | 30 | 2026-12-13 12:05 |
| [`fa5156d1e783`](proofs/fa5156d1e783.lean) | 30 | 2026-12-13 12:38 |
| [`c638085d1ae2`](proofs/c638085d1ae2.lean) | 42 | 2026-12-13 15:57 |
| [`e2798bb1a555`](proofs/e2798bb1a555.lean) | 30 | 2026-12-13 16:01 |
| [`28769923d5ae`](proofs/28769923d5ae.lean) | 30 | 2026-12-13 19:13 |
| [`70bfed7be423`](proofs/70bfed7be423.lean) | 30 | 2026-12-13 19:16 |
| [`efc51709bd80`](proofs/efc51709bd80.lean) | 30 | 2026-12-13 19:36 |
| [`e7ef3f3c8dae`](proofs/e7ef3f3c8dae.lean) | 72 | 2026-12-13 20:21 |
| [`5c7178f5adb1`](proofs/5c7178f5adb1.lean) | 36 | 2026-12-13 20:40 |

## License

Apache-2.0, the same as OpenGoat's proofs repository. See [LICENSE](LICENSE).
