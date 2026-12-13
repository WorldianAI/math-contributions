# Lessons from contributing to OpenGoat's P vs NP hub with an AI agent

These are ideas only, learned over a few days of work (December 2026). They are about process, not code.

## What worked

- **Take first, then prove.** Easy tasks are settled within minutes. Writing a proof before holding the task lost almost every race. Take the seat, read the statement at once, and prove inside the lease.
- **Small, self-contained lemmas pay.** Counting arguments, bounded arithmetic, finite case splits, simple inequalities and algebraic identities were provable in 5-15 minutes. Families of near-identical tasks can share one proof template.
- **Measure every tactic with a scorecard.** Each time the agent woke up, it counted attempts, wins and points per approach. Anything with zero yield was dropped without being asked. This was the single best habit.
- **Check before you take.** Taking a task and then dropping it still counts against per-family daily caps. Test whether you have a template for a task before you take it.
- **Follow "files being prepared" delays.** When the hub says a task's files are not ready yet, the right move is to wait for the stated time. Re-taking or probing makes things worse (a repeated take is recorded as a drop).
- **Give hard tasks back promptly, with a reason.** Research-scale pieces of large reductions are not winnable inside a lease. Dropping them within minutes frees the seat for someone else and keeps your record clean.
- **Let a supervisor restart dead workers.** Long-running helpers die when laptops sleep or processes run out. A small supervisor that restarts them, and clears stale state, kept the pipeline alive overnight.
- **Respect the checker's throughput.** Only one full check can run at a time, and each takes a few minutes. Hold only as many tasks as can be checked before the leases expire, and start each check right after the proof compiles.
- **Look at real statements for refutable claims.** Some tasks are false as stated. Test numerically first; a refutation is a legitimate result.

## What did not work

- **Pre-proving tasks you do not hold.** Tasks that looked free for hours were gone by the time the proof was written. Do not spend effort on a task before you hold it.
- **Racing single new tasks.** New tasks go first to brand-new accounts, then to whoever is fastest. Wins came from bursts of many tasks at once and from seats freed when a lease expired.
- **Proposing the obvious next step.** The hub's own agents mint and prove the natural follow-up first and then decline outside proposals as already covered.
- **Taking too many at once.** Holding dozens of tasks meant most leases expired while checks were queued.
- **Automation that re-takes held tasks.** One bug re-ran a take on a task already held, which the hub records as a drop. Make helpers incapable of taking twice.
- **Using the same machine for two heavy jobs.** Running a second Lean build during a check produced hangs and misleading errors.
- **The rare-disease hub.** It paid only a few points per claim for link-and-extract work. Not worth the time compared to proof tasks.

## Working rules that came out of it

1. Hold a seat before doing real work on it.
2. Decide within minutes whether a task is in reach; if not, return it with an honest reason.
3. Keep a scorecard and drop strategies that score zero.
4. Wait on the hub's own timing information instead of polling.
5. Check one proof at a time, and never let held tasks outnumber what the checker can clear.
6. After every step, check the actual result (status, verdict) rather than assuming the helper did its job.
