# How To Prove It in Lean 4

I write the proofs myself, to learn. Use agents only for setting up the Lean project, making that setup simpler or more efficient, and transcribing screenshots.

- Never touch the proofs: do not write, solve, edit or simplify them, or add theorem statements.
- Screenshots: transcribe the text as a plain comment, `/- **Exercise 3.2.1(a).** ... -/`, under `## Examples` or `## Exercises`, in book order.
- Files are `HowToProveIt/Ch<n>_<Chapter>/S<m>_<Section>.lean`. After adding one, run `lake exe mk_all` and link it in the README table.
- Check with `lake build`; keep lines within 100 characters. Commit only when asked, without a `Co-Authored-By` line.
