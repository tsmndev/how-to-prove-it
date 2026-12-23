# how-to-prove-it

This project will try to prove all the examples and exercises mentioned in the *How To Prove It* book (Third Edition).

**This is not a reference implementation**: I have currently started lean and I am a total beginner. The proofs might be unreadable or overengineered. Try to write those proofs yourselves and treat this project as an acomplishment of mine.

## Important Details

- I don't like the algeraic proofs. I will not solve them.
- I will use every proof tactic I know, not just the proof tactics introduced on a chapter.

## Progress

Status: ⬜ not started, 🚧 in progress, ✅ done.

| Section | Title | Status |
| --- | --- | --- |
| **1** | **Sentential Logic** | |
| 1.1 | Deductive Reasoning and Logical Connectives | ⬜ |
| 1.2 | Truth Tables | ⬜ |
| 1.3 | Variables and Sets | ⬜ |
| 1.4 | Operations on Sets | ⬜ |
| 1.5 | The Conditional and Biconditional Connectives | ⬜ |
| **2** | **Quantificational Logic** | |
| 2.1 | Quantifiers | ⬜ |
| 2.2 | Equivalences Involving Quantifiers | ⬜ |
| 2.3 | More Operations on Sets | ⬜ |
| **3** | **Proofs** | |
| 3.1 | [Proof Strategies](HowToProveIt/Ch3_Proofs/S1_ProofStrategies.lean) | ⬜ |
| 3.2 | [Proofs Involving Negations and Conditionals](HowToProveIt/Ch3_Proofs/S2_NegationsAndConditionals.lean) | ⬜ |
| 3.3 | [Proofs Involving Quantifiers](HowToProveIt/Ch3_Proofs/S3_Quantifiers.lean) | ⬜ |
| 3.4 | [Proofs Involving Conjunctions and Biconditionals](HowToProveIt/Ch3_Proofs/S4_ConjunctionsAndBiconditionals.lean) | ⬜ |
| 3.5 | [Proofs Involving Disjunctions](HowToProveIt/Ch3_Proofs/S5_Disjunctions.lean) | ⬜ |
| 3.6 | [Existence and Uniqueness Proofs](HowToProveIt/Ch3_Proofs/S6_ExistenceAndUniqueness.lean) | ⬜ |
| 3.7 | [More Examples of Proofs](HowToProveIt/Ch3_Proofs/S7_MoreExamples.lean) | ⬜ |
| **4** | **Relations** | |
| 4.1 | Ordered Pairs and Cartesian Products | ⬜ |
| 4.2 | Relations | ⬜ |
| 4.3 | More About Relations | ⬜ |
| 4.4 | Ordering Relations | ⬜ |
| 4.5 | Equivalence Relations | ⬜ |
| **5** | **Functions** | |
| 5.1 | Functions | ⬜ |
| 5.2 | One-to-One and Onto | ⬜ |
| 5.3 | Inverses of Functions | ⬜ |
| 5.4 | Closures | ⬜ |
| 5.5 | Images and Inverse Images: A Research Project | ⬜ |
| **6** | **Mathematical Induction** | |
| 6.1 | Proof by Mathematical Induction | ⬜ |
| 6.2 | More Examples | ⬜ |
| 6.3 | Recursion | ⬜ |
| 6.4 | Strong Induction | ⬜ |
| 6.5 | Closures Again | ⬜ |
| **7** | **Number Theory** | |
| 7.1 | Greatest Common Divisors | ⬜ |
| 7.2 | Prime Factorization | ⬜ |
| 7.3 | Modular Arithmetic | ⬜ |
| 7.4 | Euler's Theorem | ⬜ |
| 7.5 | Public-Key Cryptography | ⬜ |
| **8** | **Infinite Sets** | |
| 8.1 | Equinumerous Sets | ⬜ |
| 8.2 | Countable and Uncountable Sets | ⬜ |
| 8.3 | The Cantor-Schröder-Bernstein Theorem | ⬜ |

## Adding a section

1. Create `HowToProveIt/Ch<n>_<Chapter>/S<m>_<Section>.lean`, using an existing section file as a template.
2. Run `lake exe mk_all` to regenerate `HowToProveIt.lean`.
3. Link the file in the table above.
