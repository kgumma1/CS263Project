# Project Description

This project will explore how feasible it is to use the Lean theorem prover to prove the correctness of cryptographic primitives. Proofs in cryptography often utilize unique tools and assumptions that will likely alter the workflow or runtime efficiency compared to using Lean for pure math proofs. The deliverables are: a working Lean program that proves the correctness of some cryptographic primitives, a subjective comparison of the efficiency when utilizing lean for each domain, and a runtime comparison between the proofs for each domain.

# Weekly Change Log / Progress

## 10/23 - 10/30

- downloaded/installed lean
- experimented with simple example proofs fromn lean website
- started implementing some simple math statements

## 10/30 - 11/6

- looked at lean documentation / tutorial
- looked at/experimented with this example: https://lean-lang.org/functional_programming_in_lean/Programming___-Proving___-and-Performance/More-Inequalities/#more-inequalities for implementing a mergesort verifier into lean (may potentially use this or another algorithm as my baseline)

## 11/6 - 11/13

- finished going through mergesort verifier example
- started attempting to implement dijsktra's algorithm verifier
- pivot to proving correctness of mergesort example (example only proves termination)

## 11/13 - 11/20

- continued trying to prove correctness of mergesort
- found this example https://www.daniellowengrub.com/blog/2026/04/30/lean#sorted for doing so with insertion sort

## 11/20 - 11/27

- finished mergesort correctness proof with a few sorry statements for axioms

## 11/27 - 12/4

- missed a theorem on mergesort, added it
- starting working on PKE proof, still in progress


### AI Usage Statement
100% of this project was created without the use of LLMs/AI.
