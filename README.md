# Project Description

This project will explore how feasible it is to use the Lean theorem prover to prove the correctness of cryptographic primitives. Proofs in cryptography often utilize unique tools and assumptions that will likely alter the workflow or runtime efficiency compared to using Lean for pure math proofs. The deliverables are: a working Lean program that proves the correctness of some cryptographic primitives, a subjective comparison of the efficiency when utilizing lean for each domain, and a runtime comparison between the proofs for each domain.

# Building/Testing
Clone this repository into a local folder.

### Lean
I utilized the lean extension in VSCode: https://marketplace.visualstudio.com/items?itemName=leanprover.lean4
I will assume usage of VSCode, but alternatives are listed here: https://lean-lang.org/install/manual/

### Mergesort
Open this project by utilizing the GUI button with the lean logo; if this isn't showing, open one of the .lean files. Open only the Mergesort folder, not the whole project.
The mergesort code should build fairly quickly. In the Lean InfoView, there are two lines of output (12, 220) that will give timestamps in ms of the lean verification.


### PKE
Follow the same process as for mergesort, but this time with the PKE folder.
This file could take several minutes to build, as it has a lot of imports. In the Lean InfoView, there are two lines of output (33, 188) that will give timestamps in ms of the lean verification.

# Attributions

### Mergesort Proof Elements
Mergesort algorithm and theorems for proving termination from: https://lean-lang.org/functional_programming_in_lean/Programming___-Proving___-and-Performance/More-Inequalities/

Theorems for proving correctness based on: https://www.daniellowengrub.com/blog/2026/04/30/lean

### AI Usage Statement
100% of this project was created without the use of LLMs/AI.
