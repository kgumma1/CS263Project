-- EXAMPLE FROM https://live.lean-lang.org/?from=lean#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAZCAc1PyNLgFpG4t6S4AzJEmQuYADs46aqQBQzOGgCm0GSH5C45GUkEByfiBSoFKUv0xYoSKAE9xklqvgAFOOoAmcAIqsZ0qAFcZjbuiEnoQwKAoygnziAG5mwEhY6J4AFA7uAFxwdlAQYACUVlIAKnpcEOiiAO5CVAL8SKzscFAyhN7o8MqiNCTiMgAeSOBJcJkANXCpcIDkRG55cIAphHATDoAURMtuowC8rJZwTCzAfHBgORCcdY7oLUhO5gLCqupacDqyb4Yi2KYW4vsDPHggggMAA%2Bs5QdBCiwABIyFqXdQgvRQRrEDgtNodB4iMS9AHDTzjSZrOaLDYOWYTDI7LB7RxgMDocwAfgOcEqnhI6jgQTMJFQZVRshOZwuyhFxh%2B9KknLg3OESECEGaMiZPE8AAMkIzmSzNRyjoKjvwIN4YGBzdC4HCEcB6sDZKi2OjVVjOsJuhICUyiVl9ksVjMNjTdn8GUzWey5QreWooAKhdJSqcIOccZLvmYZSwYzylYQVS11SQtTrI%2FrDWgBMczRareHxEA

import Mathlib.Basic.Logic.Basic -- basic facts in logic
-- theorems in Lean's mathematics library

-- Let P and Q be true-false statements
variable (P Q : Prop)

-- The following is a basic result in logic
example : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q := by
  -- its proof is already in Lean's mathematics library
  exact not_and_or

-- Here is another basic result in logic
example : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q := by
  exact not_or -- we can search for the proof in the library
  -- we can also replace `apply?` with its output

example : ((P → Q) ∧ ¬ Q) → ¬ P := by
  refine fun a ↦ ?_ -- we can search for the proof in the library
  -- we can also replace `apply?` with its output
