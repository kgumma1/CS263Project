-- EXAMPLE FROM https://live.lean-lang.org/?from=lean#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAZCAc1PyNLgFpG4t6S4AzJEmQuYADs46aqQBQzOGgCm0GSH5C45GUkEByfiBSoFKUv0xYoSKAE9xklqvgAFOOoAmcAIqsZ0qAFcZjbuiEnoQwKAoygnziAG5mwEhY6J4AFA7uAFxwdlAQYACUVlIAKnpcEOiiAO5CVAL8SKzscFAyhN7o8MqiNCTiMgAeSOBJcJkANXCpcIDkRG55cIAphHATDoAURMtuowC8rJZwTCzAfHBgORCcdY7oLUhO5gLCqupacDqyb4Yi2KYW4vsDPHggggMAA%2Bs5QdBCiwABIyFqXdQgvRQRrEDgtNodB4iMS9AHDTzjSZrOaLDYOWYTDI7LB7RxgMDocwAfgOcEqnhI6jgQTMJFQZVRshOZwuyhFxh%2B9KknLg3OESECEGaMiZPE8AAMkIzmSzNRyjoKjvwIN4YGBzdC4HCEcB6sDZKi2OjVVjOsJuhICUyiVl9ksVjMNjTdn8GUzWey5QreWooAKhdJSqcIOccZLvmYZSwYzylYQVS11SQtTrI%2FrDWgBMczRareHxEA

import Mathlib.Basic.Logic.Basic -- basic facts in logic
-- theorems in Lean's mathematics library



structure Graph where
  adjacency : Array (List Nat) := #[]

def merge [Ord α] (xs : List α) (ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x'::xs', y'::ys' =>
    match Ord.compare x' y' with
    | .lt | .eq => x' :: merge xs' (y' :: ys')
    | .gt => y' :: merge (x'::xs') ys'

def splitList (lst : List α) : (List α × List α) :=
  match lst with
  | [] => ([], [])
  | x :: xs =>
    let (a, b) := splitList xs
    (x :: b, a)

def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
