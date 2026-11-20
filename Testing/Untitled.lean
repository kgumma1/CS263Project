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

theorem splitList_shorter_le (lst : List α) :
  (splitList lst).fst.length ≤ lst.length ∧
    (splitList lst).snd.length ≤ lst.length := by
 induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
    constructor
    case left => assumption
    case right =>
      apply Nat.le_succ_of_le
      assumption

theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
  (splitList lst).fst.length < lst.length ∧
    (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    simp +arith [splitList]
    apply splitList_shorter_le

theorem splitList_shorter_fst (lst : List α) (h : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length :=
  splitList_shorter lst h |>.left

theorem splitList_shorter_snd (lst : List α) (h : lst.length ≥ 2) :
    (splitList lst).snd.length < lst.length :=
  splitList_shorter lst h |>.right

def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have : xs.length ≥ 2 := by
      grind
    have : halves.fst.length < xs.length := by
      apply splitList_shorter_fst
      assumption
    have : halves.snd.length < xs.length := by
      apply splitList_shorter_snd
      assumption
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length


def list_sorted [Ord α] (xs : List α) : Prop :=
  match xs with
  | [] => true
  | [_] => true
  | x :: y :: xs => if Ordering.isLT (compare x y) then list_sorted (y :: xs) else false

def test_list := [1, 2, 3, 4, 5]

theorem merge_correct [Ord α] (lst : List α) : list_sorted (mergeSort lst) := by
  induction lst with
  | nil => exact
