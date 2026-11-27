-- EXAMPLE FROM https://live.lean-lang.org/?from=lean#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAZCAc1PyNLgFpG4t6S4AzJEmQuYADs46aqQBQzOGgCm0GSH5C45GUkEByfiBSoFKUv0xYoSKAE9xklqvgAFOOoAmcAIqsZ0qAFcZjbuiEnoQwKAoygnziAG5mwEhY6J4AFA7uAFxwdlAQYACUVlIAKnpcEOiiAO5CVAL8SKzscFAyhN7o8MqiNCTiMgAeSOBJcJkANXCpcIDkRG55cIAphHATDoAURMtuowC8rJZwTCzAfHBgORCcdY7oLUhO5gLCqupacDqyb4Yi2KYW4vsDPHggggMAA%2Bs5QdBCiwABIyFqXdQgvRQRrEDgtNodB4iMS9AHDTzjSZrOaLDYOWYTDI7LB7RxgMDocwAfgOcEqnhI6jgQTMJFQZVRshOZwuyhFxh%2B9KknLg3OESECEGaMiZPE8AAMkIzmSzNRyjoKjvwIN4YGBzdC4HCEcB6sDZKi2OjVVjOsJuhICUyiVl9ksVjMNjTdn8GUzWey5QreWooAKhdJSqcIOccZLvmYZSwYzylYQVS11SQtTrI%2FrDWgBMczRareHxEA

import Mathlib.Basic.Logic.Basic -- basic facts in logic
-- theorems in Lean's mathematics library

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

inductive list_sorted [Ord α] : List α → Prop where
  | nil : list_sorted []
  | single : {x : α} → list_sorted [x]
  | step : {x : α} → {y : α} → {ys : List α}
      → (Ordering.isLE (Ord.compare x y))
      → list_sorted (y :: ys)
      → list_sorted (x :: y :: ys)

inductive is_lowerbound [Ord α] (x : α) : List α → Prop where
  | nil : is_lowerbound x []
  | step : {y : α} → {ys : List α}
      → (Ordering.isLE (Ord.compare x y))
      → is_lowerbound x ys
      → is_lowerbound x (y :: ys)

-- theorem x_lt_xs [Ord α] {(x :: xs) : List α} (h_xlist_sorted : list_sorted (x :: xs))
--     : list_sorted xs := by
--     induction xs with
--     | nil => intro x h_xlist_sorted; exact .nil
--     |
theorem tail_sorted [Ord α] {x : α} {xs : List α} : list_sorted (x :: xs) → list_sorted xs
  | .single => .nil
  | .step _ yys => yys

theorem lb_sorted [Ord α] {x : α} {xs : List α} :
    is_lowerbound x xs → list_sorted xs → list_sorted (x :: xs)
  | .nil, _ => .single
  | .step le_lb _, yys_ls => .step le_lb yys_ls

theorem lb_trans [Ord α] {x : α} {y : α} {ys : List α}
    (x_lt_y : (Ordering.isLE (Ord.compare x y))) (y_lb_ys : is_lowerbound y ys)
    : is_lowerbound x ys := by
  induction y_lb_ys with
  | nil => exact .nil
  | step le xys ih =>

theorem sorted_lb [Ord α] {x : α} {xs : List α} (h_xlist_sorted : list_sorted (x :: xs))
    : is_lowerbound x xs := by
  revert x
  induction xs with
  | nil => intro x h_xlist_sorted; apply is_lowerbound.nil
  | cons y ys ih =>
      intro x h_xlist_sorted
      cases h_xlist_sorted with
      | step le yys =>
        have y_lb_ys : is_lowerbound y ys := ih yys
        have y_le_y : (Ordering.isLE (Ord.compare y y)) := sorry
        have y_lb_yys : is_lowerbound y (y :: ys) := is_lowerbound.step y_le_y y_lb_ys






  -- | .single => .nil
  -- | .step le xxs => .step le x xs

-- theorem prepend_sorted [Ord α] {x : α} {y : α} {ys : List α}
--     (h_xlty : Ordering.isLE (Ord.compare x y))
--     (h_ylist_sorted : list_sorted (y :: ys))
--     : is_lowerbound x (y :: ys)

-- theorem merge_lowerbound [Ord α] {x : α} {xs : List α} {y : α} {ys : List α}
--     (h_xlist_sorted : list_sorted (x :: xs))
--     (h_ylist_sorted : list_sorted (y :: ys))
--     : merge (x :: xs) (y :: ys)

theorem merge_maintains_sort [Ord α] {x_list : List α} {y_list : List α}
   (h_xlist_sorted : list_sorted x_list) (h_ylist_sorted : list_sorted y_list)
   : list_sorted (merge x_list y_list) := by
  fun_induction merge with
    | case1 => assumption
    | case2 => assumption
    | case3 x xs y ys x_lt_y ih =>
      have xs_sorted : list_sorted xs := tail_sorted h_xlist_sorted
      have merged_sorted : list_sorted (merge xs (y :: ys)) := ih xs_sorted h_ylist_sorted

      -- x is lower bound for xs
      -- x is lower bound for ys
      -- lower bound for xs and ys is lb for merge xs ys (separate theorem)
      -- lb_sorted x (merge ...) => sorted


-- ih : list_sorted xs → list_sorted (y :: ys) → list_sorted (merge xs (y :: ys))
-- ⊢ list_sorted (x :: merge xs (y :: ys))
    | case4 =>
    | case5 =>
