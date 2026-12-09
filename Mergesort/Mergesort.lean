import Mergesort.Basic
-- EXAMPLE FROM https://live.lean-lang.org/?from=lean#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAZCAc1PyNLgFpG4t6S4AzJEmQuYADs46aqQBQzOGgCm0GSH5C45GUkEByfiBSoFKUv0xYoSKAE9xklqvgAFOOoAmcAIqsZ0qAFcZjbuiEnoQwKAoygnziAG5mwEhY6J4AFA7uAFxwdlAQYACUVlIAKnpcEOiiAO5CVAL8SKzscFAyhN7o8MqiNCTiMgAeSOBJcJkANXCpcIDkRG55cIAphHATDoAURMtuowC8rJZwTCzAfHBgORCcdY7oLUhO5gLCqupacDqyb4Yi2KYW4vsDPHggggMAA%2Bs5QdBCiwABIyFqXdQgvRQRrEDgtNodB4iMS9AHDTzjSZrOaLDYOWYTDI7LB7RxgMDocwAfgOcEqnhI6jgQTMJFQZVRshOZwuyhFxh%2B9KknLg3OESECEGaMiZPE8AAMkIzmSzNRyjoKjvwIN4YGBzdC4HCEcB6sDZKi2OjVVjOsJuhICUyiVl9ksVjMNjTdn8GUzWey5QreWooAKhdJSqcIOccZLvmYZSwYzylYQVS11SQtTrI%2FrDWgBMczRareHxEA
-- SOME THEOREMS DERIVED FROM https://www.daniellowengrub.com/blog/2026/04/30/lean

import Mathlib.Basic.Logic.Basic -- basic facts in logic
-- theorems in Lean's mathematics library
import Init.System.IO

def start := do
  IO.monoMsNow

#eval start

-- def print := IO.print a

def merge [Ord α] (xs : List α) (ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x'::xs', y'::ys' =>
    if Ordering.isLE (Ord.compare x' y')
        then x' :: merge xs' (y' :: ys')
        else y' :: merge (x'::xs') ys'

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
theorem tail_sorted [Ord α] {x : α} {xs : List α} :
    list_sorted (x :: xs) → list_sorted xs
  | .single => .nil
  | .step _ yys => yys

theorem tail_lowerbound [Ord α] (bound : α) {x : α} {xs : List α} :
    is_lowerbound bound (x :: xs) → is_lowerbound bound xs
  | .step _ lb => lb

theorem lowerbound_le [Ord α] (bound : α) {x : α} {xs : List α} :
    is_lowerbound bound (x :: xs) → (Ordering.isLE (Ord.compare bound x) = true)
  | .step le _ => le

theorem lb_sorted [Ord α] {x : α} {xs : List α} :
    is_lowerbound x xs → list_sorted xs → list_sorted (x :: xs)
  | .nil, _ => .single
  | .step le_lb _, yys_ls => .step le_lb yys_ls

theorem y_le_y [Ord α] (y : α) :
    (Ordering.isLE (Ord.compare y y) = true) := by
  sorry

theorem le_trans [Ord α] {x : α} {y : α} {z : α}
    (x_lt_y : Ordering.isLE (Ord.compare x y) = true)
    (y_lt_z : Ordering.isLE (Ord.compare y z) = true) :
    (Ordering.isLE (Ord.compare x z) = true) := by
    sorry

theorem not_le_le [Ord α] {x : α} {y : α}
    (x_notle_y : ¬(compare x y).isLE = true) :
    (Ordering.isLE (Ord.compare y x) = true) := by
    sorry

theorem lb_trans [Ord α] {x : α} {y : α} {ys : List α}
    (x_lt_y : (Ordering.isLE (Ord.compare x y))) (y_lb_ys : is_lowerbound y ys)
    : is_lowerbound x ys := by
  induction y_lb_ys with
  | nil => exact .nil
  | step le y_lb_zs x_lb_zs =>
    have y_lb_zzs := is_lowerbound.step le y_lb_zs
    have x_lt_z := le_trans x_lt_y le
    have x_lb_zzs := is_lowerbound.step (x_lt_z) x_lb_zs
    apply x_lb_zzs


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
        have y_lb_yys : is_lowerbound y (y :: ys) := is_lowerbound.step (y_le_y y) y_lb_ys
        have x_lb_yys : is_lowerbound x (y :: ys) := lb_trans le y_lb_yys
        apply x_lb_yys

theorem merge_maintains_lb [Ord α] {x_list : List α} {y_list : List α} (bound : α)
    (h_xlist_sorted : list_sorted x_list)
    (h_ylist_sorted : list_sorted y_list)
    (bound_lb_xlist : is_lowerbound bound x_list)
    (bound_lb_ylist : is_lowerbound bound y_list)
    : is_lowerbound bound (merge x_list y_list) := by
  fun_induction merge with
    | case1 => assumption
    | case2 => assumption
    | case3 x xs y ys le ih =>
        have bound_lb_xs : is_lowerbound bound xs := tail_lowerbound bound bound_lb_xlist
        have bound_lb_merge : is_lowerbound bound (merge xs (y :: ys))
          :=  ih (tail_sorted h_xlist_sorted) h_ylist_sorted
              (bound_lb_xs) bound_lb_ylist
        have bound_le_x : Ordering.isLE (Ord.compare bound x) := lowerbound_le bound bound_lb_xlist
        have bound_lb_xmerge : is_lowerbound bound (x :: merge xs (y :: ys)) :=
          .step bound_le_x bound_lb_merge
        apply bound_lb_xmerge
    | case4 x xs y ys le ih =>
        have bound_lb_ys : is_lowerbound bound ys := tail_lowerbound bound bound_lb_ylist
        have bound_lb_merge : is_lowerbound bound (merge (x :: xs) ys)
          :=  ih h_xlist_sorted (tail_sorted h_ylist_sorted)
              bound_lb_xlist bound_lb_ys
        have bound_le_y : Ordering.isLE (Ord.compare bound y) := lowerbound_le bound bound_lb_ylist
        have bound_lb_ymerge : is_lowerbound bound (y :: merge (x :: xs) ys) :=
          .step bound_le_y bound_lb_merge
        apply bound_lb_ymerge

theorem merge_maintains_sort [Ord α] {x_list : List α} {y_list : List α}
   (h_xlist_sorted : list_sorted x_list) (h_ylist_sorted : list_sorted y_list)
   : list_sorted (merge x_list y_list) := by
  fun_induction merge with
    | case1 => assumption
    | case2 => assumption
    | case3 x xs y ys x_le_y ih =>
      have xs_sorted : list_sorted xs := tail_sorted h_xlist_sorted
      have merged_sorted : list_sorted (merge xs (y :: ys)) := ih xs_sorted h_ylist_sorted
      have x_lb_xs : is_lowerbound x xs := sorted_lb h_xlist_sorted
      have x_lb_yys : is_lowerbound x (y :: ys)
          := sorted_lb (list_sorted.step x_le_y h_ylist_sorted)
      have x_lb_merge : is_lowerbound x (merge xs (y :: ys))
          := merge_maintains_lb x xs_sorted h_ylist_sorted x_lb_xs x_lb_yys
      apply (lb_sorted x_lb_merge merged_sorted)
    | case4 x xs y ys x_notle_y ih =>
      have ys_sorted : list_sorted ys := tail_sorted h_ylist_sorted
      have merged_sorted : list_sorted (merge (x :: xs) ys) := ih h_xlist_sorted ys_sorted
      have y_lb_ys : is_lowerbound y ys := sorted_lb h_ylist_sorted
      have y_lb_xxs : is_lowerbound y (x :: xs)
          := sorted_lb (list_sorted.step (not_le_le x_notle_y) h_xlist_sorted)
      have y_lb_merge : is_lowerbound y (merge (x :: xs) ys)
          := merge_maintains_lb y h_xlist_sorted ys_sorted y_lb_xxs y_lb_ys
      apply (lb_sorted y_lb_merge merged_sorted)

theorem mergesort_correct [Ord α] {list : List α} : list_sorted (mergeSort list) := by
  fun_induction mergeSort with
  | case1 _ => exact list_sorted.nil
  | case2 _ _ => exact list_sorted.single
  | case3 _ _ _ _ _ _ fst_sorted snd_sorted =>
    apply merge_maintains_sort fst_sorted snd_sorted


#eval start
