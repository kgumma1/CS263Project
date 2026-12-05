import PKE.Basic


import Mathlib.Algebra.Group.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Group.DivInvMonoid

import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Finset.Defs

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

inductive comp_equiv {}

inductive bit where
| Zero
| One
| Fail

-- #check MeasureTheory.Measure.uniformOfFinset (Finset.Ioc (0 : ℤ) (orderOf(grp) : ℤ))

-- noncomputable def getPMF (a b : ℤ) (h : a > b):=
--   MeasureTheory.Measure.toPMF (MeasureTheory.Measure.uniformOfFinset (Finset.Ioc a b))

-- def pmfFunc (a b x : ℤ) : ENNReal :=
--     if a ≤ x ∧ x < b then 1 else 0

-- theorem pmfFuncSum (a b : ℤ) (h : a < b) : (tsum (pmfFunc a b)) ≠ 0 ∧ (tsum (pmfFunc a b) ≠ ⊤) :=
--   by have can_sum := Summable pmfFunc (SummationFilter.conditional ℤ)
--     have summation_def := tsum_def pmfFunc can_sum


def getPMF (a b : ℤ) (h : a < b) : PMF ℤ :=
  sorry

-- set_option trace.Meta.synthInstance true

theorem DDH {grp : Type u} [Group grp] [IsCyclic grp]
    (gen : grp)
    (adv : grp → grp → grp → Nat → bit)
    (lam : Nat)
    (order : Int)
    {h_order : order > 0}
    (a b : PMF ℤ := (getPMF 0 order) (h_order))
    (g_a := (PMF.map (npow_eq_pow) a) gen)
    (g_b := (PMF.map (npow_eq_pow) b) gen)
    (g_r := (PMF.map (npow_eq_pow) b) gen)
    (g_ab := (PMF.map (npow_eq_pow) ((PMF.map * a) b)) gen)
    (g_r := (PMF.map (npow_eq_pow) r) gen)
  : PMF.map adv (g_a)  := by sorry
  -- uniform distribution from 0 to orderOf(grp)



variable (G : Type u) [Group G] [IsCyclic G] [Pow G ℤ]
variable (g : G)

def KeyGen (lam : Nat) : (PMF G) × (PMF ℤ) :=
  sorry

def Enc (pk : G) (m : bit) (r : ℤ) (h_m : m = bit.Zero ∨ m = bit.One) : G × G :=
  match m with
  | bit.Zero => (g ^ r, (pk ^ r) * (g ^ 0))
  | bit.One => (g ^ r, (pk ^ r) * g)


set_option trace.Meta.synthInstance true

def Dec (sk : ℤ) (ct : G × G) : bit :=
  let mhat := (ct.fst ^ (-sk)) * ct.snd ;
  if mhat = g ^ 0 then bit.Zero else (if mhat = g then bit.One else bit.Fail)



def Reduction (g_x : G) (adv : (g_r g_rx ct : G) → bit) : bit :=
  sorry
