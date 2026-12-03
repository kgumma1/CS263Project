import PKE.Basic

import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Notation
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

-- structure C_Group where
--   (α : Type u)
--   mul : α → α → α
--   one : α
--   g : α
--   inv : α → α
--   mul_assoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z)
--   mul_one : ∀ x : α, mul x one = x
--   one_mul : ∀ x : α, mul one x = x
--   inv_mul_cancel : ∀ x : α, mul (inv x) x = one
--   pow : α → Nat → α
--   gen_el : ∀ x : α, ∃ z : Nat, pow g z = x
--   ord : Nat


-- structure G

-- theorem G_Cylic : IsCyclic G := by sorry

-- inductive DDH_Triple (α : Type u) (grp : (C_Group α)) (a : Nat) (b : Nat) where
-- | g_ab : (grp.g, grp.exp grp.g a, grp.exp grp.g b, grp.exp grp.g (a * b))
-- | r : (grp.g, grp.exp grp.g a, grp.exp grp.g b, grp.exp grp.g (RandNat 0 grp.ord))

-- def DDH_Triple (grp : C_Group) (a : Nat)  (b : Nat): (grp : C_Group) :=
-- | g_ab : (grp.g, (grp.exp grp.g a), (grp.exp grp.g b), (grp.exp grp.g (a * b)))
-- | r : (grp.g, grp.exp grp.g a, grp.exp grp.g b, grp.exp grp.g (RandNat 0 grp.ord))

-- structure DDH_Triple (grp : (C_Group α)) (a : Nat) (b : Nat) where
--   generator : α
--   g_a : α
--   g_b : α
--   g_r : α

-- inductive DDH_Triple (grp : C_Group) (a : Nat) (b : Nat) where
-- | g_ab (α × α)
-- | r : (α × α × α × α)


inductive comp_equiv {}

-- inductive DDH_Triple (grp : C_Group) where
-- | g_ab (g : grp.α) (g_a : grp.α) (g_b : grp.α)  (g_ab : grp.α)

inductive bit where
| Zero
| One

theorem DDH {grp : Type u} [Group grp] [IsCyclic grp]
    (gen : u)
    (adv : u → u → u → bit)
  : PMF.map (adv gen ()) := by sorry
  -- uniform distribution from 0 to orderOf(grp)


variable (G : Type u) [Pow G ℤ]
theorem G_Cyclic : IsCyclic G := by sorry
