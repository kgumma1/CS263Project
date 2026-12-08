import PKE.Basic


import Mathlib.Algebra.Group.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Group.DivInvMonoid

import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Finset.Defs
import Mathlib.Order.Interval.Set.Defs

import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Basic

import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Algebra.Polynomial.Eval.Defs

inductive bit where
| Zero
| One
| Fail

-- #check MeasureTheory.Measure.uniformOfFinset (Finset.Ioc (0 : ℤ) (orderOf(grp) : ℤ))

-- noncomputable def getPMF (a b : ℤ) (h : a > b):=
--   MeasureTheory.Measure.toPMF (MeasureTheory.Measure.uniformOfFinset (Finset.Ioc a b))

noncomputable def pmfFunc (a b x : ℤ) : ENNReal :=
    if a ≤ x ∧ x < b then ENNReal.ofReal (1 / (b - a)) else 0

-- theorem pmfFuncSum (a b : ℤ) (h : a < b) : (tsum (pmfFunc a b)) ≠ 0 ∧ (tsum (pmfFunc a b) ≠ ⊤) :=
--   by have can_sum := Summable pmfFunc (SummationFilter.conditional ℤ)
--     have summation_def := tsum_def pmfFunc can_sum

-- set_option trace.Meta.synthInstance true

-- theorem pmf_is_uniform : ()

-- def getPMF (a b : ℤ) (h : a < b) : PMF ℤ :=
--   let finset := Finset.Ico a b;
--   have univ := Set.ordConnected_Ico finset;
--   MeasureTheory.Measure.toPMF (MeasureTheory.Measure.uniformOfFinset (finset))

-- def getPMF (a b : ℤ) (h : a < b) : PMF ℤ :=
--   MeasureTheory.Measure.toPMF (MeasureTheory.Measure.uniformOn (Set.Ico a b))

-- set_option trace.Meta.synthInstance true

noncomputable def getPMF (a b : ℕ) (h : a < b) : PMF ℕ :=
  let set := Set.Ico a b;
  have set_Finite : Set.Finite set := sorry;
  have set_nonEmpty : Set.Nonempty set := sorry;
  have is_pmeasure := ProbabilityTheory.isProbabilityMeasure_uniformOn set_Finite set_nonEmpty;
  MeasureTheory.Measure.toPMF (ProbabilityTheory.uniformOn set)


-- inductive finset_els (a b : ℤ) (h : a < b) : Finset ℤ → Prop where
-- |
-- PMF.filter **
-- def getPMF (a b : ℤ) (h : a < b) : PMF ℤ :=
--   -- let finset := (Finset.Ioc a b) ;
--   -- have finsetEls := ∀ e ∈ finset, a ≤ e ∧ e < b ;
--   -- have finsetVals := ∀ e ∈ finset, pmfFunc a b e = EReal.toENNReal (Real.toEReal (1 / (b - a)))
--   -- have finsetNonVals := ∀ e ∉ finset, pmfFunc a b e = 0
--   have h1 := sorry;
--   have h2 := sorry;
--   PMF.ofFinset (pmfFunc a b) (Finset.Ico a b) (h1) (h2)

noncomputable def subtractFuncs (f1 : ℕ → ENNReal) (f2 : ℕ → ENNReal) : ℕ → ENNReal :=
  (fun n => if (f1 n) > (f2 n) then (f1 n) - (f2 n) else (f2 n) - (f1 n))

inductive comp_equiv (f1 : ℕ → ENNReal) : (ℕ → ENNReal) → Prop where
| from_limit : {f2' : ℕ → ENNReal}
    → (∀ p, Filter.Tendsto
      (fun (x : ℕ) => Polynomial.eval x p * (subtractFuncs f1 f2))
       Filter.atTop (nhds 0))
    → comp_equiv f1 f2'

noncomputable def PMFtoFunc (p : PMF (ℕ → bit)) (b : bit) : ℕ → ENNReal :=
  (fun n => (PMF.seq p (pure n)) b)

theorem DDH {grp : Type u} [Group grp] [IsCyclic grp]
    (gen : grp)
    (adv : grp → grp → grp → ℕ → bit)
    (order : ℕ)
    {h_order : 1 < order}
  :
  let a : PMF ℕ := (getPMF 1 order h_order);
  let b : PMF ℕ := (getPMF 1 order h_order);
  let r : PMF ℕ := (getPMF 1 order h_order);
  let g_a : PMF grp := PMF.seq (PMF.map NPow.npow a) (PMF.pure gen);
  let g_b : PMF grp := PMF.seq (PMF.map NPow.npow b) (PMF.pure gen);
  let g_ab : PMF grp := PMF.seq (PMF.map NPow.npow (PMF.seq (PMF.map Mul.mul a) b)) (PMF.pure gen);
  let g_r : PMF grp := PMF.seq (PMF.map NPow.npow r) (PMF.pure gen);
  comp_equiv
  (PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv g_a) g_b) g_ab) bit.One)
  (PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv g_a) g_b) g_r) bit.One)
   := by sorry

variable (G : Type u) [Group G] [IsCyclic G] [DecidableEq G]

variable (g : G)

def KeyGen (r : ℕ) : G × ℕ :=
  (g ^ r, r)

def Enc (pk : G) (m : bit) (r : ℕ) : G × G :=
  match m with
  | bit.Zero => (g ^ r, (pk ^ r) * (g ^ 0))
  | bit.One => (g ^ r, (pk ^ r) * g)
  | bit.Fail => (g, g)


def Dec (sk : ℤ) (ct : G × G) : bit :=
  let mhat := (ct.fst ^ (-sk)) * ct.snd ;
  if mhat = g ^ 0 then bit.Zero else (if mhat = g then bit.One else bit.Fail)

noncomputable def addFuncs_Prob (f1 : ℕ → ENNReal) (f2 : ℕ → ENNReal) : ℕ → ENNReal :=
  (fun n => ((f1 n) / 2) + ((f2 n) / 2))

-- theorem adv_succeeds (adv : (g_x g_r mg_rx : G) → (l : ℕ) → bit)
--   {h_lam : 1 < l}
--   :
--   let x : PMF ℕ := (getPMF 1 l h_lam);
--   let r : PMF ℕ := (getPMF 1 l h_lam);
--   let keys : PMF (G × ℕ) := PMF.map (KeyGen G g) x;
--   let pk : PMF G := PMF.map Prod.fst keys;
--   let ct0' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.Zero)) r;
--   let ct1' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.One)) r;
--   let ct0 := (PMF.map Prod.fst ct0', PMF.map Prod.snd ct0');
--   let ct1 := (PMF.map Prod.fst ct1', PMF.map Prod.snd ct1');
--   let adv0 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct1.fst) ct1.snd) bit.Zero;
--   let adv1 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct1.fst) ct1.snd) bit.One;
--   ∀ n : ℕ, (addFuncs_Prob adv0 adv1) n ≥ 1 / (Polynomial.eval n 1)
--   := by sorry

def adv_succeeds
  {h_lam : 1 < l} (adv : (g_x g_r mg_rx : G) → (l : ℕ) → bit) : Prop :=
  let x : PMF ℕ := (getPMF 1 l h_lam);
  let r : PMF ℕ := (getPMF 1 l h_lam);
  let keys : PMF (G × ℕ) := PMF.map (KeyGen G g) x;
  let pk : PMF G := PMF.map Prod.fst keys;
  let ct0' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.Zero)) r;
  let ct1' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.One)) r;
  let ct0 := (PMF.map Prod.fst ct0', PMF.map Prod.snd ct0');
  let ct1 := (PMF.map Prod.fst ct1', PMF.map Prod.snd ct1');
  let adv0 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct0.fst) ct0.snd) bit.Zero;
  let adv1 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct1.fst) ct1.snd) bit.One;
  (∀ n : ℕ, (addFuncs_Prob adv0 adv1) n ≥ 1 / (Polynomial.eval n 1))


def Reduction (order g_a g_b g_ab_r : G) (adv : (lam g_x g_r mg_rx : G) → bit) : bit :=
  adv order g_a g_b g_ab_r

theorem reduction_correct ()
