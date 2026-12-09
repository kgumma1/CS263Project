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

import Init.System.IO

def start := do
  IO.monoMsNow


#eval start

inductive bit where
| Zero
| One
| Fail

noncomputable def pmfFunc (a b x : ℤ) : ENNReal :=
    if a ≤ x ∧ x < b then ENNReal.ofReal (1 / (b - a)) else 0

noncomputable def getPMF (a b : ℕ) (h : a < b) : PMF ℕ :=
  let set := Set.Ico a b;
  have set_Finite : Set.Finite set := sorry;
  have set_nonEmpty : Set.Nonempty set := sorry;
  have is_pmeasure := ProbabilityTheory.isProbabilityMeasure_uniformOn set_Finite set_nonEmpty;
  MeasureTheory.Measure.toPMF (ProbabilityTheory.uniformOn set)
-- PMF.filter **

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

def DDH {grp : Type u} [Group grp] [IsCyclic grp]
    (gen : grp)
    (adv : grp → grp → grp → ℕ → bit)
    (order : ℕ)
    (h_order : 1 < order)
  : Prop :=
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

def adv_succeeds (adv : (g_x g_r mg_rx : G) → (l : ℕ) → bit) (h_lam : 1 < l) : Prop :=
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

def reduction (adv : (g_x g_r mg_rx : G) → (l : ℕ) → bit) (g_a g_b g_ab_r : G) (order : ℕ) : bit :=
  adv g_a g_b g_ab_r order

theorem red_succeeds
    {adv : (g_x g_r mg_rx : G) → (l : ℕ) → bit}
    {order : ℕ}
    {h_order : 1 < order}
    (h_adv : adv_succeeds G g adv h_order)
    :
    let a : PMF ℕ := (getPMF 1 order h_order);
    let b : PMF ℕ := (getPMF 1 order h_order);
    let r : PMF ℕ := (getPMF 1 order h_order);
    let g_a : PMF G := PMF.seq (PMF.map NPow.npow a) (PMF.pure g);
    let g_b : PMF G := PMF.seq (PMF.map NPow.npow b) (PMF.pure g);
    let g_ab : PMF G := PMF.seq (PMF.map NPow.npow (PMF.seq (PMF.map Mul.mul a) b)) (PMF.pure g);
    let g_r : PMF G := PMF.seq (PMF.map NPow.npow r) (PMF.pure g);
    let red_ab : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map (reduction G adv) g_a) g_b) g_ab) bit.Zero;
    let red_r : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map (reduction G adv) g_a) g_b) g_r) bit.One;
    (∀ n : ℕ, (addFuncs_Prob red_ab red_r) n ≥ 1 / (Polynomial.eval n 1)) := by

    let a : PMF ℕ := (getPMF 1 order h_order);
    let b : PMF ℕ := (getPMF 1 order h_order);
    let r : PMF ℕ := (getPMF 1 order h_order);
    let g_a : PMF G := PMF.seq (PMF.map NPow.npow a) (PMF.pure g);
    let g_b : PMF G := PMF.seq (PMF.map NPow.npow b) (PMF.pure g);
    let g_ab : PMF G := PMF.seq (PMF.map NPow.npow (PMF.seq (PMF.map Mul.mul a) b)) (PMF.pure g);
    let g_r : PMF G := PMF.seq (PMF.map NPow.npow r) (PMF.pure g);
    let red_ab : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map (reduction G adv) g_a) g_b) g_ab) bit.Zero;
    let red_r : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map (reduction G adv) g_a) g_b) g_r) bit.One;
    let keys : PMF (G × ℕ) := PMF.map (KeyGen G g) a;
    let pk : PMF G := PMF.map Prod.fst keys;
    let ct0' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.Zero)) b;
    let ct1' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.One)) b;
    let ct0 := (PMF.map Prod.fst ct0', PMF.map Prod.snd ct0');
    let ct1 := (PMF.map Prod.fst ct1', PMF.map Prod.snd ct1');
    let adv0 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct0.fst) ct0.snd) bit.Zero;
    let adv1 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct1.fst) ct1.snd) bit.One;

    have adv_succ : (∀ n : ℕ, (addFuncs_Prob adv0 adv1) n ≥ 1 / (Polynomial.eval n 1)) := h_adv
    have red_succ : (∀ n : ℕ, (addFuncs_Prob red_ab red_r) n ≥ 1 / (Polynomial.eval n 1)) := sorry
    apply red_succ

open Classical in
theorem DDH_imp_security
    (g : G)
    (adv : G → G → G → ℕ → bit)
    (order : ℕ)
    (h_order : 1 < order)
    (h_DDH : DDH g adv order h_order) : ¬ (adv_succeeds G g adv h_order) :=
    Classical.byContradiction
      (fun h_adv : (adv_succeeds G g adv h_order) =>
        let x : PMF ℕ := (getPMF 1 order h_order);
        let r : PMF ℕ := (getPMF 1 order h_order);
        let keys : PMF (G × ℕ) := PMF.map (KeyGen G g) x;
        let pk : PMF G := PMF.map Prod.fst keys;
        let ct0' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.Zero)) r;
        let ct1' : PMF (G × G) := PMF.seq (PMF.seq (PMF.map (Enc G g) pk) (PMF.pure bit.One)) r;
        let ct0 := (PMF.map Prod.fst ct0', PMF.map Prod.snd ct0');
        let ct1 := (PMF.map Prod.fst ct1', PMF.map Prod.snd ct1');
        let adv0 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct0.fst) ct0.snd) bit.Zero;
        let adv1 : ℕ → ENNReal := PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv pk) ct1.fst) ct1.snd) bit.One;
        have adv_poly : (∀ n : ℕ, (addFuncs_Prob adv0 adv1) n ≥ 1 / (Polynomial.eval n 1)) := h_adv

        have ddh_equiv : comp_equiv
            (PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv0 pk) ct0.fst) ct0.snd) bit.One)
            (PMFtoFunc (PMF.seq (PMF.seq (PMF.map adv1 pk) ct1.fst) ct1.snd) bit.One) := h_DDH
        have adv_not_poly : (∀ p, Filter.Tendsto
            (fun (x : ℕ) => Polynomial.eval x p * (subtractFuncs (addFuncs_Prob adv0 adv1) (fun n => 1 / 2)))
              Filter.atTop (nhds 0)) := ddh_equiv
        sorry
      )


#eval start
