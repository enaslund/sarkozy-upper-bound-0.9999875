module

public import Supplement.PhysicalSelectedJointRootProducts
public import Supplement.PhysicalSelectedJointRootDensity

/-! Pointwise restoration on the actual aligned fold products. Every root shape
has equal fold-chamber halves and the finite density maximum is taken on them. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.TheoremCBlock Sarkozy.DensityUpgrade Sarkozy.FirstStagePaper Sarkozy.MiddleRecords
  Sarkozy.PartVRecords Sarkozy.FiveType Sarkozy.Labellings Sarkozy.MiddleComparison
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
open scoped Topology

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def foldFactor (w : Target.Weil) (L : ℕ) (j : Fin 2) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => oldFold b i (blockNonempty w b) j
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def foldDensityFactor (w : Target.Weil) (L : ℕ) (j : Fin 2) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => rootFoldMaximum (primes b) (blockNonempty w b) (root i) j
    | .inr _ => 1
  | .inl (.inl _) | .inr _ => 1

private theorem diagonal_order {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (c : ReflectionCut V) {ν lam : (c.Half → X) → ℝ} {M : ℝ} (h : ∀ x,ν x ≤ M*lam x) :
    c.Below (c.diagonalLaw ν) (M • c.diagonalLaw lam) := by
  have he : M • c.diagonalLaw lam - c.diagonalLaw ν = c.diagonalLaw (fun x => M*lam x-ν x) := by
    apply LinearMap.ext
    intro f
    change M*(∑ x,lam x*f (c.join x x))-(∑ x,ν x*f (c.join x x)) = ∑ x,(M*lam x-ν x)*f (c.join x x)
    simp only [sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  rw [ReflectionCut.Below,he]
  exact c.diagonalLaw_positive fun x => sub_nonneg.mpr (h x)

private theorem site_orders (w : Target.Weil) (L : ℕ) (j : Fin 2) {E : Finset (ScaleAtom L)}
    (hm : MiddleSupport E) (a : ScaleAtom L) (ha : a ∈ E) :
    let c := firstChamberCut (foldCutA j)
    let R := middleFactor w L true a
    let P := foldFactor w L j a
    let K := c.diagonalLaw (halfMarginalPlus c R)
    c.Bracket K R K ∧ c.Below K (foldDensityFactor w L j a • P) := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  simp only [middleFactor,foldFactor,foldDensityFactor,hs,ite_true]
  let hn := blockNonempty w b
  let c := firstChamberCut (foldCutA j)
  let u := midComponent (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) OpsVariance.rootIdx
  have hb := bracket_diagonal_marginals c u.nonneg
  rw [physical_root_halves (primes b) hn (root i) j,←UpperComparison.halfMarginalPlus_signedIntegral] at hb
  refine ⟨hb,?_⟩
  have he : oldFold b i hn j = c.diagonalLaw (foldHalfLaw (primes b) hn j).weight :=
    (eq_diagonalLaw_of_isDiagonalAt c (isDiagonalAt_fold _ j)).trans (congrArg c.diagonalLaw (oldFold_half i hn j))
  rw [he,oldRoot_half]
  exact diagonal_order c (rootFoldMaximum_dominates (primes b) hn (root i) j)

private theorem compare_products {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (c : ReflectionCut Slot) (O R P K : ∀ a,SlotMeasure (X a))
    (M : J → ℝ) (E : Finset J) (hO : ∀ a,c.Positive (O a)) (F : (∀ a,X a) → ℝ)
    (hs : ∀ a ∈ E,c.Bracket (K a) (R a) (K a) ∧ c.Below (K a) (M a • P a)) :
    diagonalIntegral (tensorLaw (onBlocks E R O)) F ≤
      (∏ a∈E,M a)*diagonalIntegral (tensorLaw (onBlocks E P O)) F := by
  let D := onBlocks E K O
  let T (a) := (if a∈E then M a else 1) • onBlocks E P O a
  have hb (a) : c.Bracket (D a) (onBlocks E R O a) (D a) := by
    by_cases ha : a∈E
    · simpa only [D,onBlocks,ha,ite_true] using (hs a ha).1
    · simpa only [D,onBlocks,ha,ite_false] using (hO a).bracket_self
  have hd (a) : c.Below (D a) (T a) := by
    by_cases ha : a∈E
    · simpa only [D,T,onBlocks,ha,ite_true] using (hs a ha).2
    · simp only [D,T,onBlocks,ha,ite_false,one_smul,ReflectionCut.Below,sub_self]
      exact Variance.positive_zero c
  have hcon := abs_energy_le_of_brackets hb F
  rw [Real.mul_self_sqrt ((ReflectionCut.Positive.tensor (fun a => (hb a).1)).diagonal_nonneg F)] at hcon
  have hdom := energy_le_of_orders c T D (fun a => (hb a).1) hd F
  dsimp only [T] at hdom
  rw [tensorLaw_smul] at hdom
  have hprod : (∏ a,if a∈E then M a else 1) = ∏ a∈E,M a := by rw [←prod_filter]; simp
  rw [hprod] at hdom
  exact ((le_abs_self _).trans hcon).trans hdom

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The actual fold product at either orientation carries the root product divided
by the product of the actual finite root-to-fold density maxima. -/
theorem physical_fold_carries_product :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (j : Fin 2),E.Nonempty → MiddleSupport E →
      let S := ∏ a ∈ E,(1+mass (middleFactor hW L false a))
      let CX := ∏ a ∈ E,selectionFactor decay paperTail (productionData H).S.selPre L a
      S*(productionData H).Y L B - (S-1)*((1+scaleU blockScale M₀ Qc stageTau L)*CX*(productionData H).Y L B+
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤
        (∏ a∈E,foldDensityFactor hW L j a)*
        diagonalIntegral (tensorLaw (onBlocks E (foldFactor hW L j) ((productionData H).R.law paperTail L))) (Fₗ L B)) := by
  obtain ⟨c,hc,ht⟩ := physical_root_carries_product U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E j hE hm S CX
  let R := middleFactor hW L true
  let cut := firstChamberCut (foldCutA j)
  let K (a : ScaleAtom L) := cut.diagonalLaw (halfMarginalPlus cut (R a))
  have hs := compare_products (X := BlockFrame.BlockLabel paperM0 blocks paperTail L) cut
    ((productionData H).R.law paperTail L) R (foldFactor hW L j) K (foldDensityFactor hW L j) E
    ((productionData H).law_positive (isFamilyCut_fold j) L) (Fₗ L B) (site_orders hW L j hm)
  exact (hL C hC hi B hB hY E hE hm).trans hs

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
