module

public import Supplement.PhysicalSelectedMiddleMatchingBinaryLaw
public import Supplement.PhysicalSelectedJointMeanRawPrices

/-! Leading and remainder brackets on the two native matching tags in the
actual selected comparison, at their unrounded physical coefficients. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.Labellings Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.MiddleRecords Sarkozy.ComparisonLawPaper Sarkozy.NormBoundsPaper2
  Sarkozy.NormBoundsPaper3 Sarkozy.Mixing Sarkozy.SignedGram Sarkozy.IndexSupport ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def leadPrice (b : Blk) (α : ℝ) := α/(1-1/(blockLeast b:ℝ))
noncomputable def remPrice (b : Blk) (α : ℝ) := 10*α*radius b^2

noncomputable def diagonal (w : Target.Weil) (b : Blk) (s : Bool) :=
  reservedCut.diagonalLaw (halfWeight w b (orientation s))

theorem native_diagonal_nonneg (w : Target.Weil) (b : Blk) (s : Bool) (x : Half b) :
    0≤halfWeight w b (orientation s) x := by
  apply plusMarginal_nonneg
  exact (emit (blockGraphLaw (primes b) (Sarkozy.Labellings.matchGraph (Fin 2)) (blockNonempty w b).E2)
    (midEmission (Sarkozy.Labellings.matching (orientation s)))).nonneg

private theorem denominator (b : Blk) : 0<1-1/(blockLeast b:ℝ) := by
  have h:=actual_prime_floor b
  rw [sub_pos,div_lt_one (by linarith)]
  linarith

private theorem native_sq (w : Target.Weil) (b : Blk) (s : Fin 2) (F : Half b→ℝ) :
    halfE w b s (fun x=>F x^2)=ip (fun k=>m3 (primes b k)) (lift3 (me (primes b) s F)) (lift3 (me (primes b) s F)) := by
  simp only [half_raw,ip,Matrix.mulVec_diagonal,dotProduct,lift3,me,rawPlace]
  exact sum_congr rfl fun _ _=>by ring

theorem leading_bracket (w : Target.Weil) (b : Blk) (s : Bool) {α : ℝ} (ha : 0≤α) :
    reservedCut.Bracket (leadPrice b α • diagonal w b s) (α • oneLaw w b s) (leadPrice b α • diagonal w b s) := by
  apply bracket_of_norm_bound reservedCut (native_diagonal_nonneg w b s) (div_nonneg ha (denominator b).le)
  intro F G
  let j:=orientation s
  have hb := (block_star (primes b) (blockE_nonempty (primes b) (classThree_blockPrimes b))
    (fun k=>(blockPrimes_mod_ge b k).1) (actual_prime_floor b) (fun k=>by exact_mod_cast blockLeast_le b k)
    (lift3 (me (primes b) j F)) (lift3 (me (primes b) j G))).2
  change |nativeLead b j F G| ≤ (radius b/(1-1/(blockLeast b:ℝ)))*(_*_) at hb
  rw [←native_sq w b j F,←native_sq w b j G] at hb
  change |α*reservedCut.form (oneLaw w b s) F G|≤_
  rw [abs_mul,abs_of_nonneg ha,native_form,abs_div,abs_of_pos (radius_pos b)]
  have h1 := div_le_div_of_nonneg_right hb (radius_pos b).le
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  apply h2.trans_eq
  have algebra (a r d u v : ℝ) (hr : r≠0) (hd : d≠0) : a*((r/d*(u*v))/r)=a/d*u*v := by
    field_simp [hr,hd]
  rw [algebra α (radius b) (1-1/(blockLeast b:ℝ))
    (Real.sqrt (halfE w b j (fun x=>F x^2))) (Real.sqrt (halfE w b j (fun x=>G x^2)))
    (radius_pos b).ne' (denominator b).ne']
  simp only [halfE,pow_two,j]

structure Arm (w : Target.Weil) (b : Blk) (s : Bool) (α : ℝ) (Z : SlotMeasure (Label b)) : Prop where
  lead : reservedCut.Bracket (leadPrice b α • diagonal w b s) (α • oneLaw w b s) (leadPrice b α • diagonal w b s)
  rest : reservedCut.Bracket (remPrice b α • diagonal w b s) (Z-α • oneLaw w b s) (remPrice b α • diagonal w b s)

theorem arm_of_bound (w : Target.Weil) (b : Blk) (s : Bool) {α : ℝ} (ha : 0≤α) (Z : SlotMeasure (Label b))
    (h : ∀F G,|reservedCut.form Z F G-α*(nativeLead b (orientation s) F G/radius b)|≤remPrice b α*nativeNorm w b (orientation s) F G) :
    Arm w b s α Z := by
  refine ⟨leading_bracket w b s ha,?_⟩
  apply bracket_of_norm_bound reservedCut (native_diagonal_nonneg w b s) (mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _))
  intro F G
  change |reservedCut.form Z F G-α*reservedCut.form (oneLaw w b s) F G| ≤ _
  rw [native_form]
  exact (h F G).trans_eq (by simp only [nativeNorm,halfE,pow_two,remPrice];ring)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

/-- One common injective selector recognizes both original matching tags of
the selected comparison and their individual weighted remainder brackets. -/
theorem selected_arm_brackets {G : Refinement (I₀).toFamily} {d : LedgerInputs.Channel→ℝ}
    (H : ComplementBounds (I:=(I₀).toFamily) (prefixOnly (I:=I₀) G) d)
    (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) :
    let a : ScaleAtom L := .inl (.inr b)
    ∃ tag : Fin 2 ↪ _,∀s : Bool,(productionData H).CL.D L a (tag (orientation s)) .skew=diagonal hW b s ∧
      Arm hW b s (meanMatchingResources hW L a).1 (changePart .skew ((productionData H).CL.Δ L a (tag (orientation s)))) := by
  let a : ScaleAtom L := .inl (.inr b)
  obtain ⟨tag,ht⟩:=actual_cp4_matching_stars U H L b i hs
  refine ⟨tag,fun s=>⟨(ht (orientation s)).1,?_⟩⟩
  exact arm_of_bound hW b s (meanResources_order hW L a).1 _ (ht (orientation s)).2

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
