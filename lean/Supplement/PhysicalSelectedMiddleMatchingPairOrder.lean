module

public import Supplement.PhysicalSelectedMiddleMatchingSlotWord

/-! True two-sided reserved-cut order for the averaged normalized tensor of
the two native matching stars, retaining its constant-fibre credit. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps Sarkozy.NormBoundsPaper2
  Sarkozy.JointRows.PaleyGauss MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem pair_flat (w : Target.Weil) {b c : Blk} (s t : Bool) (f : Half b→Half c→ℝ) :
    pairE w s t f=∑a : Half b×Half c,
      (halfWeight w b (orientation s) a.1*halfWeight w c (orientation t) a.2)*f a.1 a.2 := by
  simp only [pairE,halfE,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem quad_swap (w : Target.Weil) {b c : Blk} (s t : Bool) (f : Half b→Half c→Half b→Half c→ℝ) :
    quad w s t f=quad w s t (fun z q x y=>f x y z q) := by
  simp only [quad,pair_flat,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem label_anti (b : Blk) (x y : Label b) : labelKernel b x y= -labelKernel b y x := by
  have e k : chiR (primes b k) (y k-x k)= -chiR (primes b k) (x k-y k) :=
    (congrArg (chiR (primes b k)) (neg_sub (x k) (y k)).symm).trans (chiR_neg (blockPrimes_mod_ge b k).1 _)
  simp only [labelKernel,e,sum_neg_distrib,neg_div]

theorem chamber_anti (b : Blk) (s : Bool) (k : Fin 6) (x y : Half b) :
    chamberKernel b s k x y= -chamberKernel b s k y x := by
  let a (j : Fin 2) := chartRead b s (mark s k j) x
  let d (j : Fin 2) := chartRead b s (mark s k j) y
  simp only [chamberKernel,Fin.sum_univ_two]
  change labelKernel b (a 0) (d 1)+labelKernel b (a 1) (d 0)= -(labelKernel b (d 0) (a 1)+labelKernel b (d 1) (a 0))
  rw [label_anti b (a 0) (d 1),label_anti b (a 1) (d 0)]
  ring

theorem word_symmetry (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) (F G : JointHalf b c→ℝ) :
    reservedCut.form (wordLaw w b c s t k) F G=reservedCut.form (wordLaw w b c s t k) G F := by
  rw [word_form,word_form,quad_swap]
  apply quad_congr
  intro x y z q
  rw [chamber_anti b s k (chartPlace b s z) (chartPlace b s x),
    chamber_anti c t k (chartPlace c t q) (chartPlace c t y)]
  ring

noncomputable def orbitLaw (w : Target.Weil) (b c : Blk) (s t : Bool) : SlotMeasure (Label b×Label c) :=
  (1/6:ℝ) • ∑k,wordLaw w b c s t k

theorem orbit_form (w : Target.Weil) (b c : Blk) (s t : Bool) (F G : JointHalf b c→ℝ) :
    reservedCut.form (orbitLaw w b c s t) F G=(1/6:ℝ)*∑k,reservedCut.form (wordLaw w b c s t k) F G := by
  simp only [orbitLaw,ReflectionCut.form,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

noncomputable def varianceLaw (w : Target.Weil) (b c : Blk) (s t : Bool) : SlotMeasure (Label b×Label c) :=
  let m := jointHalfWeight w b c s t
  (capQ (classIndex s t):ℝ) • (reservedCut.diagonalLaw m - indepLaw reservedCut m)

private theorem variance_symmetry (w : Target.Weil) (b c : Blk) (s t : Bool) (F G : JointHalf b c→ℝ) :
    reservedCut.form (varianceLaw w b c s t) F G=reservedCut.form (varianceLaw w b c s t) G F := by
  let m:=jointHalfWeight w b c s t
  change (capQ (classIndex s t):ℝ)*(reservedCut.form (reservedCut.diagonalLaw m) F G-reservedCut.form (indepLaw reservedCut m) F G)=
    (capQ (classIndex s t):ℝ)*(reservedCut.form (reservedCut.diagonalLaw m) G F-reservedCut.form (indepLaw reservedCut m) G F)
  rw [reservedCut.form_diagonalLaw,reservedCut.form_diagonalLaw,form_indepLaw,form_indepLaw]
  simp only [mul_comm (F _) (G _)]
  ring

theorem orbit_absolute (w : Target.Weil) (b c : Blk) (s t : Bool) (F : JointHalf b c→ℝ) :
    |reservedCut.form (orbitLaw w b c s t) F F|≤reservedCut.form (varianceLaw w b c s t) F F := by
  rw [orbit_form]
  simp only [word_quadratic]
  have h:=signed_pair_forms w (b:=b) (c:=c) s t F
  simp only [signedPair] at h
  rw [show (1/6:ℝ)*(∑k,rawChamber w s t k (fun x y=>F (combine x y)))= (∑k,rawChamber w s t k (fun x y=>F (combine x y)))/6 by ring]
  change _≤(capQ (classIndex s t):ℝ)*(reservedCut.form (reservedCut.diagonalLaw (jointHalfWeight w b c s t)) F F-
    reservedCut.form (indepLaw reservedCut (jointHalfWeight w b c s t)) F F)
  rw [mul_sub]
  exact (le_sub_iff_add_le).mpr h

/-- The signed two-stars in both orders are bounded by the genuine joint
diagonal law minus the independent-halves law, scaled at the printed cap. -/
theorem reserved_order (w : Target.Weil) (b c : Blk) (s t : Bool) :
    reservedCut.Positive (varianceLaw w b c s t+orbitLaw w b c s t) ∧
      reservedCut.Positive (varianceLaw w b c s t-orbitLaw w b c s t) := by
  have hs F G : reservedCut.form (orbitLaw w b c s t) F G=reservedCut.form (orbitLaw w b c s t) G F := by
    simp only [orbit_form,word_symmetry w b c s t _ F G]
  constructor
  · constructor
    · intro F G
      change reservedCut.form _ F G+reservedCut.form _ F G=reservedCut.form _ G F+reservedCut.form _ G F
      rw [variance_symmetry w b c s t F G,hs F G]
    · intro F
      change 0≤reservedCut.form _ F F+reservedCut.form _ F F
      have h : - (reservedCut.form (orbitLaw w b c s t) F F) ≤ reservedCut.form (varianceLaw w b c s t) F F :=
        (neg_le_abs _).trans (orbit_absolute w b c s t F)
      linarith only [h]
  · constructor
    · intro F G
      change reservedCut.form _ F G-reservedCut.form _ F G=reservedCut.form _ G F-reservedCut.form _ G F
      rw [variance_symmetry w b c s t F G,hs F G]
    · intro F
      exact sub_nonneg.mpr ((le_abs_self _).trans (orbit_absolute w b c s t F))

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
