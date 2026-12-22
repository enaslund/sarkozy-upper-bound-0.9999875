module

public import Supplement.PhysicalSelectedJointExteriorMatchingRestoration

/-! Summation over distinct exterior middle sites for an aligned native
matching selection. The two orientations use the same physical coefficient. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

def exteriorBlock (L : ℕ) (b : Blk) : ScaleAtom L := .inl (.inr b)

/-- All middle blocks distinct from each selected site. -/
noncomputable def distinctExteriorBlocks (L : ℕ) (X : Finset (ScaleAtom L)) :=
  open Classical in univ.filter fun b : Blk => (∃ i : Fin 33,blockSite b=.inl i) ∧ exteriorBlock L b ∉ X

private theorem exterior_singleton_middle {L : ℕ} {X : Finset (ScaleAtom L)} {b : Blk} (h : b∈distinctExteriorBlocks L X) :
    MiddleSupport {exteriorBlock L b} ∧ exteriorBlock L b ∉ X := by
  classical
  unfold distinctExteriorBlocks at h
  obtain ⟨_,⟨i,hs⟩,ho⟩ := mem_filter.mp h
  exact ⟨fun a ha => ⟨b,i,mem_singleton.mp ha,hs⟩,ho⟩

noncomputable def matchingGramTotal (w : Target.Weil) := ∑ b : Blk,matchingGramCoef w 0 (exteriorBlock 0 b)

theorem matchingGramTotal_nonneg (w : Target.Weil) : 0 ≤ matchingGramTotal w :=
  sum_nonneg fun _ _ => matchingGramCoef_nonneg .. 

private theorem matchingGram_sum_le (w : Target.Weil) (L : ℕ) (X : Finset (ScaleAtom L)) :
    ∑ b∈distinctExteriorBlocks L X,matchingGramCoef w L (exteriorBlock L b) ≤ matchingGramTotal w := by
  change ∑ b∈distinctExteriorBlocks L X,matchingGramCoef w 0 (exteriorBlock 0 b) ≤ _
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => matchingGramCoef_nonneg .. 

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def orientedExteriorSum (L : ℕ) (B : Finset ℤ) (X : Finset (ScaleAtom L)) (j : Fin 2) :=
  ∑ b∈distinctExteriorBlocks L X,matchingGramCoef hW L (exteriorBlock L b)*
    exteriorMatchingEnergy U H L B X {exteriorBlock L b} j

noncomputable def singletonExteriorCarry (L : ℕ) (B : Finset ℤ) (X : Finset (ScaleAtom L)) :=
  ∑ b∈distinctExteriorBlocks L X,matchingGramCoef hW L (exteriorBlock L b)*
    matchingExteriorCarry U H L B X {exteriorBlock L b}

theorem singletonExteriorCarry_nonneg (L : ℕ) (B : Finset ℤ) (X : Finset (ScaleAtom L)) :
    0 ≤ singletonExteriorCarry U H L B X :=
  sum_nonneg fun _ _ => mul_nonneg (matchingGramCoef_nonneg ..) (le_max_left ..)

theorem orientedExteriorSum_nonneg (L : ℕ) (B : Finset ℤ) (X : Finset (ScaleAtom L)) (hx : MiddleSupport X) (j : Fin 2) :
    0 ≤ orientedExteriorSum U H L B X j :=
  sum_nonneg fun _ hb => mul_nonneg (matchingGramCoef_nonneg ..)
    (exteriorMatchingEnergy_nonneg U H L B X _ hx (exterior_singleton_middle hb).1 j)

private theorem native_matching_half (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) {j : Fin 2}
    (hj : NativeMatchingOrientation U H L ω j) {a : ScaleAtom L} (ha : a∈Choice.support ω) :
    envM (productionData H) L ω a=exteriorHalf hW L j a := by
  let D := productionData H
  obtain ⟨t,e,ht⟩ := exists_of_mem_support (D:=D) ω ha
  have hrec : RecordLawIs (nativeOldWeight U H L ω a) (D.CL.D L a t) (nativeWordCap U H L ω a) := by
    simp only [nativeOldWeight,nativeWordCap,ht,Option.elim_some]
    exact (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L a).record t (hw a t e ht)
  have hp := (recordLaw_inputs (D:=D) ω ht hrec).2.1
  have hwgt := (hj a ha).trans (exteriorMatchingWeight_eq hW L (native_middle_support U H L ω hw) ha j).symm
  have hh : nativeOldWeight U H L ω a=exteriorMatchingWeight hW L j a := by
    funext z
    simpa only [Structured.lawDensity_signedIntegral_eq] using congrFun (congrArg lawDensity hwgt) z
  exact hp.symm.trans (congrArg (plusMarginal reservedCut) hh)

private theorem mark_full (L : ℕ) : Injective (fun b => markSite (exteriorBlock L b)) := by
  intro x y e
  have h := congrFun e (exteriorBlock L x)
  simpa only [markSite,decide_eq_true_eq,eq_self,decide_true,true_eq_decide_iff,exteriorBlock,Sum.inl.injEq,Sum.inr.injEq] using h

private theorem mark_not_empty {J : Type} [DecidableEq J] (a : J) : markSite a ≠ fun _ => false := by
  intro h
  have hh := congrFun h a
  simp [markSite] at hh

private theorem sum_marked_le {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (S : Finset I) (a : I → J) (hi : Injective (fun b => markSite (a b))) (T : (J → Bool) → ℝ)
    (hn : ∀ f,0 ≤ T f) :
    (∑ b∈S,T (markSite (a b))) ≤ ∑ f∈univ.erase (fun _ : J => false),T f := by
  classical
  let m := fun b => markSite (a b)
  have hs : S.image m ⊆ univ.erase (fun _ : J => false) := by
    intro f hf
    obtain ⟨b,_,rfl⟩ := mem_image.mp hf
    exact mem_erase.mpr ⟨mark_not_empty _,mem_univ _⟩
  exact (sum_image (f:=T) hi.injOn).symm.le.trans (sum_le_sum_of_subset_of_nonneg hs (fun f _ _ => hn f))

private theorem insertion_order {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (O : ∀ j,SlotMeasure (X j)) (a : J) (F : (∀ j,X j) → ℝ)
    (hO : ∀ b,reservedCut.Positive (O b)) {v : ℝ} {A P : SlotMeasure (X a)} (h : reservedCut.Positive (P-v • A)) :
    v*insertionEnergy O a F A ≤ insertionEnergy O a F P := by
  have he := energyAt_nonneg reservedCut O a (fun b _ => hO b) h F
  rw [energyAt_sub,energyAt_smul] at he
  exact sub_nonneg.mp he

private theorem single_site_order {J : Type} [Fintype J] [DecidableEq J] {T : J → Type}
    [∀ j,Fintype (T j)] [∀ j,DecidableEq (T j)] (O Q : ∀ j,SlotMeasure (T j)) (X : Finset J)
    (m n : ∀ j,(reservedCut.Half → T j) → ℝ) (F : (∀ j,T j) → ℝ) (a : J) (ha : a ∉ X)
    (hm : ∀ z∈X,m z=n z) (hn : ∀ z,reservedCut.Positive (onBlocks X (fun z => indepLaw reservedCut (m z)) O z))
    (c : ℝ) (ho : reservedCut.Positive (Q a - c • reservedCut.diagonalLaw (n a))) :
    c*diagonalIntegral (tensorLaw (diagFamZ reservedCut O X {a} ∅ n n)) F ≤
      supportEnergy (onBlocks X (fun z => indepLaw reservedCut (m z)) O) Q F (markSite a) := by
  classical
  let P := onBlocks X (fun z => indepLaw reservedCut (m z)) O
  have hp : diagFamZ reservedCut O X {a} ∅ n n=Function.update P a (reservedCut.diagonalLaw (n a)) := by
    funext z
    by_cases hz : z=a
    · subst z; simp [diagFamZ,ha]
    · rw [Function.update_of_ne hz]
      by_cases hx : z∈X
      · simp [diagFamZ,P,onBlocks,hx,hm z hx]
      · simp [diagFamZ,P,onBlocks,hx,hz]
  have hq : (fun z => if markSite a z then Q z else P z)=Function.update P a (Q a) := by
    funext z
    by_cases hz : z=a
    · subst z; simp [markSite]
    · simp [markSite,hz,Function.update_of_ne]
  unfold supportEnergy
  change _ ≤ diagonalIntegral (tensorLaw (fun z => if markSite a z then Q z else P z)) F
  rw [hp,hq]
  exact insertion_order P a F hn ho

/-- An individual actual matching word provides its entire sum of distinct
one-site exterior insertions. Every unspent nonempty Gram term is positive. -/
theorem orientedExteriorSum_le (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) {j : Fin 2} (hj : NativeMatchingOrientation U H L ω j) :
    orientedExteriorSum U H L B (Choice.support ω) j ≤ exteriorVarianceCredit U H L B ω := by
  classical
  let X := Choice.support ω
  let J := nativeIndependentFamily U H L ω
  let Q := exteriorGramFamily U H L ω
  let F := Fₗ L B
  let S := distinctExteriorBlocks L X
  let T := supportEnergy J Q F
  let mark := fun b => markSite (exteriorBlock L b)
  have hsum : (∑ b∈S,T (mark b)) ≤ exteriorVarianceCredit U H L B ω :=
    sum_marked_le S (exteriorBlock L) (mark_full L) T (exteriorVarianceTerm_nonneg U H L B ω)
  apply le_trans _ hsum
  apply sum_le_sum
  intro b hb
  let a := exteriorBlock L b
  obtain ⟨hm,ha⟩ := exterior_singleton_middle hb
  have hα : a∈({a}:Finset (ScaleAtom L)) := mem_singleton_self _
  have hgram := physical_matching_gram_background U H L hm hα j
  have ha0 : a ∉ Choice.support ω := ha
  have hQ : Q a=∑ t,(productionData H).GB.κu L a t := ite_eq_right ha0
  have horder : reservedCut.Positive (Q a-matchingGramCoef hW L a • reservedCut.diagonalLaw (exteriorHalf hW L j a)) :=
    hQ.symm ▸ hgram
  exact single_site_order ((productionData H).R.law paperTail L) Q X (envM (productionData H) L ω) (exteriorHalf hW L j)
    F a ha (fun _ hz => native_matching_half U H L ω hw hj hz) (nativeIndependentFamily_positive U H L ω)
    (matchingGramCoef hW L a) horder

/-- The numerical exterior carry restores both aligned orientations after
summing the distinct exterior sites, with a uniform remainder. -/
theorem physical_singleton_exterior_carry (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (X : Finset (ScaleAtom L)),X.Nonempty → MiddleSupport X →
      singletonExteriorCarry U H L B X ≤ orientedExteriorSum U H L B X 0+orientedExteriorSum U H L B X 1+
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_matching_exterior_carry U H ao roots
  let M := matchingGramTotal hW
  refine ⟨M*c,mul_nonneg (matchingGramTotal_nonneg _) hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY X hn hX
  let δ := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hδ : 0 ≤ δ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  let S := distinctExteriorBlocks L X
  let co (b : Blk) := matchingGramCoef hW L (exteriorBlock L b)
  let ext (b : Blk) (j : Fin 2) := exteriorMatchingEnergy U H L B X {exteriorBlock L b} j
  have z (b : Blk) (hb : b∈S) : co b*matchingExteriorCarry U H L B X {exteriorBlock L b} ≤
      (co b*ext b 0+co b*ext b 1)+co b*δ := by
    rw [←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (hL C hC hi B hB hY X _ hn hX (exterior_singleton_middle hb).1) (matchingGramCoef_nonneg ..)
  have h := sum_le_sum z
  rw [sum_add_distrib,sum_add_distrib,←sum_mul] at h
  have hbound : (∑ b∈S,co b)*δ ≤ (M*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B :=
    (mul_le_mul_of_nonneg_right (matchingGram_sum_le hW L X) hδ).trans_eq (by dsimp only [δ];ring)
  exact h.trans (add_le_add le_rfl hbound)

end Sarkozy.RecordInduction.Selected.Repair
