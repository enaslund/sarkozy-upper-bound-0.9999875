module

public import Supplement.PhysicalSelectedFiniteUpperParityResidual
public import Supplement.PhysicalSelectedJointMeanDiagonalUpper

/-! Unit insertion moments for the actual upper diagonals, after collecting
all record labels of one change type on a block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper Sarkozy.UpperComparison
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.GramBracketPaper Sarkozy.ComparisonLawPaper Sarkozy.HsumProof
  Sarkozy.Structured Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Functional Sarkozy.TheoremCBlock
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper ChosenMiddle

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H

/-- The unnormalized sum over all symmetric letters, or all skew letters,
at the selected block. The two true upper mean channels agree there. -/
noncomputable def diagonalPacket (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :=
  ∑ t,letter H .left L a t e

/-- The total raw price before multiplication by the conductor factor. -/
noncomputable def packetMass (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :=
  ∑ t,(D).CL.πt L a t e

private theorem packet_at (L : ℕ) (b : UpperPrice.UpperBlock) (e : ChangeType) :
    let u := (I.upper b).inputs (UpperScale.weights b.1) (blockScale_pos _).le
    let μ := recordDiagonal (upperBlockFieldLaws (primes b.2.val) (upperNe hW (upperConfig A b)))
    diagonalPacket H L (upperAtom L b) e = tildeMeasure (fun t => u.piT t e) μ ∧
    packetMass H L (upperAtom L b) e = ∑ t,u.piT t e := by
  intro u μ
  have hb : upperAtom L b ∈ sites L := mem_map.mpr ⟨b,mem_univ _,rfl⟩
  let s (V : PrefixAtom hW hMR hFour A (.inr b.2.val)) :=
    ∑ t : V.T,V.πt t e • V.D t e
  let p (V : PrefixAtom hW hMR hFour A (.inr b.2.val)) := ∑ t : V.T,V.πt t e
  simp only [diagonalPacket,letter,ite_eq_left hb,packetMass]
  change s (I.toFamily.pre (.inr b.2.val)) = _ ∧ p (I.toFamily.pre (.inr b.2.val)) = _
  rw [I.toFamily.pre_upper]
  refine ⟨sum_congr rfl (fun t _ => ?_),rfl⟩
  exact congrArg (u.piT t e • ·) (diagonal_eq_record _ _)

/-- The normalized packet on each side separately satisfies the published
density moment, including both ordinary and exceptional labels. -/
theorem diagonalPacket_facts (L : ℕ) (b : UpperPrice.UpperBlock) (e : ChangeType) :
    let K := diagonalPacket H L (upperAtom L b) e
    IsPositiveRecord K ∧
      (∀ h : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ h) (72/params.densityExponent) 1) ∧
      mass K=packetMass H L (upperAtom L b) e := by
  intro K
  let u := (I.upper b).inputs (UpperScale.weights b.1) (blockScale_pos _).le
  let μ := recordDiagonal (upperBlockFieldLaws (primes b.2.val) (upperNe hW (upperConfig A b)))
  let c := fun t => u.piT t e
  have hc t : 0 ≤ c t := u.piT_nonneg (blockScale_pos _).le t e
  obtain ⟨he,hm⟩ := packet_at H L b e
  change K = tildeMeasure c μ at he
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact isPositiveRecord_sum univ _ fun t _ =>
      isPositiveRecord_smul (isPositiveRecord_signedIntegral (μ t) (upper_diagonal_uniform _ _ t)) (hc t)
  · intro h
    obtain ⟨hp,hp'⟩ := variation_eq_weightedCompletion K c hc μ he h
    rw [hp']
    exact (upper_packet_moment b u e hp).mono_exponent zero_le_one (by norm_num) (by norm_num [params])
  · rw [he,hm]
    exact tildeMeasure_mass c μ

/-- Outside the middle blocks the positive Gram background is the original
physical law, including upper, square-clique and tail coordinates. -/
theorem outside_reference (L : ℕ) (a : ScaleAtom L) (off : a ∉ middleSites L) :
    (D).GB.N₀ L a = (D).R.law paperTail L a := by
  rcases a with (q|b)|j
  · rfl
  · cases hs : blockSite b with
    | inl i =>
      have mem : blockEmbedding L b ∈ middleSites L := by
        apply mem_sdiff.mpr
        refine ⟨mem_map.mpr ⟨b,mem_univ _,rfl⟩,?_⟩
        intro h
        obtain ⟨u,_,he⟩ := mem_map.mp (show blockEmbedding L b∈univ.map (upperAtom L) from h)
        have eq : u.2.val=b := (blockEmbedding L).injective he
        have s := site u
        rw [eq,hs] at s
        cases s
      exact False.elim (off mem)
    | inr i =>
      have aux (S : PaperBlockSpec blockMap b) (hu : specUpper S=true) (hp : specProtects S)
          (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight)) :
          (specGram hW firstInputs S hp hμ).N₀ = signedIntegral (S.toAtom hW).law.weight := by
        cases S with
        | upper _ => rfl
        | middleUniform _ | middleIndividual _ | middleCoherent _ => exact Bool.noConfusion hu
      apply aux (spec A hW b) _ ((gramInputs A hW).protects b)
        ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
      rw [spec_upper_record A hW b i hs]
      rfl
  · rfl

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
