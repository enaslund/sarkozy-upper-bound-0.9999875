module

public import Supplement.PhysicalSelectedMiddleMatchingSiteRates

/-! Direct comparison of the physical two-matching remainder polynomial with
its published piece-start coefficients on all 33 pieces, including the case
of equal piece indices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.MainFinal Sarkozy.MiddleRecords MatchingPair

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

theorem printed_remainder (b c : Blk) (i j : Fin 33) (hb : blockSite b=.inl i) (hc : blockSite c=.inl j)
    {α β : ℝ} (ha : 0≤α) (hd : 0≤β) :
    remPolynomial b c α β≤(pieceLead i α+pieceRem b i α)*(pieceLead j β+pieceRem c j β)-pieceLead i α*pieceLead j β := by
  obtain ⟨⟨hL,hL'⟩,⟨hR,hR'⟩⟩:=site_rates b i hb ha
  obtain ⟨⟨hM,hM'⟩,⟨hS,hS'⟩⟩:=site_rates c j hc hd
  have e (a r m q : ℝ) : (a+r)*(m+q)-a*m=r*m+a*q+r*q := by ring
  simp only [remPolynomial,e]
  exact add_le_add (add_le_add (mul_le_mul hR' hM' hM (hR.trans hR')) (mul_le_mul hL' hS' hS (hL.trans hL')))
    (mul_le_mul hR' hS' hS (hR.trans hR'))

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
