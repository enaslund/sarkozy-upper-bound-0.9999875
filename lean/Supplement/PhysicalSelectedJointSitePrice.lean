module

public import Supplement.PhysicalSelectedJointEvenCompletion
public import Sarkozy.DensityChain2.Factorization

/-! On each prefix block, the square-modulus selection factor used for the
joint price agrees with the selection factor in the stage ledger. -/

@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.MainTarget
  Sarkozy.DensityChain2 Sarkozy.BlockFrame Sarkozy.Functional Sarkozy.EnvelopeEnergiesPaper

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

private theorem prefix_price {I B : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
    {J : ℕ → Type} (tail : ∀ L, J L → ℕ) (block : I → B) {m p e : I → ℕ}
    (hm : ∀ i, m i = p i ^ e i) (hp : ∀ i, (p i).Prime) (he : ParityCondition e)
    (hc : Pairwise fun i j => (m i).Coprime (m j)) (L : ℕ) (a : ℝ) (b : B) :
    ((leastSquare (crtModuli m block tail L (.inl b)) : ℕ) : ℝ) ^ a =
      BlockAnchor.blockSel a p e block b :=
  leastSquare_rpow_eq_blockSel (blk := block) hm hp he hc a b

theorem squareSitePrice_block (L : ℕ) (b : Blk) :
    squareSitePrice L (blockInjection L b) =
      paperSelAt (paperAtomMap blockMap) decay (.inr b) := by
  have coprime : Pairwise fun i j => (paperM0 i).Coprime (paperM0 j) :=
    fun _ _ hij => paper_hcopE L _ _ (Sum.inl_injective.ne hij)
  calc
    _ = squareSitePrice L (.inl (.inr b)) := congrArg (squareSitePrice L)
      (show blockInjection L b = .inl (.inr b) from rfl)
    _ = BlockAnchor.blockSel decay paperPP paperEP (paperAtomMap blockMap) (.inr b) := by
      unfold squareSitePrice
      exact prefix_price paperTail (paperAtomMap blockMap) (m := paperM0) (p := paperPP)
        (e := paperEP) (fun _ => rfl) paperJ0_prime paperEP_parity coprime L decay (.inr b)
    _ = _ := (paperSelAt_eq (paperAtomMap blockMap) decay (.inr b)).symm

end Sarkozy.RecordInduction.Selected.Repair
