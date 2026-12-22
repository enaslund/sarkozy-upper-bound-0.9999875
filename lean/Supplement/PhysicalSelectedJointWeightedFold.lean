module

public import Supplement.PhysicalSelectedJointStrongFoldBlocks

/-! The Cauchy--Schwarz fibre estimate for an arbitrary weight on a native
fold chamber, in the normalization used by the physical 72-slot energy. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold

open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.DensityMoments Sarkozy.DensityUpgrade
  Sarkozy.OpsVariance Sarkozy.EnvelopeInputs Sarkozy.BlockSpecPaper Sarkozy.MainTarget

private theorem copies : ∀ j (u : (firstChamberCut (foldCutA j)).Half),
    (univ.filter (fun v => halfIndex (firstChamberCut (foldCutA j)) v=u)).card ≤ 2 := by decide +kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime] (hn : MiddleNonempty pr)

/-- The fold occupies 72 slots after copying at its own chamber cut. -/
theorem physical_diagonal_strong (hp : ∀ k,2^18 ≤ pr k) (h3 : ∀ k,pr k%4=3) (j : Fin 2) :
    MixedLpBound (diagLaw (firstChamberCut (foldCutA j)) (foldHalfLaw pr hn j)) 30 1 := by
  have h := EnvelopeInputs.mixedLpBound_emit (foldHalfLaw pr hn j) (halfIndex (firstChamberCut (foldCutA j)))
    (by norm_num : (0:ℝ)<15) (copies j) (physical_fold_block_strong pr hn hp h3 j)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*15=30 by norm_num] at h
  exact h

private theorem join_index {V X : Type} [Fintype V] [DecidableEq V] (c : ReflectionCut V) (z : c.Half → X) (v : V) :
    c.join z z v=z (halfIndex c v) := by unfold ReflectionCut.join halfIndex; split <;> rfl

/-- Cauchy--Schwarz for an arbitrary chamber weight against a mixed-moment diagonal. -/
theorem weighted_chamber {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Nonempty X]
    (c : ReflectionCut V) (foldLaw : FiniteLaw (c.Half → X)) {r : ℝ} (hr : 0<r)
    (h : MixedLpBound (diagLaw c foldLaw) r 1) (w : (c.Half → X) → ℝ) (f : V → X → ℝ) :
    |foldLaw.expect (fun z => w z*∏ v,f v (c.join z z v))| ≤
      √(foldLaw.expect (fun z => w z^2)) * ∏ v,(FiniteLaw.uniform X).lpNorm (2*r) (f v) := by
  let u (z : c.Half → X) := ∏ v,f v (c.join z z v)
  have hsq := h (fun v x => f v x^2)
  rw [diagLaw,FiniteLaw.expect_map,one_mul] at hsq
  simp only [uniform_lpNorm_sq hr] at hsq
  have hu : foldLaw.expect (fun z => u z^2) ≤ (∏ v,(FiniteLaw.uniform X).lpNorm (2*r) (f v))^2 := by
    dsimp only [u]; simp only [join_index, ←prod_pow]
    exact (le_abs_self _).trans hsq
  have hnn := prod_nonneg (fun v (_ : v∈univ) => (FiniteLaw.uniform X).lpNorm_nonneg (2*r) (f v))
  have hroot := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq hnn] at hroot
  exact (foldLaw.abs_expect_mul_le w u).trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))

/-- The explicit weighted fibre bound needed in §31. The L² price is
uniform in the weight and the 72 test inputs. -/
theorem physical_weighted_fold (hp : ∀ k,2^18 ≤ pr k) (h3 : ∀ k,pr k%4=3) (j : Fin 2)
    (w : ((firstChamberCut (foldCutA j)).Half → BlockLabel pr) → ℝ) (f : Slot → BlockLabel pr → ℝ) :
    let foldLaw := foldHalfLaw pr hn j
    let c := firstChamberCut (foldCutA j)
    |foldLaw.expect (fun z => w z*∏ v,f v (c.join z z v))| ≤
      √(foldLaw.expect (fun z => w z^2)) * ∏ v,(FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v) := by
  intro foldLaw c
  apply (weighted_chamber c foldLaw (by norm_num : (0:ℝ)<30) (physical_diagonal_strong pr hn hp h3 j) w f).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply prod_le_prod₀ (fun v _ => (FiniteLaw.uniform _).lpNorm_nonneg _ _)
  exact fun v _ => (FiniteLaw.uniform _).lpNorm_mono (by norm_num) (by norm_num [params]) (f v)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold
